module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Hyper-contractivity and
   entropy decay in discrete time", arXiv:2602.17305 (v1), https://arxiv.org/abs/2602.17305.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2602_17305.TransitionKernel

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Hyper-Contractivity and Relative-Entropy Contraction in Discrete Time

This module formalizes the static implication from one-step $(p \to q)$-hyper-contractivity to
one-step Kullback–Leibler entropy contraction with rate $\theta = p / q$ for any measure-preserving
Markov transition kernel $T$ on an arbitrary probability space $(X, \mathcal{A}, \pi)$, together
with its Section 3 duality-and-convexity proof ingredients, discrete-time $n$-step geometric
entropy and total-variation mixing corollaries, and the lazy-reset counterexample on
$(\mathbb{N}, \pi_{\mathrm{geom}})$ demonstrating the necessity of regularity for any converse
implication, under standard Lean axioms following Justin Salez, *"Hyper-contractivity and
entropy decay in discrete time"* (`arXiv:2602.17305v1`).

All declarations live inside `namespace Papers.«arxiv-2602.17305»`.

## Main declarations

* **Scalar convexity & parenthetical sign check**:
  `Papers.«arxiv-2602.17305».sub_one_le_mul_log`,
  `Papers.«arxiv-2602.17305».not_one_sub_le_mul_log_of_mem_Ioo`.
* **Exponential moment & Gibbs convexity proof ingredients**:
  `Papers.«arxiv-2602.17305».integral_rpow_markovStepOp_exp_div_le_one`,
  `Papers.«arxiv-2602.17305».integral_exp_div_mul_markovStepOp_le_one`,
  `Papers.«arxiv-2602.17305».integral_exp_div_mul_markovStepOp_log_le_one`,
  `Papers.«arxiv-2602.17305».integral_mul_le_integral_mul_log_of_integral_exp_le_one`,
  `Papers.«arxiv-2602.17305».integral_mul_markovStepOp_log_adjointOp_eq_toReal_klDiv`.
* **Static hyper-contractivity to entropy contraction**:
  `Papers.«arxiv-2602.17305».hasEntropyContraction_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_div_mul_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_of_eLpNorm_markovStepOp_le`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_bind_le_div_mul_of_isHypercontractive`.
* **Discrete-time iteration & geometric mixing**:
  `Papers.«arxiv-2602.17305».HasEntropyContraction.comp`,
  `Papers.«arxiv-2602.17305».HasEntropyContraction.pow`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_pow_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_toReal_klDiv_bind_pow_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_klDiv_bind_pow_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».probTvDist_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_probTvDist_bind_pow_zero_of_isHypercontractive`.
* **Necessity of regularity for the converse**:
  `Papers.«arxiv-2602.17305».lazyReset`,
  `Papers.«arxiv-2602.17305».lazyReset_def`,
  `Papers.«arxiv-2602.17305».lazyReset_apply`,
  `Papers.«arxiv-2602.17305».bind_lazyReset`,
  `Papers.«arxiv-2602.17305».isMarkovKernel_lazyReset`,
  `Papers.«arxiv-2602.17305».isReversible_lazyReset`,
  `Papers.«arxiv-2602.17305».invariant_lazyReset`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_lazyReset`,
  `Papers.«arxiv-2602.17305».geomHalfMeasure`,
  `Papers.«arxiv-2602.17305».geomHalfMeasure_def`,
  `Papers.«arxiv-2602.17305».geomHalfMeasure_apply_singleton`,
  `Papers.«arxiv-2602.17305».instIsProbabilityMeasureGeomHalfMeasure`,
  `Papers.«arxiv-2602.17305».not_isHypercontractive_lazyReset_geomHalfMeasure`,
  `Papers.«arxiv-2602.17305».exists_reversible_hasEntropyContraction_not_isHypercontractive`.

## Source correspondence

* `\label{th:main}` (`draft.tex`, Section 2, lines 78–80):
  `Papers.«arxiv-2602.17305».hasEntropyContraction_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_div_mul_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_of_eLpNorm_markovStepOp_le`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_bind_le_div_mul_of_isHypercontractive`.
* Discrete-time iteration and geometric mixing (`draft.tex`, Section 2, lines 82–83):
  `Papers.«arxiv-2602.17305».HasEntropyContraction.comp`,
  `Papers.«arxiv-2602.17305».HasEntropyContraction.pow`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_pow_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».klDiv_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_toReal_klDiv_bind_pow_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_klDiv_bind_pow_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».probTvDist_bind_pow_le_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».tendsto_probTvDist_bind_pow_zero_of_isHypercontractive`.
* Converse question and necessity of regularity (`draft.tex`, Section 2, Remark 1, line 124):
  `Papers.«arxiv-2602.17305».lazyReset`,
  `Papers.«arxiv-2602.17305».isMarkovKernel_lazyReset`,
  `Papers.«arxiv-2602.17305».isReversible_lazyReset`,
  `Papers.«arxiv-2602.17305».invariant_lazyReset`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_lazyReset`,
  `Papers.«arxiv-2602.17305».geomHalfMeasure`,
  `Papers.«arxiv-2602.17305».not_isHypercontractive_lazyReset_geomHalfMeasure`,
  `Papers.«arxiv-2602.17305».exists_reversible_hasEntropyContraction_not_isHypercontractive`.
* Section 3 duality, exponential Jensen, and Gibbs convexity steps (`draft.tex`, Section 3,
  lines 148–164, `\label{assume}`, `\label{goal}`):
  `Papers.«arxiv-2602.17305».sub_one_le_mul_log`,
  `Papers.«arxiv-2602.17305».not_one_sub_le_mul_log_of_mem_Ioo`,
  `Papers.«arxiv-2602.17305».integral_rpow_markovStepOp_exp_div_le_one`,
  `Papers.«arxiv-2602.17305».integral_exp_div_mul_markovStepOp_le_one`,
  `Papers.«arxiv-2602.17305».integral_exp_div_mul_markovStepOp_log_le_one`,
  `Papers.«arxiv-2602.17305».integral_mul_le_integral_mul_log_of_integral_exp_le_one`,
  `Papers.«arxiv-2602.17305».integral_mul_markovStepOp_log_adjointOp_eq_toReal_klDiv`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17305

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Scalar convexity, exponential moment bounds, and adjoint entropy identities -/

section ScalarConvexity

/-- Scalar tangent-line convexity bound for $u \mapsto u \log u$: for every $u \ge 0$,
$u - 1 \le u \log u$. -/
theorem sub_one_le_mul_log {u : ℝ} (hu : 0 ≤ u) : u - 1 ≤ u * Real.log u := by
  have hkl : 0 ≤ InformationTheory.klFun u := InformationTheory.klFun_nonneg hu
  rw [InformationTheory.klFun_apply] at hkl
  linarith

/-- For every $u \in (0, 1)$, $u \log u < 0 < 1 - u$, so the sign-reversed inequality
$1 - u \le u \log u$ fails throughout $(0, 1)$. -/
theorem not_one_sub_le_mul_log_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    ¬ (1 - u ≤ u * Real.log u) := by
  have hneg : u * Real.log u < 0 := mul_neg_of_pos_of_neg hu.1 (Real.log_neg hu.1 hu.2)
  linarith [hu.2]

end ScalarConvexity

section ProofIngredients

variable {X : Type*} [MeasurableSpace X]

/-- Bounded measurability produces `MemLp` at every exponent on a finite measure space. -/
private lemma memLp_of_isBoundedMeasurable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : IsBoundedMeasurable f) (p : ℝ≥0∞) : MemLp f p μ := by
  rcases (isBoundedMeasurable_iff f).mp hf with ⟨hfm, M, hM⟩
  refine MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM x

/-- If a measurable function $w : X \to \mathbb{R}$ is uniformly bounded away from zero and bounded
above, then $y \mapsto \log(w(y))$ is bounded and measurable. -/
private lemma isBoundedMeasurable_log_of_forall_mem_Icc {w : X → ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∃ c C : ℝ, 0 < c ∧ ∀ y, c ≤ w y ∧ w y ≤ C) :
    IsBoundedMeasurable (fun y ↦ Real.log (w y)) := by
  rcases hw_bdd with ⟨c, C, hc, hw⟩
  rw [isBoundedMeasurable_iff]
  refine ⟨hw_meas.log, max |Real.log c| |Real.log C|, fun y ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : Real.log c ≤ Real.log (w y) := Real.log_le_log hc (hw y).1
    have h2 : -max |Real.log c| |Real.log C| ≤ -|Real.log c| :=
      neg_le_neg (le_max_left |Real.log c| |Real.log C|)
    exact h2.trans ((neg_abs_le (Real.log c)).trans h1)
  · have h1 : Real.log (w y) ≤ Real.log C := Real.log_le_log (hc.trans_le (hw y).1) (hw y).2
    exact h1.trans ((le_abs_self (Real.log C)).trans (le_max_right |Real.log c| |Real.log C|))

section ExponentialMomentBounds

variable {T : Kernel X X} {π : Measure X} [IsProbabilityMeasure π]

/-- **Hyper-contractive $q$-th moment bound for $T(e^{\psi/p})$.** If $T$ is a $\pi$-invariant
transition kernel satisfying $(p \to q)$-hyper-contractivity with $1 \le p \le q$, and
$\psi : X \to \mathbb{R}$ is bounded and measurable with $\int e^{\psi}\,\mathrm{d}\pi \le 1$, then
$\int \bigl(T e^{\frac{1}{p}\psi}\bigr)^q\,\mathrm{d}\pi \le 1$. -/
theorem integral_rpow_markovStepOp_exp_div_le_one (hT : T.Invariant π) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h_hc : IsHypercontractive T π p q) {ψ : X → ℝ}
    (hψ : IsBoundedMeasurable ψ) (h_exp : ∫ y, Real.exp (ψ y) ∂π ≤ 1) :
    ∫ x, (markovStepOp T (fun y ↦ Real.exp ((1 / p) * ψ y)) x) ^ q ∂π ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  let g : X → ℝ := fun y ↦ Real.exp ((1 / p) * ψ y)
  have hg_bm : IsBoundedMeasurable g := exp_of_isBoundedMeasurable (hψ.const_mul (1 / p))
  have hg_lp : MemLp g (ENNReal.ofReal p) π := memLp_of_isBoundedMeasurable hg_bm _
  obtain ⟨_, hrpow⟩ := (isHypercontractive_iff_rpow_integral hT hp hpq).mp h_hc g hg_lp
  have hg_pow : (fun y ↦ |g y| ^ p) = fun y ↦ Real.exp (ψ y) := by
    ext y
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    field_simp [hp_pos.ne']
  have hstep_nn : ∀ x, 0 ≤ markovStepOp T g x :=
    fun x ↦ markovStepOp_nonneg T (fun _ ↦ (Real.exp_pos _).le) x
  have hstep_abs : (fun x ↦ |markovStepOp T g x| ^ q) = fun x ↦ (markovStepOp T g x) ^ q := by
    ext x
    rw [abs_of_nonneg (hstep_nn x)]
  rw [hg_pow, hstep_abs] at hrpow
  have hint_nn : 0 ≤ ∫ x, (markovStepOp T g x) ^ q ∂π :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hstep_nn x) q
  have hexp_nn : 0 ≤ ∫ y, Real.exp (ψ y) ∂π :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hrhs_le : (∫ y, Real.exp (ψ y) ∂π) ^ (1 / p) ≤ 1 := by
    calc
      (∫ y, Real.exp (ψ y) ∂π) ^ (1 / p) ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow hexp_nn h_exp (one_div_nonneg.mpr hp_pos.le)
      _ = 1 := Real.one_rpow (1 / p)
  have h1 : (∫ x, (markovStepOp T g x) ^ q ∂π) ^ (1 / q) ≤ 1 := hrpow.trans hrhs_le
  calc
    ∫ x, (markovStepOp T g x) ^ q ∂π
        = ((∫ x, (markovStepOp T g x) ^ q ∂π) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ (1 : ℝ) ^ q :=
      Real.rpow_le_rpow (Real.rpow_nonneg hint_nn (1 / q)) h1 hq_pos.le
    _ = 1 := Real.one_rpow q

end ExponentialMomentBounds

section ExponentialJensenMomentBounds

variable {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]

/-- **Exponential moment bound via hyper-contractivity and Jensen's inequality.** Under
$(p \to q)$-hyper-contractivity of a $\pi$-invariant Markov kernel $T$ with $1 \le p \le q$, for any
bounded measurable $\psi : X \to \mathbb{R}$ with $\int e^{\psi}\,\mathrm{d}\pi \le 1$, one has
$\int e^{\frac{q}{p} T\psi}\,\mathrm{d}\pi \le 1$. -/
theorem integral_exp_div_mul_markovStepOp_le_one (hT : T.Invariant π) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h_hc : IsHypercontractive T π p q) {ψ : X → ℝ}
    (hψ : IsBoundedMeasurable ψ) (h_exp : ∫ y, Real.exp (ψ y) ∂π ≤ 1) :
    ∫ x, Real.exp ((q / p) * markovStepOp T ψ x) ∂π ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  let h : X → ℝ := fun y ↦ (1 / p) * ψ y
  have hh_bm : IsBoundedMeasurable h := hψ.const_mul (1 / p)
  let u : X → ℝ := markovStepOp T (fun y ↦ Real.exp (h y))
  have hu_bm : IsBoundedMeasurable u :=
    isBoundedMeasurable_markovStepOp T (exp_of_isBoundedMeasurable hh_bm)
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ markovStepOp_nonneg T (fun _ ↦ (Real.exp_pos _).le) x
  have hu_q_int : Integrable (fun x ↦ (u x) ^ q) π := by
    rcases (isBoundedMeasurable_iff u).mp hu_bm with ⟨hum, M, hM⟩
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    refine Integrable.of_bound (hum.pow_const q).aestronglyMeasurable ((max M 0) ^ q)
      (ae_of_all π fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn x) q)]
    exact Real.rpow_le_rpow (hu_nn x)
      ((le_abs_self (u x)).trans ((hM x).trans (le_max_left M 0))) hq_pos.le
  have hlhs_int : Integrable (fun x ↦ Real.exp ((q / p) * markovStepOp T ψ x)) π :=
    (exp_of_isBoundedMeasurable
      ((isBoundedMeasurable_markovStepOp T hψ).const_mul (q / p))).integrable_finite
  have hpt : ∀ x, Real.exp ((q / p) * markovStepOp T ψ x) ≤ (u x) ^ q := by
    intro x
    have hjensen : Real.exp (markovStepOp T h x) ≤ u x :=
      exp_markovStepOp_le_of_isBoundedMeasurable hh_bm T x
    have hlin : markovStepOp T h x = (1 / p) * markovStepOp T ψ x :=
      markovStepOp_const_mul T (1 / p) ψ x
    calc
      Real.exp ((q / p) * markovStepOp T ψ x)
          = (Real.exp (markovStepOp T h x)) ^ q := by
            rw [hlin, ← Real.exp_mul]
            congr 1
            ring
      _ ≤ (u x) ^ q := Real.rpow_le_rpow (Real.exp_pos _).le hjensen hq_pos.le
  exact (integral_mono hlhs_int hu_q_int hpt).trans
    (integral_rpow_markovStepOp_exp_div_le_one hT hp hpq h_hc hψ h_exp)

/-- **Log-density form of the hyper-contractive exponential moment bounds.** For any measurable
weight $w : X \to \mathbb{R}$ uniformly bounded away from zero and bounded above with
$\int w\,\mathrm{d}\pi \le 1$, $(p \to q)$-hyper-contractivity with $1 \le p \le q$ implies both
$\int (T e^{\frac{1}{p}\log w})^q\,\mathrm{d}\pi \le 1$ and
$\int e^{\frac{q}{p} T(\log w)}\,\mathrm{d}\pi \le 1$. -/
theorem integral_exp_div_mul_markovStepOp_log_le_one (hT : T.Invariant π) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h_hc : IsHypercontractive T π p q) {w : X → ℝ}
    (hw_meas : Measurable w) (hw_bdd : ∃ c C : ℝ, 0 < c ∧ ∀ y, c ≤ w y ∧ w y ≤ C)
    (hw_int : ∫ y, w y ∂π ≤ 1) :
    (∫ x, (markovStepOp T (fun y ↦ Real.exp ((1 / p) * Real.log (w y))) x) ^ q ∂π ≤ 1) ∧
      (∫ x, Real.exp ((q / p) * markovStepOp T (fun y ↦ Real.log (w y)) x) ∂π ≤ 1) := by
  have hlog_bm : IsBoundedMeasurable (fun y ↦ Real.log (w y)) :=
    isBoundedMeasurable_log_of_forall_mem_Icc hw_meas hw_bdd
  have hexp_eq : (fun y ↦ Real.exp (Real.log (w y))) = w := by
    rcases hw_bdd with ⟨c, _, hc, hw⟩
    ext y
    exact Real.exp_log (hc.trans_le (hw y).1)
  have hexp_le : ∫ y, Real.exp (Real.log (w y)) ∂π ≤ 1 := by
    rwa [hexp_eq]
  exact ⟨integral_rpow_markovStepOp_exp_div_le_one hT hp hpq h_hc hlog_bm hexp_le,
    integral_exp_div_mul_markovStepOp_le_one hT hp hpq h_hc hlog_bm hexp_le⟩

end ExponentialJensenMomentBounds

/-- **Convexity entropy bound against sub-unit exponential potentials.** If $f \ge 0$ is a
$\pi$-integrable density with $\int f\,\mathrm{d}\pi = 1$, $f \log f$ and $f \varphi$ are
$\pi$-integrable, and $e^\varphi$ is $\pi$-integrable with $\int e^\varphi\,\mathrm{d}\pi \le 1$,
then $\int f \varphi\,\mathrm{d}\pi \le \int f \log f\,\mathrm{d}\pi$. -/
theorem integral_mul_le_integral_mul_log_of_integral_exp_le_one {π : Measure X} {f φ : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable f π) (hf1 : ∫ x, f x ∂π = 1)
    (hflog : Integrable (fun x ↦ f x * Real.log (f x)) π)
    (hfφ : Integrable (fun x ↦ f x * φ x) π)
    (heφ : Integrable (fun x ↦ Real.exp (φ x)) π)
    (h_exp_le : ∫ x, Real.exp (φ x) ∂π ≤ 1) :
    ∫ x, f x * φ x ∂π ≤ ∫ x, f x * Real.log (f x) ∂π := by
  have hpt : ∀ x, f x * φ x - f x * Real.log (f x) ≤ Real.exp (φ x) - f x := by
    intro x
    rcases (hf0 x).eq_or_lt with hfx | hfx
    · simp [← hfx, (Real.exp_pos (φ x)).le]
    · have hu0 : 0 ≤ f x * Real.exp (-φ x) := mul_nonneg hfx.le (Real.exp_pos _).le
      have hconv := sub_one_le_mul_log hu0
      rw [Real.log_mul hfx.ne' (Real.exp_pos _).ne', Real.log_exp] at hconv
      have hmul := mul_le_mul_of_nonneg_right hconv (Real.exp_pos (φ x)).le
      have hexp_cancel : Real.exp (-φ x) * Real.exp (φ x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hlhs : (f x * Real.exp (-φ x) - 1) * Real.exp (φ x) = f x - Real.exp (φ x) := by
        calc
          (f x * Real.exp (-φ x) - 1) * Real.exp (φ x)
              = f x * (Real.exp (-φ x) * Real.exp (φ x)) - Real.exp (φ x) := by ring
          _ = f x - Real.exp (φ x) := by rw [hexp_cancel, mul_one]
      have hrhs :
          f x * Real.exp (-φ x) * (Real.log (f x) + -φ x) * Real.exp (φ x) =
            f x * (Real.log (f x) - φ x) := by
        calc
          f x * Real.exp (-φ x) * (Real.log (f x) + -φ x) * Real.exp (φ x)
              = f x * (Real.log (f x) - φ x) * (Real.exp (-φ x) * Real.exp (φ x)) := by ring
          _ = f x * (Real.log (f x) - φ x) := by rw [hexp_cancel, mul_one]
      rw [hlhs, hrhs] at hmul
      linarith
  have hint_diff :
      ∫ x, f x * φ x ∂π - ∫ x, f x * Real.log (f x) ∂π ≤
        ∫ x, Real.exp (φ x) ∂π - ∫ x, f x ∂π := by
    rw [← integral_sub hfφ hflog, ← integral_sub heφ hf_int]
    exact integral_mono (hfφ.sub hflog) (heφ.sub hf_int) hpt
  linarith

/-- **Adjoint log-density duality identity.** When $\mu \ll \pi$ is a probability measure whose
pushed-forward density $T^\star f$ (with $f = \mathrm{d}\mu / \mathrm{d}\pi$) is uniformly bounded
away from zero and bounded above, $\int f \cdot T(\log T^\star f)\,\mathrm{d}\pi =
\int (T^\star f) \log(T^\star f)\,\mathrm{d}\pi = (\mathrm{H}(\mu T \mid \pi)).\mathrm{toReal}$. -/
theorem integral_mul_markovStepOp_log_adjointOp_eq_toReal_klDiv
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {μ : Measure X} [IsProbabilityMeasure μ] (hμπ : μ ≪ π)
    (hadj_bdd : ∃ c C : ℝ, 0 < c ∧
      ∀ y, c ≤ adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y ∧
        adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y ≤ C) :
    (∫ x, (μ.rnDeriv π x).toReal *
        markovStepOp T
          (fun y ↦ Real.log (adjointOp T π (fun z ↦ (μ.rnDeriv π z).toReal) y)) x ∂π =
      ∫ y, adjointOp T π (fun z ↦ (μ.rnDeriv π z).toReal) y *
        Real.log (adjointOp T π (fun z ↦ (μ.rnDeriv π z).toReal) y) ∂π) ∧
    (∫ y, adjointOp T π (fun z ↦ (μ.rnDeriv π z).toReal) y *
        Real.log (adjointOp T π (fun z ↦ (μ.rnDeriv π z).toReal) y) ∂π =
      (InformationTheory.klDiv (μ.bind T) π).toReal) := by
  let f : X → ℝ := fun z ↦ (μ.rnDeriv π z).toReal
  have hf_int : Integrable f π := Measure.integrable_toReal_rnDeriv
  have hlog_bm : IsBoundedMeasurable (fun y ↦ Real.log (adjointOp T π f y)) :=
    isBoundedMeasurable_log_of_forall_mem_Icc (measurable_adjointOp T π f) hadj_bdd
  have hdual := (integral_mul_adjointOp_of_isBoundedMeasurable hT hf_int hlog_bm).symm
  refine ⟨hdual.trans (integral_congr_ae (ae_of_all π fun y ↦ mul_comm _ _)), ?_⟩
  have hbind_ac : μ.bind T ≪ π := absolutelyContinuous_bind hT hμπ
  rw [toReal_klDiv_prob_of_ac hbind_ac, ← MeasureTheory.integral_toReal_rnDeriv_mul hbind_ac]
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_bind_ae_eq_adjointOp hT hμπ] with y hy
  rw [hy]

end ProofIngredients

/-! ### 2. Main theorem: static hyper-contractivity implies entropy contraction -/

section MainTheorem

variable {X : Type*} [MeasurableSpace X]

/-- **Static hyper-contractivity implies Kullback–Leibler entropy contraction.** For any
measure-preserving Markov transition kernel $T$ on an arbitrary probability space $(X, \pi)$, any
exponents $1 \le p \le q$ satisfying $\|T g\|_{L^q(\pi)} \le \|g\|_{L^p(\pi)}$ for all
$g \in L^p(\pi)$, and any probability measure $\mu$ on $X$,
$\mathrm{H}(\mu T \mid \pi) \le (p / q)\,\mathrm{H}(\mu \mid \pi)$. -/
theorem klDiv_bind_le_div_mul_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) (μ : Measure X) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind T) π ≤
      ENNReal.ofReal (p / q) * InformationTheory.klDiv μ π := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hpq_pos : 0 < p / q := div_pos hp_pos hq_pos
  rcases eq_or_ne (InformationTheory.klDiv μ π) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpq_pos).ne']
    exact le_top
  · obtain ⟨hμπ, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin
    let f : X → ℝ := fun x ↦ (μ.rnDeriv π x).toReal
    have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
    have hf_int : Integrable f π := Measure.integrable_toReal_rnDeriv
    have hf1 : ∫ x, f x ∂π = 1 := by
      have h1 : ∫ x, f x * (1 : ℝ) ∂π = ∫ _, (1 : ℝ) ∂μ :=
        MeasureTheory.integral_toReal_rnDeriv_mul hμπ
      simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h1
    have hflog : Integrable (fun x ↦ f x * Real.log (f x)) π :=
      (MeasureTheory.integrable_rnDeriv_mul_log_iff hμπ).mpr hllr
    have hflog_eq : ∫ x, f x * Real.log (f x) ∂π = (InformationTheory.klDiv μ π).toReal := by
      rw [toReal_klDiv_prob_of_ac hμπ, ← MeasureTheory.integral_toReal_rnDeriv_mul hμπ]
    have hbind_ac : μ.bind T ≪ π := absolutelyContinuous_bind hT hμπ
    rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun g hg_meas ↦ iSup_le fun hg_bdd ↦ ?_
    have hg_bm : IsBoundedMeasurable g := (isBoundedMeasurable_iff g).mpr ⟨hg_meas, hg_bdd⟩
    have heg_int : Integrable (fun y ↦ Real.exp (g y)) π :=
      (exp_of_isBoundedMeasurable hg_bm).integrable_finite
    let Z : ℝ := ∫ y, Real.exp (g y) ∂π
    have hZ_pos : 0 < Z := integral_exp_pos heg_int
    let ψ : X → ℝ := fun y ↦ g y - Real.log Z
    have hψ_bm : IsBoundedMeasurable ψ := hg_bm.sub (isBoundedMeasurable_const (Real.log Z))
    have hψ_exp_le : ∫ y, Real.exp (ψ y) ∂π ≤ 1 := by
      have hdiv : (fun y ↦ Real.exp (ψ y)) = fun y ↦ Real.exp (g y) / Z := by
        ext y
        dsimp only [ψ]
        rw [Real.exp_sub, Real.exp_log hZ_pos]
      rw [hdiv, integral_div, div_self hZ_pos.ne']
    let φ : X → ℝ := fun x ↦ (q / p) * markovStepOp T ψ x
    have hφ_bm : IsBoundedMeasurable φ :=
      (isBoundedMeasurable_markovStepOp T hψ_bm).const_mul (q / p)
    have hφ_exp_le : ∫ x, Real.exp (φ x) ∂π ≤ 1 :=
      integral_exp_div_mul_markovStepOp_le_one hT hp hpq h_hc hψ_bm hψ_exp_le
    have hfφ_int : Integrable (fun x ↦ f x * φ x) π := by
      have hprod := integrable_mul_markovStepOp_of_isBoundedMeasurable hT hf_int hψ_bm
      exact (hprod.const_mul (q / p)).congr
        (ae_of_all π fun x ↦ by dsimp only [φ]; ring)
    have h_gibbs := integral_mul_le_integral_mul_log_of_integral_exp_le_one hf0 hf_int hf1 hflog
      hfφ_int (exp_of_isBoundedMeasurable hφ_bm).integrable_finite hφ_exp_le
    have hlhs_eq :
        ∫ x, f x * φ x ∂π =
          (q / p) * (∫ y, g y ∂(μ.bind T) - Real.log Z) := by
      have hpull : ∫ x, f x * φ x ∂π = (q / p) * ∫ x, f x * markovStepOp T ψ x ∂π := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all π fun x ↦ by dsimp only [φ]; ring)
      have hdual := (integral_mul_adjointOp_of_isBoundedMeasurable hT hf_int hψ_bm).symm
      have hadj_bind : ∫ y, ψ y * adjointOp T π f y ∂π = ∫ y, ψ y ∂(μ.bind T) := by
        rw [← MeasureTheory.integral_toReal_rnDeriv_mul hbind_ac]
        refine integral_congr_ae ?_
        filter_upwards [toReal_rnDeriv_bind_ae_eq_adjointOp hT hμπ] with y hy
        dsimp only [f] at hy ⊢
        rw [hy, mul_comm]
      have hψ_bind : ∫ y, ψ y ∂(μ.bind T) = ∫ y, g y ∂(μ.bind T) - Real.log Z := by
        dsimp only [ψ]
        rw [integral_sub hg_bm.integrable_finite (integrable_const (Real.log Z)),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hpull, hdual, hadj_bind, hψ_bind]
    rw [hlhs_eq, hflog_eq] at h_gibbs
    have hobj_le :
        ∫ y, g y ∂(μ.bind T) - Real.log Z ≤
          (p / q) * (InformationTheory.klDiv μ π).toReal := by
      have hmul := mul_le_mul_of_nonneg_left h_gibbs hpq_pos.le
      have hcancel : (p / q) * ((q / p) * (∫ y, g y ∂(μ.bind T) - Real.log Z)) =
          ∫ y, g y ∂(μ.bind T) - Real.log Z := by
        field_simp [hp_pos.ne', hq_pos.ne']
      rwa [hcancel] at hmul
    calc
      ENNReal.ofReal (∫ y, g y ∂(μ.bind T) - Real.log Z)
          ≤ ENNReal.ofReal ((p / q) * (InformationTheory.klDiv μ π).toReal) :=
        ENNReal.ofReal_le_ofReal hobj_le
      _ = ENNReal.ofReal (p / q) * ENNReal.ofReal (InformationTheory.klDiv μ π).toReal :=
        ENNReal.ofReal_mul hpq_pos.le
      _ = ENNReal.ofReal (p / q) * InformationTheory.klDiv μ π := by
        rw [ENNReal.ofReal_toReal hfin]

/-- **Main result in predicate form.** For any $\pi$-invariant Markov kernel $T$ on a probability
space $(X, \pi)$ and any $1 \le p \le q$, one-step $(p \to q)$-hyper-contractivity implies one-step
relative-entropy contraction with constant $\theta = p / q$. -/
theorem hasEntropyContraction_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) :
    HasEntropyContraction T π (p / q) := by
  rw [hasEntropyContraction_iff]
  intro μ _
  exact klDiv_bind_le_div_mul_of_isHypercontractive hT hp hpq h_hc μ

/-- **Real-valued entropy contraction under hyper-contractivity.** When $\mathrm{H}(\mu \mid \pi)
< \infty$ and $T$ is a $\pi$-invariant $(p \to q)$-hyper-contractive Markov kernel with
$1 \le p \le q$, $(\mathrm{H}(\mu T \mid \pi)).\mathrm{toReal} \le (p / q) \cdot
(\mathrm{H}(\mu \mid \pi)).\mathrm{toReal}$. -/
theorem toReal_klDiv_bind_le_div_mul_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) :
    (InformationTheory.klDiv (μ.bind T) π).toReal ≤
      (p / q) * (InformationTheory.klDiv μ π).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpq_pos : 0 < p / q := div_pos hp_pos (hp_pos.trans_le hpq)
  exact ((hasEntropyContraction_iff_toReal T π hpq_pos).mp
    (hasEntropyContraction_of_isHypercontractive hT hp hpq h_hc) μ hfin).2

/-- **Unpacked `eLpNorm` formulation of static entropy contraction.** For any $\pi$-invariant Markov
kernel $T$ on a probability space $(X, \pi)$ and any parameters $1 \le p \le q$, if
$\|T g\|_{L^q(\pi)} \le \|g\|_{L^p(\pi)}$ for every $g \in L^p(\pi)$, then
$\mathrm{H}(\mu T \mid \pi) \le (p / q)\,\mathrm{H}(\mu \mid \pi)$ for every probability measure
$\mu$ on $X$. -/
theorem klDiv_bind_le_of_eLpNorm_markovStepOp_le
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) π →
      eLpNorm (markovStepOp T g) (ENNReal.ofReal q) π ≤ eLpNorm g (ENNReal.ofReal p) π)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind T) π ≤ ENNReal.ofReal (p / q) * InformationTheory.klDiv μ π :=
  klDiv_bind_le_div_mul_of_isHypercontractive hT hp hpq ((isHypercontractive_iff T π p q).mpr h_hc)
    μ

end MainTheorem

/-! ### 3. Discrete-time iteration and geometric mixing in entropy and total variation -/

section DiscreteTimeIteration

variable {X : Type*} [MeasurableSpace X]

/-- Composition of relative-entropy contractions: if $S$ contracts relative entropy to $\pi$ at rate
$\theta_1 \ge 0$ and the Markov kernel $T$ contracts relative entropy to $\pi$ at rate $\theta_2$,
then $S \circ_k T$ contracts relative entropy to $\pi$ at rate $\theta_1 \theta_2$. -/
theorem HasEntropyContraction.comp {S T : Kernel X X} [IsMarkovKernel T] {π : Measure X}
    {θ₁ θ₂ : ℝ} (hS : HasEntropyContraction S π θ₁) (hT : HasEntropyContraction T π θ₂)
    (hθ₁ : 0 ≤ θ₁) :
    HasEntropyContraction (S ∘ₖ T) π (θ₁ * θ₂) := by
  rw [hasEntropyContraction_iff]
  intro μ _
  rw [← Measure.comp_assoc]
  calc
    InformationTheory.klDiv ((μ.bind T).bind S) π
        ≤ ENNReal.ofReal θ₁ * InformationTheory.klDiv (μ.bind T) π :=
      (hasEntropyContraction_iff S π θ₁).mp hS (μ.bind T)
    _ ≤ ENNReal.ofReal θ₁ * (ENNReal.ofReal θ₂ * InformationTheory.klDiv μ π) :=
      mul_le_mul_right ((hasEntropyContraction_iff T π θ₂).mp hT μ) _
    _ = ENNReal.ofReal (θ₁ * θ₂) * InformationTheory.klDiv μ π := by
      rw [← mul_assoc, ENNReal.ofReal_mul hθ₁]

/-- Iterated relative-entropy contraction: if a Markov kernel $T$ satisfies
`HasEntropyContraction T π θ` with $\theta \ge 0$, then for every $n \in \mathbb{N}$, its $n$-step
kernel power $T^n$ satisfies `HasEntropyContraction (T ^ n) π (θ ^ n)`. -/
theorem HasEntropyContraction.pow {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} {θ : ℝ}
    (h : HasEntropyContraction T π θ) (hθ : 0 ≤ θ) (n : ℕ) :
    HasEntropyContraction (T ^ n) π (θ ^ n) := by
  induction n with
  | zero =>
    rw [hasEntropyContraction_iff]
    intro μ _
    rw [_root_.pow_zero, _root_.pow_zero, Kernel.one_def, Measure.id_comp, ENNReal.ofReal_one,
      one_mul]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, _root_.pow_succ]
    exact ih.comp h (pow_nonneg hθ n)

/-- **$n$-step entropy contraction from one-step hyper-contractivity.** If $T$ is a $\pi$-invariant
Markov kernel satisfying $(p \to q)$-hyper-contractivity with $1 \le p \le q$, then $T^n$ satisfies
entropy contraction with rate $(p / q)^n$ for every $n \in \mathbb{N}$. -/
theorem hasEntropyContraction_pow_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) (n : ℕ) :
    HasEntropyContraction (T ^ n) π ((p / q) ^ n) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  exact (hasEntropyContraction_of_isHypercontractive hT hp hpq h_hc).pow
    (div_nonneg hp_pos.le (hp_pos.trans_le hpq).le) n

/-- **$n$-step Kullback–Leibler geometric decay bound.** For a $\pi$-invariant $(p \to q)$-hyper-
contractive Markov kernel $T$ ($1 \le p \le q$), any probability measure $\mu$, and any
$n \in \mathbb{N}$, $\mathrm{H}(\mu T^n \mid \pi) \le (p / q)^n\,\mathrm{H}(\mu \mid \pi)$. -/
theorem klDiv_bind_pow_le_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    InformationTheory.klDiv (μ.bind (T ^ n)) π ≤
      ENNReal.ofReal ((p / q) ^ n) * InformationTheory.klDiv μ π :=
  (hasEntropyContraction_iff (T ^ n) π ((p / q) ^ n)).mp
    (hasEntropyContraction_pow_of_isHypercontractive hT hp hpq h_hc n) μ

/-- Real-valued $n$-step Kullback–Leibler geometric decay bound when $\mathrm{H}(\mu \mid \pi) <
\infty$: $(\mathrm{H}(\mu T^n \mid \pi)).\mathrm{toReal} \le (p / q)^n \cdot
(\mathrm{H}(\mu \mid \pi)).\mathrm{toReal}$. -/
theorem toReal_klDiv_bind_pow_le_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) (n : ℕ) :
    (InformationTheory.klDiv (μ.bind (T ^ n)) π).toReal ≤
      (p / q) ^ n * (InformationTheory.klDiv μ π).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpq_pow_pos : 0 < (p / q) ^ n := pow_pos (div_pos hp_pos (hp_pos.trans_le hpq)) n
  exact ((hasEntropyContraction_iff_toReal (T ^ n) π hpq_pow_pos).mp
    (hasEntropyContraction_pow_of_isHypercontractive hT hp hpq h_hc n) μ hfin).2

/-- **Geometric convergence to equilibrium in real-valued relative entropy.** When $1 \le p < q$
and $\mathrm{H}(\mu \mid \pi) < \infty$, $(\mathrm{H}(\mu T^n \mid \pi)).\mathrm{toReal} \to 0$ as
$n \to \infty$. -/
theorem tendsto_toReal_klDiv_bind_pow_zero_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (InformationTheory.klDiv (μ.bind (T ^ n)) π).toReal) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hpow : Tendsto (fun n : ℕ ↦ (p / q) ^ n * (InformationTheory.klDiv μ π).toReal)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp_pos.le hq_pos.le)
        ((div_lt_one hq_pos).mpr hpq)).mul_const (InformationTheory.klDiv μ π).toReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ ENNReal.toReal_nonneg)
    (toReal_klDiv_bind_pow_le_of_isHypercontractive hT hp hpq.le h_hc hfin)

/-- **Geometric convergence to equilibrium in extended relative entropy.** When $1 \le p < q$ and
$\mathrm{H}(\mu \mid \pi) < \infty$, $\mathrm{H}(\mu T^n \mid \pi) \to 0$ in
$\mathbb{R}_{\ge 0}^\infty$ as $n \to \infty$. -/
theorem tendsto_klDiv_bind_pow_zero_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) :
    Tendsto (fun n : ℕ ↦ InformationTheory.klDiv (μ.bind (T ^ n)) π) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hreal := tendsto_toReal_klDiv_bind_pow_zero_of_isHypercontractive hT hp hpq h_hc hfin
  have hofReal :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (InformationTheory.klDiv (μ.bind (T ^ n)) π).toReal)
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine hofReal.congr fun n ↦ ?_
  have hpq_pow_pos : 0 < (p / q) ^ n := pow_pos (div_pos hp_pos (hp_pos.trans hpq)) n
  have hne : InformationTheory.klDiv (μ.bind (T ^ n)) π ≠ ∞ :=
    ((hasEntropyContraction_iff_toReal (T ^ n) π hpq_pow_pos).mp
      (hasEntropyContraction_pow_of_isHypercontractive hT hp hpq.le h_hc n) μ hfin).1
  exact ENNReal.ofReal_toReal hne

/-- **$n$-step total-variation mixing bound via Pinsker's inequality.** For a $\pi$-invariant
$(p \to q)$-hyper-contractive Markov kernel $T$ ($1 \le p \le q$) and any probability measure $\mu$
with $\mathrm{H}(\mu \mid \pi) < \infty$,
$d_{\mathrm{TV}}(\mu T^n, \pi) \le \sqrt{((p / q)^n \, (\mathrm{H}(\mu \mid \pi)).\mathrm{toReal})
/ 2}$. -/
theorem probTvDist_bind_pow_le_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) (n : ℕ) :
    probTvDist (μ.bind (T ^ n)) π ≤
      Real.sqrt (((p / q) ^ n * (InformationTheory.klDiv μ π).toReal) / 2) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpq_pow_pos : 0 < (p / q) ^ n := pow_pos (div_pos hp_pos (hp_pos.trans_le hpq)) n
  obtain ⟨hne, htr⟩ := ((hasEntropyContraction_iff_toReal (T ^ n) π hpq_pow_pos).mp
    (hasEntropyContraction_pow_of_isHypercontractive hT hp hpq h_hc n) μ hfin)
  exact (InformationTheory.probTvDist_le_sqrt_half_klDiv hne).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htr zero_le_two))

/-- **Convergence to equilibrium in normalized total-variation distance.** When $1 \le p < q$ and
$\mathrm{H}(\mu \mid \pi) < \infty$, $d_{\mathrm{TV}}(\mu T^n, \pi) \to 0$ as $n \to \infty$. -/
theorem tendsto_probTvDist_bind_pow_zero_of_isHypercontractive
    {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (h_hc : IsHypercontractive T π p q) {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : InformationTheory.klDiv μ π ≠ ∞) :
    Tendsto (fun n : ℕ ↦ probTvDist (μ.bind (T ^ n)) π) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hinner :
      Tendsto (fun n : ℕ ↦ ((p / q) ^ n * (InformationTheory.klDiv μ π).toReal) / 2)
        atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (p / q) ^ n * (InformationTheory.klDiv μ π).toReal)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp_pos.le hq_pos.le)
          ((div_lt_one hq_pos).mpr hpq)).mul_const (InformationTheory.klDiv μ π).toReal
    simpa only [zero_div] using hmul.div_const 2
  have hsqrt :
      Tendsto (fun n : ℕ ↦ Real.sqrt (((p / q) ^ n * (InformationTheory.klDiv μ π).toReal) / 2))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinner
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun n ↦ probTvDist_nonneg (μ.bind (T ^ n)) π)
    (probTvDist_bind_pow_le_of_isHypercontractive hT hp hpq.le h_hc hfin)

end DiscreteTimeIteration

/-! ### 4. Necessity of regularity for the converse: lazy-reset chain on $(\mathbb{N}, \pi)$ -/

section LazyResetSeparation

section GeneralLazyReset

variable {X : Type*} [MeasurableSpace X]

/-- **Lazy-reset transition kernel** $T_\alpha = (1 - \alpha)\,I + \alpha\,\mathbf{1} \otimes \pi$
on a measurable space $X$: from state $x$, stays at $x$ with weight $1 - \alpha$ and resets to a
fresh draw from $\pi$ with weight $\alpha$. -/
noncomputable def lazyReset (π : Measure X) (α : ℝ) : Kernel X X where
  toFun x := ENNReal.ofReal (1 - α) • Measure.dirac x + ENNReal.ofReal α • π
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_const.indicator hs).const_mul _).add measurable_const

/-- Function-coercion unfolding of `lazyReset`. -/
theorem lazyReset_def (π : Measure X) (α : ℝ) :
    ⇑(lazyReset π α) =
      fun x ↦ ENNReal.ofReal (1 - α) • Measure.dirac x + ENNReal.ofReal α • π := rfl

/-- Pointwise slice evaluation of `lazyReset`. -/
@[simp, grind =]
theorem lazyReset_apply (π : Measure X) (α : ℝ) (x : X) :
    lazyReset π α x =
      ENNReal.ofReal (1 - α) • Measure.dirac x + ENNReal.ofReal α • π := rfl

/-- Pushing a probability measure $\mu$ forward along `lazyReset π α` produces the mixture
$(1 - \alpha)\,\mu + \alpha\,\pi$. -/
theorem bind_lazyReset (π : Measure X) (α : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    μ.bind (lazyReset π α) =
      ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • π := by
  ext s hs
  rw [Measure.bind_apply hs (lazyReset π α).aemeasurable]
  simp only [lazyReset_apply, add_apply, smul_apply, smul_eq_mul]
  have hms : Measurable fun x : X ↦ Measure.dirac x s := by
    simpa only [Kernel.id_apply] using Kernel.id.measurable_coe hs
  rw [lintegral_add_left (hms.const_mul _), lintegral_const_mul _ hms,
    MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hid : ∫⁻ x, Measure.dirac x s ∂μ = μ s := by
    have hb := Measure.bind_apply (m := μ) (f := Kernel.id) hs Kernel.id.aemeasurable
    rw [Measure.id_comp] at hb
    simpa only [Kernel.id_apply] using hb.symm
  rw [hid]

/-- For a probability measure $\pi$ and $\alpha \in [0, 1]$, `lazyReset π α` is a Markov kernel. -/
theorem isMarkovKernel_lazyReset (π : Measure X) [IsProbabilityMeasure π] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : IsMarkovKernel (lazyReset π α) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [lazyReset_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]

/-- Every lazy-reset kernel `lazyReset π α` satisfies detailed balance with respect to $\pi$. -/
theorem isReversible_lazyReset (π : Measure X) (α : ℝ) :
    (lazyReset π α).IsReversible π := by
  intro A B hA hB
  have hexpand : ∀ U V : Set X, MeasurableSet V →
      ∫⁻ x in U, lazyReset π α x V ∂π =
        ENNReal.ofReal (1 - α) * π (V ∩ U) + ENNReal.ofReal α * π V * π U := by
    intro U V hV
    have hpt : ∀ x, lazyReset π α x V =
        ENNReal.ofReal (1 - α) * V.indicator 1 x + ENNReal.ofReal α * π V := by
      intro x
      simp [lazyReset_apply, Measure.dirac_apply' x hV]
    simp_rw [hpt]
    have hmV : Measurable (V.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hV
    rw [lintegral_add_left (hmV.const_mul _), lintegral_const_mul _ hmV,
      MeasureTheory.setLIntegral_const, lintegral_indicator hV]
    simp only [Pi.one_apply, MeasureTheory.lintegral_const, Measure.restrict_restrict hV,
      Measure.restrict_apply_univ, one_mul]
  rw [hexpand A B hB, hexpand B A hA, Set.inter_comm B A, mul_right_comm (ENNReal.ofReal α)]

/-- For a probability measure $\pi$ and $\alpha \in [0, 1]$, $\pi$ is invariant under
`lazyReset π α`. -/
theorem invariant_lazyReset (π : Measure X) [IsProbabilityMeasure π] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : (lazyReset π α).Invariant π := by
  have _ : IsMarkovKernel (lazyReset π α) := isMarkovKernel_lazyReset π hα0 hα1
  exact (isReversible_lazyReset π α).invariant

/-- **Exact one-step relative-entropy contraction of `lazyReset`.** For any probability measure
$\pi$ and $\alpha \in [0, 1]$, `lazyReset π α` contracts Kullback–Leibler divergence to $\pi$ with
rate $\theta = 1 - \alpha$:
$\mathrm{H}(\mu T_\alpha \mid \pi) \le (1 - \alpha)\,\mathrm{H}(\mu \mid \pi)$. -/
theorem hasEntropyContraction_lazyReset (π : Measure X) [IsProbabilityMeasure π] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HasEntropyContraction (lazyReset π α) π (1 - α) := by
  rw [hasEntropyContraction_iff]
  intro μ _
  rw [bind_lazyReset]
  let a : ℝ≥0 := Real.toNNReal (1 - α)
  let b : ℝ≥0 := Real.toNNReal α
  have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal (1 - α) := rfl
  have hb_coe : (b : ℝ≥0∞) = ENNReal.ofReal α := rfl
  have hab : a + b = 1 := by
    ext
    simp [a, b, Real.coe_toNNReal (1 - α) (sub_nonneg.mpr hα1), Real.coe_toNNReal α hα0]
  have href : a • π + b • π = π := by
    rw [← add_smul, hab, one_smul]
  rw [← ha_coe, ← hb_coe, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  calc
    InformationTheory.klDiv (a • μ + b • π) π
        = InformationTheory.klDiv (a • μ + b • π) (a • π + b • π) := by rw [href]
    _ ≤ a * InformationTheory.klDiv μ π + b * InformationTheory.klDiv π π :=
      InformationTheory.klDiv_smul_add_smul_le_add hab
    _ = ENNReal.ofReal (1 - α) * InformationTheory.klDiv μ π := by
      rw [InformationTheory.klDiv_self, mul_zero, add_zero, ha_coe]

end GeneralLazyReset

/-- **Geometric$(1/2)$ probability measure on $\mathbb{N}$**, assigning mass $2^{-(n+1)}$ to each
state $n \in \mathbb{N}$. -/
noncomputable def geomHalfMeasure : Measure ℕ :=
  Measure.count.withDensity fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)

/-- Definitional unfolding of `geomHalfMeasure`. -/
theorem geomHalfMeasure_def :
    geomHalfMeasure = Measure.count.withDensity fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) := rfl

/-- Singleton mass of `geomHalfMeasure`: $\pi(\{n\}) = (1 / 2)^{n + 1}$. -/
@[simp, grind =]
theorem geomHalfMeasure_apply_singleton (n : ℕ) :
    geomHalfMeasure {n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [geomHalfMeasure_def, withDensity_apply _ (measurableSet_singleton n),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- `geomHalfMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureGeomHalfMeasure : IsProbabilityMeasure geomHalfMeasure := by
  refine ⟨?_⟩
  rw [geomHalfMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  simp_rw [_root_.pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
    ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- **Failure of one-step hyper-contractivity for the lazy-reset chain on $(\mathbb{N},
\pi_{\mathrm{geom}})$.** For every reset parameter $\alpha \in (0, 1)$ and every exponent pair
$1 \le p < q$, `lazyReset geomHalfMeasure α` is not $(p \to q)$-hyper-contractive with respect to
`geomHalfMeasure`. -/
theorem not_isHypercontractive_lazyReset_geomHalfMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) :
    ¬ IsHypercontractive (lazyReset geomHalfMeasure α) geomHalfMeasure p q := by
  intro h_hc
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have _ : IsMarkovKernel (lazyReset geomHalfMeasure α) :=
    isMarkovKernel_lazyReset geomHalfMeasure hα.1.le hα.2.le
  let δ : ℝ := 1 / p - 1 / q
  have hδ_pos : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq)
  have hbound : ∀ n : ℕ, 1 - α ≤ ((1 / 2 : ℝ) ^ δ) ^ (n + 1) := by
    intro n
    let fn : ℕ → ℝ := ({n} : Set ℕ).indicator fun _ ↦ (1 : ℝ)
    have hfn_bm : IsBoundedMeasurable fn := by
      rw [isBoundedMeasurable_iff]
      refine ⟨Measurable.of_discrete, 1, fun x ↦ ?_⟩
      rcases eq_or_ne x n with rfl | hxn
      · simp [fn]
      · simp [fn, hxn]
    have hfn_lp : MemLp fn (ENNReal.ofReal p) geomHalfMeasure :=
      memLp_of_isBoundedMeasurable hfn_bm _
    have hstep_ge : 1 - α ≤ markovStepOp (lazyReset geomHalfMeasure α) fn n := by
      rw [markovStepOp_apply, integral_indicator (measurableSet_singleton n)]
      simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        lazyReset_apply, add_apply, smul_apply]
      have hdirac : Measure.dirac n ({n} : Set ℕ) = 1 := by simp
      rw [hdirac, mul_one]
      have hfin_add :
          ENNReal.ofReal (1 - α) + ENNReal.ofReal α * geomHalfMeasure {n} ≠ ∞ :=
        ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
      have hle_enn :
          ENNReal.ofReal (1 - α) ≤
            ENNReal.ofReal (1 - α) + ENNReal.ofReal α * geomHalfMeasure {n} := le_self_add
      have htr := ENNReal.toReal_mono hfin_add hle_enn
      rwa [ENNReal.toReal_ofReal h1mα_pos.le] at htr
    have hpt_ind : ∀ x : ℕ,
        ‖(({n} : Set ℕ).indicator (fun _ ↦ 1 - α) x)‖ ≤
          ‖markovStepOp (lazyReset geomHalfMeasure α) fn x‖ := by
      intro x
      by_cases hxn : x = n
      · subst hxn
        simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Real.norm_eq_abs,
          abs_of_pos h1mα_pos, abs_of_nonneg (h1mα_pos.le.trans hstep_ge)]
        exact hstep_ge
      · simp [hxn]
    have hmono_q :
        eLpNorm (({n} : Set ℕ).indicator fun _ ↦ 1 - α) (ENNReal.ofReal q) geomHalfMeasure ≤
          eLpNorm (markovStepOp (lazyReset geomHalfMeasure α) fn)
            (ENNReal.ofReal q) geomHalfMeasure :=
      eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable hpt_ind
    have hhc_n := (isHypercontractive_iff (lazyReset geomHalfMeasure α)
      geomHalfMeasure p q).mp h_hc fn hfn_lp
    have hineq_enn := hmono_q.trans hhc_n
    rw [eLpNorm_indicator_const (measurableSet_singleton n).nullMeasurableSet hq0
        ENNReal.ofReal_ne_top,
      eLpNorm_indicator_const (measurableSet_singleton n).nullMeasurableSet hp0
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le,
      geomHalfMeasure_apply_singleton] at hineq_enn
    have hrhs_ne_top :
        ‖(1 : ℝ)‖ₑ * ((1 / 2 : ℝ≥0∞) ^ (n + 1)) ^ (1 / p) ≠ ∞ :=
      ENNReal.mul_ne_top eNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp_pos.le)
          (ENNReal.pow_ne_top (by norm_num)))
    have hineq_real := ENNReal.toReal_mono hrhs_ne_top hineq_enn
    simp only [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_pos h1mα_pos, abs_one,
      one_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_pow] at hineq_real
    have hhalf_toReal : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_toReal] at hineq_real
    let r : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    have hr_pos : 0 < r := pow_pos (by norm_num) (n + 1)
    have hr_split : r ^ (1 / p) = r ^ δ * r ^ (1 / q) := by
      rw [← Real.rpow_add hr_pos]
      dsimp only [δ]
      ring_nf
    change (1 - α) * r ^ (1 / q) ≤ r ^ (1 / p) at hineq_real
    rw [hr_split] at hineq_real
    have h1mα_le : 1 - α ≤ r ^ δ :=
      le_of_mul_le_mul_right hineq_real (Real.rpow_pos_of_pos hr_pos (1 / q))
    have hr_pow : r ^ δ = ((1 / 2 : ℝ) ^ δ) ^ (n + 1) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ δ) (n + 1),
        ← Real.rpow_natCast (1 / 2 : ℝ) (n + 1),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    rwa [hr_pow] at h1mα_le
  have hbase_nn : 0 ≤ (1 / 2 : ℝ) ^ δ := Real.rpow_nonneg (by norm_num) δ
  have hbase_lt : (1 / 2 : ℝ) ^ δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ_pos
  have htend : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ δ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).comp (tendsto_add_atTop_nat 1)
  have hle_zero : 1 - α ≤ 0 := ge_of_tendsto' htend hbound
  linarith

/-- **Separation between reversible entropy contraction and one-step hyper-contractivity without
regularity.** There exists a probability measure $\pi$ on $\mathbb{N}$ such that for every strict
contraction rate $\theta \in (0, 1)$, there is a $\pi$-reversible (hence $\pi$-invariant) Markov
kernel $T$ satisfying one-step relative-entropy contraction at rate $\theta$, yet failing one-step
$(p \to q)$-hyper-contractivity for every $1 \le p < q$. -/
theorem exists_reversible_hasEntropyContraction_not_isHypercontractive :
    ∃ (π : Measure ℕ) (_ : IsProbabilityMeasure π),
      ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 1 →
        ∃ (T : Kernel ℕ ℕ) (_ : IsMarkovKernel T),
          T.IsReversible π ∧ T.Invariant π ∧ HasEntropyContraction T π θ ∧
            ∀ {p q : ℝ}, 1 ≤ p → p < q → ¬ IsHypercontractive T π p q := by
  refine ⟨geomHalfMeasure, inferInstance, fun {θ} hθ ↦ ?_⟩
  let α : ℝ := 1 - θ
  have hα : α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  have h1mα : 1 - α = θ := sub_sub_cancel 1 θ
  refine ⟨lazyReset geomHalfMeasure α,
    isMarkovKernel_lazyReset geomHalfMeasure hα.1.le hα.2.le,
    isReversible_lazyReset geomHalfMeasure α,
    invariant_lazyReset geomHalfMeasure hα.1.le hα.2.le,
    h1mα ▸ hasEntropyContraction_lazyReset geomHalfMeasure hα.1.le hα.2.le,
    fun hp hpq ↦ not_isHypercontractive_lazyReset_geomHalfMeasure hα hp hpq⟩

end LazyResetSeparation

end Papers.arxiv_2602_17305
