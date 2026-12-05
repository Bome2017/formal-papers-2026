module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383. Original
paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2602_04383.ReplicaSymmetric
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Enriched Free Energy, Convex Conjugate, and Hopf–Lax Analysis (`arXiv:2602.04383v1`)

Formalizes Section 2 (Steps 1 and 2) of Jean-Christophe Mourrat and Adrien Schertzer, *"On the
local nature of the de Almeida–Thouless line for mixed $p$-spin glasses"*
(`The_generalized_AT-line.tex`, `arXiv:2602.04383v1`):

1. **Enriched free energy**:
   the normalized enriched free energy `enrichedFreeEnergy`, integrability of
   $\log\cosh(\sqrt{2l}\,Z)$ under the standard Gaussian law, vanishing of the annealed
   normalization `integral_enrichedIntegrand_eq_one`, and exact infinite-temperature evaluation
   `enrichedFreeEnergy_zero_beta` at $\beta = 0$.
2. **Convex conjugate and mixed $p$-spin counterexample model**:
   the Legendre–Fenchel conjugate `covLegendre` of $\xi_0$ on $[0, \infty)$, nonnegativity and
   upper-bound guards, the mixed SK + $p$-spin perturbation coefficients
   `mixedCounterexampleCoeffs` for $\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$ ($p \ge 3$),
   exact covariance and derivative evaluations, and the Young-inequality conjugate bound
   `covLegendre_mixedCounterexample_le`.
3. **Sixth-order $\log\cosh$ Gaussian bound and Hopf–Lax deduction**:
   the global Taylor upper bound $\log\cosh x \le \frac{1}{2}x^2 - \frac{1}{12}x^4 +
   \frac{1}{45}x^6$, the resulting Gaussian expectation bound `integral_log_cosh_sqrt_sub_le`,
   the unconditional Hopf–Lax upper bounds (`paperParisiInf_le_hopfLax_term`,
   `paperParisiInf_le_hopfLax`, `tendsto_paperFreeEnergy_le_hopfLax`,
   `paperParisiInf_le_hopfLax_enriched`, and `tendsto_paperFreeEnergy_le_hopfLax_enriched`), and the
   resulting strict RS breakdown `paperParisiInf_mixedCounterexample_lt_rsZero` at $l = C^{-1}$.

## Main declarations

- `Papers.arxiv_2602_04383.enrichedFreeEnergy`,
  `Papers.arxiv_2602_04383.integral_enrichedIntegrand_eq_one`,
  `Papers.arxiv_2602_04383.enrichedFreeEnergy_zero_beta`.
- `Papers.arxiv_2602_04383.covLegendre`,
  `Papers.arxiv_2602_04383.covLegendre_nonneg_of_pos`,
  `Papers.arxiv_2602_04383.mixedCounterexampleCoeffs`,
  `Papers.arxiv_2602_04383.isFiniteNonnegPSpinCoeffs_mixedCounterexample`,
  `Papers.arxiv_2602_04383.xi0_mixedCounterexample`,
  `Papers.arxiv_2602_04383.xi0Deriv_mixedCounterexample`,
  `Papers.arxiv_2602_04383.xi0SecondDeriv_mixedCounterexample`,
  `Papers.arxiv_2602_04383.xi0SecondDeriv_mixedCounterexample_zero`,
  `Papers.arxiv_2602_04383.covLegendre_mixedCounterexample_le`.
- `Papers.arxiv_2602_04383.integral_log_cosh_sqrt_sub_le`,
  `Papers.arxiv_2602_04383.paperParisiInf_le_hopfLax_term`,
  `Papers.arxiv_2602_04383.paperParisiInf_le_hopfLax`,
  `Papers.arxiv_2602_04383.tendsto_paperFreeEnergy_le_hopfLax`,
  `Papers.arxiv_2602_04383.paperParisiInf_le_hopfLax_enriched`,
  `Papers.arxiv_2602_04383.tendsto_paperFreeEnergy_le_hopfLax_enriched`,
  `Papers.arxiv_2602_04383.paperParisiInf_mixedCounterexample_lt_rsZero`.
-/

@[expose] public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 2, Step 1a: Enriched Free Energy and Infinite-Temperature Factorization -/

section EnrichedFreeEnergy

/-- Normalized enriched finite-volume free energy
$F_N^{\circ}(\beta, l) = -\frac{1}{N}\,\mathbb{E}\log E_0 \exp(\beta H_N(\sigma) -
\frac{N\beta^2}{2}\xi_0(1) + \sqrt{2l}\,z \cdot \sigma - l N)$ (`eq:enriched`). -/
noncomputable def enrichedFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (z : Fin N → Ω → ℝ) (β l : ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∫ ω, Real.log ((1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
    Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω -
      (N : ℝ) * β ^ 2 / 2 * xi0 c 1 +
      Real.sqrt (2 * l) * (∑ i : Fin N, z i ω * isingSpin (σ i)) - l * (N : ℝ))) ∂P

lemma enrichedFreeEnergy_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (z : Fin N → Ω → ℝ) (β l : ℝ) :
    enrichedFreeEnergy P c g z β l =
      -(1 / (N : ℝ)) * ∫ ω, Real.log ((1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
        Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω -
          (N : ℝ) * β ^ 2 / 2 * xi0 c 1 +
          Real.sqrt (2 * l) * (∑ i : Fin N, z i ω * isingSpin (σ i)) - l * (N : ℝ))) ∂P :=
  rfl

private lemma zero_le_log_cosh (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (Real.one_le_cosh x)

private lemma log_cosh_le_abs (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  have hcosh : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  exact (Real.log_le_log (Real.cosh_pos x) hcosh).trans_eq (Real.log_exp |x|)

private lemma integrable_log_cosh_mul_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log (Real.cosh (a * x))) (gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.log (Real.cosh (a * x))) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      fun x ↦ (Real.cosh_pos (a * x)).ne'
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |a|).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_log_cosh (a * x)), ← abs_mul]
  exact log_cosh_le_abs (a * x)

private lemma sum_exp_enriched_zero_beta (N : ℕ) (v : Fin N → ℝ) (l : ℝ) :
    (∑ σ : Fin N → Bool,
      Real.exp (Real.sqrt (2 * l) * (∑ i : Fin N, v i * isingSpin (σ i)) - l * (N : ℝ))) =
      Real.exp (-l * (N : ℝ)) *
        ((2 : ℝ) ^ N * ∏ i : Fin N, Real.cosh (Real.sqrt (2 * l) * v i)) := by
  have hterm (σ : Fin N → Bool) :
      Real.exp (Real.sqrt (2 * l) * (∑ i : Fin N, v i * isingSpin (σ i)) - l * (N : ℝ)) =
        Real.exp (-l * (N : ℝ)) *
          ∏ i : Fin N, Real.exp (Real.sqrt (2 * l) * v i * isingSpin (σ i)) := by
    have hexp :
        Real.sqrt (2 * l) * (∑ i : Fin N, v i * isingSpin (σ i)) - l * (N : ℝ) =
          -l * (N : ℝ) + ∑ i : Fin N, Real.sqrt (2 * l) * v i * isingSpin (σ i) := by
      rw [Finset.mul_sum, sub_eq_neg_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, Real.exp_add, Real.exp_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦
    Real.exp (Real.sqrt (2 * l) * v i * isingSpin b)]
  have hcoord (i : Fin N) :
      (∑ b : Bool, Real.exp (Real.sqrt (2 * l) * v i * isingSpin b)) =
        2 * Real.cosh (Real.sqrt (2 * l) * v i) := by
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
    ring
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact infinite-temperature factorization
$F_N^{\circ}(0, l) = -\mathbb{E}[\log\cosh(\sqrt{2l}\,z_1)] + l$ for $N \ge 1$ when each $z_i$
has standard Gaussian law $\mathcal{N}(0, 1)$. -/
theorem enrichedFreeEnergy_zero_beta {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) {z : Fin N → Ω → ℝ}
    (hz : ∀ i : Fin N, HasLaw (z i) (gaussianReal 0 1) P) (l : ℝ) :
    enrichedFreeEnergy P c g z 0 l =
      -(∫ x, Real.log (Real.cosh (Real.sqrt (2 * l) * x)) ∂gaussianReal 0 1) + l := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℝ := Real.sqrt (2 * l)
  let φ : ℝ → ℝ := fun x ↦ Real.log (Real.cosh (a * x))
  have hφ_cont : Continuous φ :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      fun x ↦ (Real.cosh_pos (a * x)).ne'
  have hint_i (i : Fin N) : Integrable (fun ω ↦ φ (z i ω)) P := by
    have hmap : Integrable φ (Measure.map (z i) P) := by
      rw [(hz i).map_eq]
      exact integrable_log_cosh_mul_gaussianReal a
    exact hmap.comp_aemeasurable (hz i).aemeasurable
  have hpt (ω : Ω) :
      Real.log ((1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
        Real.exp (0 * pSpinHamiltonian (pSpinWeight c) g σ ω -
          (N : ℝ) * 0 ^ 2 / 2 * xi0 c 1 +
          Real.sqrt (2 * l) * (∑ i : Fin N, z i ω * isingSpin (σ i)) - l * (N : ℝ))) =
        -l * (N : ℝ) + ∑ i : Fin N, φ (z i ω) := by
    have hsimp :
        (∑ σ : Fin N → Bool,
          Real.exp (0 * pSpinHamiltonian (pSpinWeight c) g σ ω -
            (N : ℝ) * 0 ^ 2 / 2 * xi0 c 1 +
            Real.sqrt (2 * l) * (∑ i : Fin N, z i ω * isingSpin (σ i)) - l * (N : ℝ))) =
          Real.exp (-l * (N : ℝ)) *
            ((2 : ℝ) ^ N * ∏ i : Fin N, Real.cosh (a * z i ω)) := by
      simpa [a] using sum_exp_enriched_zero_beta N (fun i ↦ z i ω) l
    have hcancel :
        (1 / (2 : ℝ) ^ N) *
          (Real.exp (-l * (N : ℝ)) * ((2 : ℝ) ^ N * ∏ i : Fin N, Real.cosh (a * z i ω))) =
            Real.exp (-l * (N : ℝ)) * ∏ i : Fin N, Real.cosh (a * z i ω) := by
      field_simp
    rw [hsimp, hcancel,
      Real.log_mul (Real.exp_pos _).ne'
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.cosh_pos _).ne'),
      Real.log_exp, Real.log_prod fun i _ ↦ (Real.cosh_pos _).ne']
  simp_rw [enrichedFreeEnergy_def, hpt]
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hsum : (∑ i : Fin N, ∫ ω, φ (z i ω) ∂P) = (N : ℝ) * ∫ x, φ x ∂gaussianReal 0 1 := by
    have hint_eq (i : Fin N) : (∫ ω, φ (z i ω) ∂P) = ∫ x, φ x ∂gaussianReal 0 1 :=
      (hz i).integral_comp hφ_cont.aestronglyMeasurable
    simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hdiv :
      -(1 / (N : ℝ)) * (-l * (N : ℝ) + (N : ℝ) * ∫ x, φ x ∂gaussianReal 0 1) =
        -(∫ x, φ x ∂gaussianReal 0 1) + l := by
    field_simp [hN0]
    ring
  exact hdiv

/-- Vanishing of the annealed enriched free energy (Section 2, Step 1, line 396): for independent
standard Gaussian $p$-spin couplings `g` and independent standard Gaussian fields `z`, the
normalized annealed enriched expectation over $P \otimes Q$ equals $1$. -/
theorem integral_enrichedIntegrand_eq_one {N : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω₁} {Q : Measure Ω₂} {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {g : PSpinCouplingIndex N → Ω₁ → ℝ}
    (hdis : IsStandardGaussianDisorder P g) {z : Fin N → Ω₂ → ℝ} (hz_indep : iIndepFun z Q)
    (hz : ∀ i : Fin N, HasLaw (z i) (gaussianReal 0 1) Q) (β : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω : Ω₁ × Ω₂, (1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
      Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω.1 -
        (N : ℝ) * β ^ 2 / 2 * xi0 c 1 +
        Real.sqrt (2 * l) * (∑ i : Fin N, z i ω.2 * isingSpin (σ i)) - l * (N : ℝ))
      ∂(P.prod Q) = 1 := by
  have : IsProbabilityMeasure P := hdis.1
  have : IsProbabilityMeasure Q := hz_indep.isProbabilityMeasure
  let a : ℝ := Real.sqrt (2 * l)
  have ha2 : a ^ 2 = 2 * l := Real.sq_sqrt (by positivity)
  let f : (Fin N → Bool) → Ω₁ → ℝ := fun σ ω₁ ↦
    Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω₁ - (N : ℝ) * β ^ 2 / 2 * xi0 c 1)
  let h : (Fin N → Bool) → Ω₂ → ℝ := fun σ ω₂ ↦
    Real.exp (a * (∑ i : Fin N, z i ω₂ * isingSpin (σ i)) - l * (N : ℝ))
  have hf_int (σ : Fin N → Bool) : Integrable (f σ) P := by
    have h1 := (integrable_exp_mul_pSpinHamiltonian hc.isAdmissiblePSpinWeights_sqrt hdis β σ)
      |>.const_mul (Real.exp (-((N : ℝ) * β ^ 2 / 2 * xi0 c 1)))
    refine h1.congr (Eventually.of_forall fun ω₁ ↦ ?_)
    dsimp only [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hf_eq (σ : Fin N → Bool) : (∫ ω₁, f σ ω₁ ∂P) = 1 := by
    have hmul : (fun ω₁ ↦ f σ ω₁) =
        fun ω₁ ↦ Real.exp (-((N : ℝ) * β ^ 2 / 2 * xi0 c 1)) *
          Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω₁) := by
      ext ω₁
      dsimp only [f]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul, integral_const_mul,
      integral_exp_mul_pSpinHamiltonian hc.isAdmissiblePSpinWeights_sqrt hdis β σ,
      ← xi0_def, ← Real.exp_add]
    have hexp0 : -((N : ℝ) * β ^ 2 / 2 * xi0 c 1) +
        (β ^ 2 / 2) * ((N : ℝ) * xi0 c 1) = 0 := by ring
    rw [hexp0, Real.exp_zero]
  have hh_int_and_eq (σ : Fin N → Bool) : Integrable (h σ) Q ∧ (∫ ω₂, h σ ω₂ ∂Q) = 1 := by
    let Y : Fin N → Ω₂ → ℝ := fun i ω₂ ↦ isingSpin (σ i) * z i ω₂
    have hindY : iIndepFun Y Q :=
      hz_indep.comp (fun i x ↦ isingSpin (σ i) * x) (fun i ↦ measurable_const_mul _)
    have hY_meas : ∀ i : Fin N, AEMeasurable (Y i) Q :=
      fun i ↦ (hz i).aemeasurable.const_mul (isingSpin (σ i))
    have hY_mgf (i : Fin N) : mgf (Y i) Q a = Real.exp l := by
      have hmul : mgf (Y i) Q a = mgf (z i) Q (isingSpin (σ i) * a) := by
        simpa [Y] using mgf_const_mul (μ := Q) (X := z i) (t := a) (isingSpin (σ i))
      rw [hmul, mgf_gaussianReal (hz i)]
      have hspin : (isingSpin (σ i)) ^ 2 = 1 := by cases σ i <;> simp
      have hexp :
          0 * (isingSpin (σ i) * a) + ((1 : ℝ≥0) : ℝ) * (isingSpin (σ i) * a) ^ 2 / 2 = l := by
        rw [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, hspin, one_mul, ha2]
        ring
      rw [hexp]
    have hsum_mgf : mgf (∑ i ∈ Finset.univ, Y i) Q a = Real.exp (l * (N : ℝ)) := by
      rw [hindY.mgf_sum₀ hY_meas Finset.univ]
      simp_rw [hY_mgf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul]
      congr 1
      ring
    have hint_sum : Integrable (fun ω₂ ↦ Real.exp (a * (∑ i : Fin N, Y i ω₂))) Q := by
      have hpos : 0 < mgf (∑ i ∈ Finset.univ, Y i) Q a := by
        rw [hsum_mgf]
        exact Real.exp_pos _
      simpa only [Finset.sum_apply] using mgf_pos_iff.mp hpos
    have hint_h : Integrable (h σ) Q := by
      refine (hint_sum.const_mul (Real.exp (-(l * (N : ℝ))))).congr
        (Eventually.of_forall fun ω₂ ↦ ?_)
      dsimp only [h, Y]
      rw [← Real.exp_add]
      congr 1
      have hcomm : ∑ i : Fin N, isingSpin (σ i) * z i ω₂ =
          ∑ i : Fin N, z i ω₂ * isingSpin (σ i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    have heq_h : (∫ ω₂, h σ ω₂ ∂Q) = 1 := by
      have hmul : (fun ω₂ ↦ h σ ω₂) =
          fun ω₂ ↦ Real.exp (-(l * (N : ℝ))) * Real.exp (a * (∑ i : Fin N, Y i ω₂)) := by
        ext ω₂
        dsimp only [h, Y]
        rw [← Real.exp_add]
        congr 1
        have hcomm : ∑ i : Fin N, isingSpin (σ i) * z i ω₂ =
            ∑ i : Fin N, z i ω₂ * isingSpin (σ i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm]
        ring
      rw [hmul, integral_const_mul]
      have hmgf_int : (∫ ω₂, Real.exp (a * (∑ i : Fin N, Y i ω₂)) ∂Q) =
          Real.exp (l * (N : ℝ)) := by
        simpa [mgf, Finset.sum_apply] using hsum_mgf
      rw [hmgf_int, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact ⟨hint_h, heq_h⟩
  have hterm_int (σ : Fin N → Bool) :
      Integrable (fun ω : Ω₁ × Ω₂ ↦ f σ ω.1 * h σ ω.2) (P.prod Q) :=
    (hf_int σ).mul_prod (hh_int_and_eq σ).1
  have hterm_eq (σ : Fin N → Bool) :
      (∫ ω : Ω₁ × Ω₂, f σ ω.1 * h σ ω.2 ∂(P.prod Q)) = 1 := by
    rw [integral_prod_mul (f σ) (h σ), hf_eq σ, (hh_int_and_eq σ).2, mul_one]
  have hrew :
      (fun ω : Ω₁ × Ω₂ ↦ (1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
        Real.exp (β * pSpinHamiltonian (pSpinWeight c) g σ ω.1 -
          (N : ℝ) * β ^ 2 / 2 * xi0 c 1 +
          Real.sqrt (2 * l) * (∑ i : Fin N, z i ω.2 * isingSpin (σ i)) - l * (N : ℝ))) =
      fun ω : Ω₁ × Ω₂ ↦ (1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool, f σ ω.1 * h σ ω.2 := by
    ext ω
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [f, h, a]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hterm_int σ]
  simp only [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact one_div_mul_cancel (by positivity)

end EnrichedFreeEnergy

/-! ### Section 2, Steps 1b & 2a: Convex Conjugate and Mixed $p$-Spin Perturbation -/

section LegendreAndCounterexample

/-- Legendre–Fenchel convex conjugate $\xi_0^\ast(a) = \sup_{r \ge 0} (a r - \xi_0(r))$ on
$[0, \infty)$. -/
noncomputable def covLegendre (c : ℕ → ℝ) (a : ℝ) : ℝ :=
  sSup ((fun r : ℝ ↦ a * r - xi0 c r) '' Set.Ici 0)

lemma covLegendre_def (c : ℕ → ℝ) (a : ℝ) :
    covLegendre c a = sSup ((fun r : ℝ ↦ a * r - xi0 c r) '' Set.Ici 0) := rfl

/-- Upper-bound guard for `covLegendre c a` when `a ≤ 0`. -/
theorem bddAbove_covLegendre_of_nonpos (c : ℕ → ℝ) {a : ℝ} (ha : a ≤ 0) :
    BddAbove ((fun r : ℝ ↦ a * r - xi0 c r) '' Set.Ici 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h1 : a * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hr
  have h2 : 0 ≤ xi0 c r := xi0_nonneg hr
  linarith

/-- Upper-bound guard for `covLegendre c a` for all `a : ℝ` whenever `c` has finite support and
$\xi_0(1) > 0$. -/
theorem bddAbove_covLegendre_of_pos {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hpos : 0 < xi0 c 1) (a : ℝ) :
    BddAbove ((fun r : ℝ ↦ a * r - xi0 c r) '' Set.Ici 0) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  refine ⟨max |a| (a ^ 2 / (4 * xi0 c 1)), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  by_cases hr1 : r ≤ 1
  · have har : a * r ≤ |a| :=
      (le_abs_self (a * r)).trans <| by
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_of_le_one_right (abs_nonneg a) hr1
    exact le_trans (by linarith [xi0_nonneg (c := c) hr]) (le_max_left _ _)
  · push Not at hr1
    have hquad : xi0 c 1 * r ^ 2 ≤ xi0 c r := by
      rw [xi0_eq_sum hc hP r, xi0_eq_sum hc hP 1, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [one_pow, mul_one]
      have hrk : r ^ 2 ≤ r ^ (k + 2) := by
        rw [pow_add, mul_comm (r ^ k)]
        exact le_mul_of_one_le_right (sq_nonneg r) (one_le_pow₀ hr1.le)
      exact mul_le_mul_of_nonneg_left hrk (hc.nonneg (k + 2))
    have hsq : 0 ≤ xi0 c 1 * (r - a / (2 * xi0 c 1)) ^ 2 :=
      mul_nonneg hpos.le (sq_nonneg _)
    have hcomp : a * r - xi0 c 1 * r ^ 2 ≤ a ^ 2 / (4 * xi0 c 1) := by
      have hid :
          xi0 c 1 * (r - a / (2 * xi0 c 1)) ^ 2 =
            xi0 c 1 * r ^ 2 - a * r + a ^ 2 / (4 * xi0 c 1) := by
        field_simp [hpos.ne']
        ring
      linarith
    exact le_trans (by linarith) (le_max_right _ _)

/-- Nonnegativity $\xi_0^\ast(a) \ge 0$ when `a ≤ 0` (attained at $r = 0$). -/
theorem covLegendre_nonneg_of_nonpos (c : ℕ → ℝ) {a : ℝ} (ha : a ≤ 0) :
    0 ≤ covLegendre c a :=
  le_csSup (bddAbove_covLegendre_of_nonpos c ha) ⟨0, le_rfl, by simp⟩

/-- Nonnegativity $\xi_0^\ast(a) \ge 0$ when $\xi_0(1) > 0$ (since $a \cdot 0 - \xi_0(0) = 0$). -/
theorem covLegendre_nonneg_of_pos {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hpos : 0 < xi0 c 1) (a : ℝ) : 0 ≤ covLegendre c a :=
  le_csSup (bddAbove_covLegendre_of_pos hc hpos a) ⟨0, le_rfl, by simp⟩

/-- Mixed SK + $p$-spin counterexample coefficients corresponding to
$\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$. -/
noncomputable def mixedCounterexampleCoeffs (p : ℕ) (C : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (0 : ℕ → ℝ) 2 (1 / 2)) p (C ^ p / (p : ℝ))

lemma mixedCounterexampleCoeffs_def (p : ℕ) (C : ℝ) :
    mixedCounterexampleCoeffs p C =
      Function.update (Function.update (0 : ℕ → ℝ) 2 (1 / 2)) p (C ^ p / (p : ℝ)) := rfl

@[simp, grind =] lemma mixedCounterexampleCoeffs_self (p : ℕ) (C : ℝ) :
    mixedCounterexampleCoeffs p C p = C ^ p / (p : ℝ) := by
  simp [mixedCounterexampleCoeffs_def]

@[simp, grind =] lemma mixedCounterexampleCoeffs_two {p : ℕ} (hp : 3 ≤ p) (C : ℝ) :
    mixedCounterexampleCoeffs p C 2 = 1 / 2 := by
  simp [mixedCounterexampleCoeffs_def, show (2 : ℕ) ≠ p by omega]

lemma mixedCounterexampleCoeffs_of_ne {p k : ℕ} (hk2 : k ≠ 2) (hkp : k ≠ p) (C : ℝ) :
    mixedCounterexampleCoeffs p C k = 0 := by
  simp [mixedCounterexampleCoeffs_def, hk2, hkp]

/-- `mixedCounterexampleCoeffs p C` satisfies `IsFiniteNonnegPSpinCoeffs` for $p \ge 3$ and
$C \ge 0$. -/
theorem isFiniteNonnegPSpinCoeffs_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hC : 0 ≤ C) :
    IsFiniteNonnegPSpinCoeffs (mixedCounterexampleCoeffs p C) := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ mixedCounterexampleCoeffs_of_ne (by omega) (by omega) C, ?_⟩
  · by_cases hkp : k = p
    · subst hkp; rw [mixedCounterexampleCoeffs_self]; positivity
    · by_cases hk2 : k = 2
      · subst hk2; rw [mixedCounterexampleCoeffs_two hp]; norm_num
      · rw [mixedCounterexampleCoeffs_of_ne hk2 hkp]
  · refine (({2, p} : Set ℕ).toFinite).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot
    push Not at hnot
    exact hk (mixedCounterexampleCoeffs_of_ne hnot.1 hnot.2 C)

private lemma mixedCounterexample_support_bound {p : ℕ} (hp : 3 ≤ p) (C : ℝ) (k : ℕ)
    (hk : p + 1 ≤ k) : mixedCounterexampleCoeffs p C k = 0 :=
  mixedCounterexampleCoeffs_of_ne (by omega) (by omega) C

private lemma sum_range_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) (f : ℕ → ℝ)
    (hf_other : ∀ k : ℕ, k ≠ 0 → k ≠ p - 2 → f k = 0) :
    (∑ k ∈ Finset.range (p + 1), f k) = f 0 + f (p - 2) := by
  have hmem0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  have hmemp : p - 2 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  have hne : p - 2 ≠ 0 := by omega
  rw [← Finset.add_sum_erase _ _ hmem0,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hmemp⟩)]
  have hrest : ∑ k ∈ ((Finset.range (p + 1)).erase 0).erase (p - 2), f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact hf_other k hk.2.1 hk.1
  rw [hrest, add_zero]

/-- Exact evaluation $\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$ for
`mixedCounterexampleCoeffs p C`. -/
theorem xi0_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hC : 0 ≤ C) (r : ℝ) :
    xi0 (mixedCounterexampleCoeffs p C) r = r ^ 2 / 2 + (C * r) ^ p / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [xi0_eq_sum (isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hC)
    (mixedCounterexample_support_bound hp C) r]
  have hsum := sum_range_mixedCounterexample hp
    (fun k ↦ mixedCounterexampleCoeffs p C (k + 2) * r ^ (k + 2))
    (fun k hk0 hkp ↦ by
      rw [mixedCounterexampleCoeffs_of_ne (by omega) (by omega), zero_mul])
  rw [hsum, show (0 : ℕ) + 2 = 2 by omega, show p - 2 + 2 = p by omega,
    mixedCounterexampleCoeffs_two hp, mixedCounterexampleCoeffs_self, mul_pow]
  field_simp [hp0]

/-- Exact evaluation $\xi_0'(r) = r + C^p r^{p-1}$ for `mixedCounterexampleCoeffs p C`. -/
theorem xi0Deriv_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hC : 0 ≤ C) (r : ℝ) :
    xi0Deriv (mixedCounterexampleCoeffs p C) r = r + C ^ p * r ^ (p - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [xi0Deriv_eq_sum (isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hC)
    (mixedCounterexample_support_bound hp C) r]
  have hsum := sum_range_mixedCounterexample hp
    (fun k ↦ ((k + 2 : ℕ) : ℝ) * mixedCounterexampleCoeffs p C (k + 2) * r ^ (k + 1))
    (fun k hk0 hkp ↦ by
      rw [mixedCounterexampleCoeffs_of_ne (by omega) (by omega), mul_zero, zero_mul])
  rw [hsum, show (0 : ℕ) + 2 = 2 by omega, show p - 2 + 2 = p by omega,
    show p - 2 + 1 = p - 1 by omega, mixedCounterexampleCoeffs_two hp,
    mixedCounterexampleCoeffs_self]
  simp only [Nat.cast_ofNat]
  field_simp [hp0]
  ring

/-- Exact evaluation $\xi_0''(r) = 1 + (p - 1) C^p r^{p-2}$ for `mixedCounterexampleCoeffs p C`. -/
theorem xi0SecondDeriv_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hC : 0 ≤ C) (r : ℝ) :
    xi0SecondDeriv (mixedCounterexampleCoeffs p C) r =
      1 + ((p - 1 : ℕ) : ℝ) * C ^ p * r ^ (p - 2) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [xi0SecondDeriv_eq_sum (isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hC)
    (mixedCounterexample_support_bound hp C) r]
  have hsum := sum_range_mixedCounterexample hp
    (fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
      mixedCounterexampleCoeffs p C (k + 2) * r ^ k)
    (fun k hk0 hkp ↦ by
      rw [mixedCounterexampleCoeffs_of_ne (by omega) (by omega), mul_zero, zero_mul])
  rw [hsum, show (0 : ℕ) + 2 = 2 by omega, show p - 2 + 2 = p by omega,
    show p - 2 + 1 = p - 1 by omega, mixedCounterexampleCoeffs_two hp,
    mixedCounterexampleCoeffs_self]
  simp only [Nat.cast_ofNat, pow_zero, mul_one]
  field_simp [hp0]
  ring

/-- At $r = 0$, $\xi_0''(0) = 1$ independently of $C \ge 0$ when $p \ge 3$. -/
@[simp, grind =] theorem xi0SecondDeriv_mixedCounterexample_zero {p : ℕ} (hp : 3 ≤ p) {C : ℝ}
    (hC : 0 ≤ C) : xi0SecondDeriv (mixedCounterexampleCoeffs p C) 0 = 1 := by
  rw [xi0SecondDeriv_mixedCounterexample hp hC 0, zero_pow (by omega : p - 2 ≠ 0)]
  ring

/-- Young-inequality conjugate bound
$\xi_0^\ast(a) \le \frac{p-1}{p}\bigl(\frac{a}{C}\bigr)^{\frac{p}{p-1}}$ for $p \ge 3$, $C > 0$,
and $a \ge 0$. -/
theorem covLegendre_mixedCounterexample_le {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hC : 0 < C) {a : ℝ}
    (ha : 0 ≤ a) :
    covLegendre (mixedCounterexampleCoeffs p C) a ≤
      (((p : ℝ) - 1) / (p : ℝ)) * (a / C) ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt
  have hne_nonempty : ((fun r : ℝ ↦ a * r - xi0 (mixedCounterexampleCoeffs p C) r) ''
      Set.Ici 0).Nonempty :=
    ⟨0 - xi0 (mixedCounterexampleCoeffs p C) 0, 0, le_rfl, by simp⟩
  refine csSup_le hne_nonempty ?_
  rintro _ ⟨r, hr, rfl⟩
  dsimp only
  rw [xi0_mixedCounterexample hp hC.le r]
  have hw1 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hw2 : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := by positivity
  have hwsum : 1 / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ) = 1 := by field_simp [hp_pos.ne']; ring
  have hx : 0 ≤ (C * r) ^ p := pow_nonneg (mul_nonneg hC.le hr) p
  have hy : 0 ≤ (a / C) ^ ((p : ℝ) / ((p : ℝ) - 1)) := Real.rpow_nonneg (div_nonneg ha hC.le) _
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx hy hwsum
  have hxp : ((C * r) ^ p) ^ (1 / (p : ℝ)) = C * r := by
    rw [← Real.rpow_natCast (C * r) p, ← Real.rpow_mul (mul_nonneg hC.le hr),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hyq : ((a / C) ^ ((p : ℝ) / ((p : ℝ) - 1))) ^ (((p : ℝ) - 1) / (p : ℝ)) = a / C := by
    rw [← Real.rpow_mul (div_nonneg ha hC.le),
      div_mul_div_cancel₀ hp1_pos.ne', div_self hp_pos.ne', Real.rpow_one]
  have hcancel : C * r * (a / C) = a * r := by field_simp [hC.ne']
  rw [hxp, hyq, hcancel] at hyoung
  have hr2 : 0 ≤ r ^ 2 / 2 := by positivity
  linarith [show (1 / (p : ℝ)) * (C * r) ^ p = (C * r) ^ p / (p : ℝ) by ring]

end LegendreAndCounterexample

/-! ### Section 2, Steps 1c & 2b: Gaussian Taylor Bound and Hopf–Lax Breakdown -/

section HopfLaxDeduction

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf0 : f 0 = 0)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt).continuousOn
      (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by rw [(hf y).deriv]; exact hf' y (Set.mem_Ici.mp (interior_subset hy))
  rw [← hf0]
  exact hmono (by simp) hx hx

private lemma log_cosh_le_sixth_order_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.cosh x) ≤ x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  let g5 : ℝ → ℝ := fun t ↦
    (75 * t ^ 2 + (10 / 3) * t ^ 4) * Real.cosh t +
      (61 * t + (79 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.sinh t
  let g4 : ℝ → ℝ := fun t ↦
    (5 * t + (47 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.cosh t +
      (-5 + 28 * t ^ 2 + (8 / 3) * t ^ 4) * Real.sinh t
  let g3 : ℝ → ℝ := fun t ↦
    (5 * t ^ 2 + 2 * t ^ 4) * Real.cosh t +
      (-5 * t + (23 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.sinh t
  let g2 : ℝ → ℝ := fun t ↦
    (-t + (7 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.cosh t +
      (1 - 2 * t ^ 2 + (4 / 3) * t ^ 4) * Real.sinh t
  let g1 : ℝ → ℝ := fun t ↦
    (-t ^ 2 + (2 / 3) * t ^ 4) * Real.cosh t +
      (t - (1 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.sinh t
  let g0 : ℝ → ℝ := fun t ↦
    (t - (1 / 3) * t ^ 3 + (2 / 15) * t ^ 5) * Real.cosh t - Real.sinh t
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 - Real.log (Real.cosh t)
  have hg5_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g5 t := fun t ht ↦ by
    have hc := (Real.cosh_pos t).le
    have hs := Real.sinh_nonneg_iff.mpr ht
    dsimp only [g5]
    positivity
  have hg4_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g4 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := g4) (f' := g5) (fun u ↦ by
      have hp1 : HasDerivAt (fun s ↦ 5 * s + (47 / 3) * s ^ 3 + (2 / 15) * s ^ 5)
          (5 + 47 * u ^ 2 + (2 / 3) * u ^ 4) u :=
        ((((hasDerivAt_id u).const_mul (5 : ℝ)).fun_add
          ((hasDerivAt_pow 3 u).const_mul (47 / 3 : ℝ))).fun_add
            ((hasDerivAt_pow 5 u).const_mul (2 / 15 : ℝ))).congr_deriv (by norm_num; ring)
      have hp2 : HasDerivAt (fun s ↦ -5 + 28 * s ^ 2 + (8 / 3) * s ^ 4)
          (56 * u + (32 / 3) * u ^ 3) u :=
        (((hasDerivAt_const u (-5 : ℝ)).fun_add
          ((hasDerivAt_pow 2 u).const_mul (28 : ℝ))).fun_add
            ((hasDerivAt_pow 4 u).const_mul (8 / 3 : ℝ))).congr_deriv (by norm_num; ring)
      exact ((hp1.fun_mul (Real.hasDerivAt_cosh u)).fun_add
        (hp2.fun_mul (Real.hasDerivAt_sinh u))).congr_deriv (by dsimp only [g5]; ring))
      (by simp [g4]) hg5_nn ht
  have hg3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g3 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := g3) (f' := g4) (fun u ↦ by
      have hp1 : HasDerivAt (fun s ↦ 5 * s ^ 2 + 2 * s ^ 4) (10 * u + 8 * u ^ 3) u :=
        (((hasDerivAt_pow 2 u).const_mul (5 : ℝ)).fun_add
          ((hasDerivAt_pow 4 u).const_mul (2 : ℝ))).congr_deriv (by norm_num; ring)
      have hp2 : HasDerivAt (fun s ↦ -5 * s + (23 / 3) * s ^ 3 + (2 / 15) * s ^ 5)
          (-5 + 23 * u ^ 2 + (2 / 3) * u ^ 4) u :=
        ((((hasDerivAt_id u).const_mul (-5 : ℝ)).fun_add
          ((hasDerivAt_pow 3 u).const_mul (23 / 3 : ℝ))).fun_add
            ((hasDerivAt_pow 5 u).const_mul (2 / 15 : ℝ))).congr_deriv (by norm_num; ring)
      exact ((hp1.fun_mul (Real.hasDerivAt_cosh u)).fun_add
        (hp2.fun_mul (Real.hasDerivAt_sinh u))).congr_deriv (by dsimp only [g4]; ring))
      (by simp [g3]) hg4_nn ht
  have hg2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := g2) (f' := g3) (fun u ↦ by
      have hp1 : HasDerivAt (fun s ↦ -s + (7 / 3) * s ^ 3 + (2 / 15) * s ^ 5)
          (-1 + 7 * u ^ 2 + (2 / 3) * u ^ 4) u :=
        ((((hasDerivAt_id u).fun_neg).fun_add
          ((hasDerivAt_pow 3 u).const_mul (7 / 3 : ℝ))).fun_add
            ((hasDerivAt_pow 5 u).const_mul (2 / 15 : ℝ))).congr_deriv (by norm_num; ring)
      have hp2 : HasDerivAt (fun s ↦ 1 - 2 * s ^ 2 + (4 / 3) * s ^ 4)
          (-4 * u + (16 / 3) * u ^ 3) u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_sub
          ((hasDerivAt_pow 2 u).const_mul (2 : ℝ))).fun_add
            ((hasDerivAt_pow 4 u).const_mul (4 / 3 : ℝ))).congr_deriv (by norm_num; ring)
      exact ((hp1.fun_mul (Real.hasDerivAt_cosh u)).fun_add
        (hp2.fun_mul (Real.hasDerivAt_sinh u))).congr_deriv (by dsimp only [g3]; ring))
      (by simp [g2]) hg3_nn ht
  have hg1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := g1) (f' := g2) (fun u ↦ by
      have hp1 : HasDerivAt (fun s ↦ -s ^ 2 + (2 / 3) * s ^ 4)
          (-2 * u + (8 / 3) * u ^ 3) u :=
        ((hasDerivAt_pow 2 u).fun_neg.fun_add
          ((hasDerivAt_pow 4 u).const_mul (2 / 3 : ℝ))).congr_deriv (by norm_num; ring)
      have hp2 : HasDerivAt (fun s ↦ s - (1 / 3) * s ^ 3 + (2 / 15) * s ^ 5)
          (1 - u ^ 2 + (2 / 3) * u ^ 4) u :=
        (((hasDerivAt_id u).fun_sub
          ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ))).fun_add
            ((hasDerivAt_pow 5 u).const_mul (2 / 15 : ℝ))).congr_deriv (by norm_num; ring)
      exact ((hp1.fun_mul (Real.hasDerivAt_cosh u)).fun_add
        (hp2.fun_mul (Real.hasDerivAt_sinh u))).congr_deriv (by dsimp only [g2]; ring))
      (by simp [g1]) hg2_nn ht
  have hg0_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g0 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := g0) (f' := g1) (fun u ↦ by
      have hp : HasDerivAt (fun s ↦ s - (1 / 3) * s ^ 3 + (2 / 15) * s ^ 5)
          (1 - u ^ 2 + (2 / 3) * u ^ 4) u :=
        (((hasDerivAt_id u).fun_sub
          ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ))).fun_add
            ((hasDerivAt_pow 5 u).const_mul (2 / 15 : ℝ))).congr_deriv (by norm_num; ring)
      exact ((hp.fun_mul (Real.hasDerivAt_cosh u)).fun_sub (Real.hasDerivAt_sinh u)).congr_deriv
        (by dsimp only [g1]; ring))
      (by simp [g0]) hg1_nn ht
  have hf_nn : 0 ≤ f x :=
    nonneg_of_hasDerivAt_nonneg (f := f) (f' := fun u ↦ g0 u / Real.cosh u) (fun u ↦ by
      have hpoly : HasDerivAt (fun s ↦ s ^ 2 / 2 - s ^ 4 / 12 + s ^ 6 / 45)
          (u - (1 / 3) * u ^ 3 + (2 / 15) * u ^ 5) u :=
        ((((hasDerivAt_pow 2 u).div_const 2).fun_sub
          ((hasDerivAt_pow 4 u).div_const 12)).fun_add
            ((hasDerivAt_pow 6 u).div_const 45)).congr_deriv (by norm_num; ring)
      have hlog :
          HasDerivAt (fun s ↦ Real.log (Real.cosh s)) (Real.sinh u / Real.cosh u) u :=
        (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
      refine (hpoly.fun_sub hlog).congr_deriv ?_
      dsimp only [g0]
      field_simp [(Real.cosh_pos u).ne'])
      (by simp [f])
      (fun u hu ↦ div_nonneg (hg0_nn u hu) (Real.cosh_pos u).le) hx
  dsimp only [f] at hf_nn
  linarith

/-- Global sixth-order Taylor upper bound
$\log(\cosh x) \le \frac{1}{2}x^2 - \frac{1}{12}x^4 + \frac{1}{45}x^6$ for all $x \in \mathbb{R}$.
-/
theorem log_cosh_le_sixth_order (x : ℝ) :
    Real.log (Real.cosh x) ≤ x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  rcases le_total 0 x with hx | hx
  · exact log_cosh_le_sixth_order_nonneg hx
  · have h := log_cosh_le_sixth_order_nonneg (neg_nonneg.mpr hx)
    rw [Real.cosh_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    linarith

private lemma integrable_pow_two_mul_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k)) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) ((2 * k : ℕ) : ℝ≥0) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
    have hint := hmem.integrable_norm_rpow (by positivity) ENNReal.coe_ne_top
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast,
      pow_mul, sq_abs, ← pow_mul]

/-- Quantitative Gaussian Taylor bound
$\mathbb{E}[\log\cosh(\sqrt{2l}\,Z)] - l \le -l^2 + \frac{8}{3}l^3$ for $l \ge 0$ and
$Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_log_cosh_sqrt_sub_le (l : ℝ) (hl : 0 ≤ l) :
    (∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) - l ≤
      -l ^ 2 + (8 / 3) * l ^ 3 := by
  let a : ℝ := Real.sqrt (2 * l)
  have ha2 : a ^ 2 = 2 * l := Real.sq_sqrt (by positivity)
  have hint0 : Integrable (fun z : ℝ ↦ Real.log (Real.cosh (a * z))) (gaussianReal 0 1) :=
    integrable_log_cosh_mul_gaussianReal a
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_pow_two_mul_gaussianReal 1
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    simpa using integrable_pow_two_mul_gaussianReal 2
  have hint6 : Integrable (fun z : ℝ ↦ z ^ 6) (gaussianReal 0 1) := by
    simpa using integrable_pow_two_mul_gaussianReal 3
  have hint12 : Integrable (fun z : ℝ ↦ l * z ^ 2 - (l ^ 2 / 3) * z ^ 4) (gaussianReal 0 1) :=
    (hint2.const_mul l).sub (hint4.const_mul (l ^ 2 / 3))
  have hint3 : Integrable (fun z : ℝ ↦ ((8 / 45) * l ^ 3) * z ^ 6) (gaussianReal 0 1) :=
    hint6.const_mul ((8 / 45) * l ^ 3)
  have hmono :
      (∫ z : ℝ, Real.log (Real.cosh (a * z)) ∂gaussianReal 0 1) ≤
        ∫ z : ℝ, (l * z ^ 2 - (l ^ 2 / 3) * z ^ 4) +
          ((8 / 45) * l ^ 3) * z ^ 6 ∂gaussianReal 0 1 :=
    integral_mono hint0 (hint12.add hint3) fun z ↦ by
      dsimp only
      have hpt := log_cosh_le_sixth_order (a * z)
      have hpow :
          (a * z) ^ 2 / 2 - (a * z) ^ 4 / 12 + (a * z) ^ 6 / 45 =
            l * z ^ 2 - (l ^ 2 / 3) * z ^ 4 + ((8 / 45) * l ^ 3) * z ^ 6 := by
        calc (a * z) ^ 2 / 2 - (a * z) ^ 4 / 12 + (a * z) ^ 6 / 45
            = (a ^ 2) * z ^ 2 / 2 - (a ^ 2) ^ 2 * z ^ 4 / 12 + (a ^ 2) ^ 3 * z ^ 6 / 45 := by
                ring
          _ = (2 * l) * z ^ 2 / 2 - (2 * l) ^ 2 * z ^ 4 / 12 + (2 * l) ^ 3 * z ^ 6 / 45 := by
                rw [ha2]
          _ = l * z ^ 2 - (l ^ 2 / 3) * z ^ 4 + ((8 / 45) * l ^ 3) * z ^ 6 := by ring
      linarith
  have hlin :
      (∫ z : ℝ, (l * z ^ 2 - (l ^ 2 / 3) * z ^ 4) +
        ((8 / 45) * l ^ 3) * z ^ 6 ∂gaussianReal 0 1) =
        l * (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) -
          (l ^ 2 / 3) * (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) +
          ((8 / 45) * l ^ 3) * (∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1) := by
    rw [integral_add hint12 hint3,
      integral_sub (hint2.const_mul l) (hint4.const_mul (l ^ 2 / 3)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hm2 : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm4 : (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hm6 : (∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1) = 15 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
    have hdf : Nat.doubleFactorial (2 * 3 - 1) = 15 := by decide
    simpa [hdf] using h
  rw [hlin, hm2, hm4, hm6] at hmono
  dsimp only [a] at hmono
  linarith

private lemma integral_log_cosh_beta_mul_sqrt (c : ℕ → ℝ) (q β : ℝ) :
    (∫ z, Real.log (Real.cosh (0 + β * Real.sqrt (xi0Deriv c q) * z)) ∂gaussianReal 0 1) =
      ∫ z, Real.log (Real.cosh (Real.sqrt (β ^ 2 * xi0Deriv c q) * z)) ∂gaussianReal 0 1 := by
  have hsqrt : Real.sqrt (β ^ 2 * xi0Deriv c q) = |β| * Real.sqrt (xi0Deriv c q) := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  congr 1
  ext z
  rcases le_or_gt 0 β with hβ | hβ
  · rw [hsqrt, abs_of_nonneg hβ, zero_add]
  · have heq :
        0 + β * Real.sqrt (xi0Deriv c q) * z = -(|β| * Real.sqrt (xi0Deriv c q) * z) := by
      rw [abs_of_neg hβ]
      ring
    rw [heq, Real.cosh_neg, hsqrt]

private lemma covLegendre_eq_of_xi0Deriv_eq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {a q : ℝ} (hq : 0 ≤ q) (hqa : xi0Deriv c q = a) :
    covLegendre c a = a * q - xi0 c q := by
  refine le_antisymm ?_ (le_csSup (bddAbove_covLegendre_of_pos hc hxi a) ⟨q, hq, rfl⟩)
  refine csSup_le ⟨0 - xi0 c 0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  dsimp only
  let g : ℝ → ℝ := fun x ↦ a * x - xi0 c x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (a - xi0Deriv c x) x := fun x ↦
    (((hasDerivAt_id x).const_mul a).fun_sub (hasDerivAt_xi0 hc x)).congr_deriv (by ring)
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt
  change g r ≤ g q
  rcases le_total r q with hrq | hqr
  · have hmono : MonotoneOn g (Set.Icc 0 q) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 q) hg_cont.continuousOn
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [(hg_deriv x).deriv, ← hqa]
          have hxIcc := interior_subset hx
          exact sub_nonneg.mpr (monotoneOn_xi0Deriv hc hxIcc.1 hq hxIcc.2)
    exact hmono ⟨hr, hrq⟩ ⟨hq, le_rfl⟩ hrq
  · have hanti : AntitoneOn g (Set.Ici q) :=
      antitoneOn_of_deriv_nonpos (convex_Ici q) hg_cont.continuousOn
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [(hg_deriv x).deriv, ← hqa]
          have hxIci : q ≤ x := interior_subset hx
          exact sub_nonpos.mpr (monotoneOn_xi0Deriv hc hq (hq.trans hxIci) hxIci)
    exact hanti le_rfl hqr hqr

/-- Pointwise Hopf–Lax upper bound (`eq:HopfLax`, Section 2, Step 1): for any `l ≥ 0`,
$\inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) \le \frac{\beta^2}{2}\xi_0(1) +
\mathbb{E}[\log\cosh(\sqrt{2l}\,Z)] - l +
\frac{\beta^2}{2}\xi_0^\ast\bigl(\frac{2l}{\beta^2}\bigr)$.
-/
theorem paperParisiInf_le_hopfLax_term {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) {l : ℝ} (hl : 0 ≤ l) :
    paperParisiInf c β 0 ≤
      (β ^ 2 / 2) * xi0 c 1 +
        (∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) - l +
        (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2)) := by
  let t : ℝ := β ^ 2 / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  change paperParisiInf c β 0 ≤
    t * xi0 c 1 + (∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) - l +
      t * covLegendre c (l / t)
  rcases le_total l (t * xi0Deriv c 1) with hle | hlt
  · have hivt : l / t ∈ Set.Icc (xi0Deriv c 0) (xi0Deriv c 1) := by
      rw [xi0Deriv_zero]
      exact ⟨div_nonneg hl ht.le, (div_le_iff₀ ht).mpr (by linarith)⟩
    obtain ⟨q, hq, hq_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (continuous_xi0Deriv hc).continuousOn hivt
    have hcov := covLegendre_eq_of_xi0Deriv_eq hc hxi hq.1 hq_eq
    have hparisi := (paperParisiInf_le_paperParisiFunctional hc β 0 (parisiDirac q hq)).trans_eq
      (paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0)
    rw [rsFreeEnergy_def, integral_log_cosh_beta_mul_sqrt] at hparisi
    have h2l : β ^ 2 * xi0Deriv c q = 2 * l := by
      rw [hq_eq]
      dsimp only [t]
      field_simp [ht.ne']
    have halg :
        (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q) =
          t * xi0 c 1 - l + t * ((l / t) * q - xi0 c q) := by
      rw [hq_eq]
      dsimp only [t]
      field_simp [ht.ne']
      ring
    rw [h2l, halg, ← hcov] at hparisi
    linarith
  · have hq1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hparisi := (paperParisiInf_le_paperParisiFunctional hc β 0 (parisiDirac 1 hq1)).trans_eq
      (paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq1 β 0)
    rw [rsFreeEnergy_one, integral_log_cosh_beta_mul_sqrt] at hparisi
    have h2l1 : β ^ 2 * xi0Deriv c 1 = 2 * (t * xi0Deriv c 1) := by dsimp only [t]; ring
    rw [h2l1] at hparisi
    let a₁ : ℝ := Real.sqrt (2 * (t * xi0Deriv c 1))
    let a₂ : ℝ := Real.sqrt (2 * l)
    have ha12 : a₁ ≤ a₂ := Real.sqrt_le_sqrt (by linarith)
    have hint_le :
        (∫ z, Real.log (Real.cosh (a₁ * z)) ∂gaussianReal 0 1) ≤
          ∫ z, Real.log (Real.cosh (a₂ * z)) ∂gaussianReal 0 1 := by
      refine integral_mono (integrable_log_cosh_mul_gaussianReal a₁)
        (integrable_log_cosh_mul_gaussianReal a₂) fun z ↦ ?_
      refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.mpr ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right ha12 (abs_nonneg z)
    have hleg : (l / t) * 1 - xi0 c 1 ≤ covLegendre c (l / t) :=
      le_csSup (bddAbove_covLegendre_of_pos hc hxi (l / t)) ⟨1, zero_le_one, rfl⟩
    have htleg : 0 ≤ t * xi0 c 1 - l + t * covLegendre c (l / t) := by
      have hmul := mul_le_mul_of_nonneg_left hleg ht.le
      have hid : t * ((l / t) * 1 - xi0 c 1) = l - t * xi0 c 1 := by
        field_simp [ht.ne']
      linarith
    have hparisi2 : paperParisiInf c β 0 ≤
        ∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1 :=
      hparisi.trans hint_le
    linarith

/-- Unconditional Hopf–Lax variational upper bound (`eq:HopfLax`, Section 2, Step 1): for
$\xi_0(1) > 0$ and $\beta \ne 0$,
$\inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) \le \frac{\beta^2}{2}\xi_0(1) -
\sup_{l \ge 0}\bigl\{F^{\circ}(0, l) -
\frac{\beta^2}{2}\xi_0^\ast\bigl(\frac{2l}{\beta^2}\bigr)\bigr\}$. -/
theorem paperParisiInf_le_hopfLax {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) :
    paperParisiInf c β 0 ≤
      (β ^ 2 / 2) * xi0 c 1 -
        sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
          v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
            (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} := by
  let S : Set ℝ := {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
    v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
      (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))}
  have hne : S.Nonempty :=
    ⟨-(∫ z, Real.log (Real.cosh (Real.sqrt (2 * 0) * z)) ∂gaussianReal 0 1) + 0 -
      (β ^ 2 / 2) * covLegendre c (0 / (β ^ 2 / 2)), 0, le_rfl, rfl⟩
  have hsup : sSup S ≤ (β ^ 2 / 2) * xi0 c 1 - paperParisiInf c β 0 := by
    refine csSup_le hne ?_
    rintro _ ⟨l, hl, rfl⟩
    linarith [paperParisiInf_le_hopfLax_term hc hxi hβ hl]
  change paperParisiInf c β 0 ≤ (β ^ 2 / 2) * xi0 c 1 - sSup S
  linarith

/-- Thermodynamic-limit Hopf–Lax upper bound (`eq:HopfLax`): for $\xi_0(1) > 0$ and
$\beta \ne 0$, the limiting zero-field free energy $L = \lim_{N \to \infty} F_N(\beta, 0)$ exists
and satisfies $L \le \frac{\beta^2}{2}\xi_0(1) - \sup_{l \ge 0}\bigl\{F^{\circ}(0, l) -
\frac{\beta^2}{2}\xi_0^\ast\bigl(\frac{2l}{\beta^2}\bigr)\bigr\}$. -/
theorem tendsto_paperFreeEnergy_le_hopfLax.{u} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ paperFreeEnergy (P N) c (g N) β 0) atTop (𝓝 L) ∧
      L ≤ (β ^ 2 / 2) * xi0 c 1 -
        sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
          v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
            (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} :=
  ⟨paperParisiInf c β 0, tendsto_paperFreeEnergy_eq_paperParisiInf.{u} hc β 0 Ω P g hdis,
    paperParisiInf_le_hopfLax hc hxi hβ⟩

/-- Hopf–Lax variational upper bound (`eq:HopfLax`, lines 418–431) written directly with the
enriched free energy $F_N^{\circ}(0, l)$ inside the supremum over $l \ge 0$. -/
theorem paperParisiInf_le_hopfLax_enriched {N : ℕ} (hN : 1 ≤ N) {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0)
    (g' : PSpinCouplingIndex N → Ω' → ℝ) {z : Fin N → Ω' → ℝ}
    (hz : ∀ i : Fin N, HasLaw (z i) (gaussianReal 0 1) Q) :
    paperParisiInf c β 0 ≤
      (β ^ 2 / 2) * xi0 c 1 -
        sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
          v = enrichedFreeEnergy Q c g' z 0 l -
            (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} := by
  have hset :
      {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
        v = enrichedFreeEnergy Q c g' z 0 l - (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} =
      {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
        v = -(∫ x, Real.log (Real.cosh (Real.sqrt (2 * l) * x)) ∂gaussianReal 0 1) + l -
          (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    simp_rw [enrichedFreeEnergy_zero_beta hN c g' hz]
  rw [hset]
  exact paperParisiInf_le_hopfLax hc hxi hβ

/-- Thermodynamic-limit Hopf–Lax upper bound (`eq:HopfLax`, lines 418–431) written directly with
the enriched free energy $F_N^{\circ}(0, l)$ inside the supremum over $l \ge 0$. -/
theorem tendsto_paperFreeEnergy_le_hopfLax_enriched.{u, v} {M : ℕ} (hM : 1 ≤ M)
    {Ω' : Type v} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1)
    {β : ℝ} (hβ : β ≠ 0) (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N))
    (g' : PSpinCouplingIndex M → Ω' → ℝ) {z : Fin M → Ω' → ℝ}
    (hz : ∀ i : Fin M, HasLaw (z i) (gaussianReal 0 1) Q) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ paperFreeEnergy (P N) c (g N) β 0) atTop (𝓝 L) ∧
      L ≤ (β ^ 2 / 2) * xi0 c 1 -
        sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
          v = enrichedFreeEnergy Q c g' z 0 l -
            (β ^ 2 / 2) * covLegendre c (l / (β ^ 2 / 2))} :=
  ⟨paperParisiInf c β 0, tendsto_paperFreeEnergy_eq_paperParisiInf.{u} hc β 0 Ω P g hdis,
    paperParisiInf_le_hopfLax_enriched hM hc hxi hβ g' hz⟩

private lemma bddAbove_hopfLax_set {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hpos : 0 < xi0 c 1) {t : ℝ} (ht : 0 < t) :
    BddAbove {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
      v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
        t * covLegendre c (l / t)} := by
  refine ⟨t * xi0 c 1, ?_⟩
  rintro _ ⟨l, _, rfl⟩
  have hint_nn :
      0 ≤ ∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1 :=
    integral_nonneg fun z ↦ zero_le_log_cosh _
  have hleg : l / t - xi0 c 1 ≤ covLegendre c (l / t) := by
    have h1 : (l / t) * 1 - xi0 c 1 ≤ covLegendre c (l / t) :=
      le_csSup (bddAbove_covLegendre_of_pos hc hpos (l / t)) ⟨1, zero_le_one, rfl⟩
    linarith
  have htleg : l - t * xi0 c 1 ≤ t * covLegendre c (l / t) := by
    have := mul_le_mul_of_nonneg_left hleg ht.le
    have hlt : t * (l / t - xi0 c 1) = l - t * xi0 c 1 := by field_simp [ht.ne']
    linarith
  linarith

/-- Unconditional strict RS breakdown at zero field for the mixed SK + $p$-spin perturbation
$\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$: for any $p \ge 3$ and $\beta > 0$, there exists
$C_0 > 0$ such that for all $C \ge C_0$,
$\inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) < \frac{\beta^2}{2}\xi_0(1)$. -/
theorem paperParisiInf_mixedCounterexample_lt_rsZero {p : ℕ} (hp : 3 ≤ p) {β : ℝ} (hβ : 0 < β) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      paperParisiInf (mixedCounterexampleCoeffs p C) β 0 <
        (β ^ 2 / 2) * xi0 (mixedCounterexampleCoeffs p C) 1 := by
  let t : ℝ := β ^ 2 / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  refine ⟨max 8 (1 + t⁻¹ * (3 : ℝ) ^ p), by positivity, fun C hC ↦ ?_⟩
  have hC8 : (8 : ℝ) ≤ C := (le_max_left _ _).trans hC
  have hCpow : 1 + t⁻¹ * (3 : ℝ) ^ p ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC8
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hCpos.le
  have hxi1_pos : 0 < xi0 (mixedCounterexampleCoeffs p C) 1 := by
    rw [xi0_mixedCounterexample hp hCpos.le 1]; positivity
  let l : ℝ := C⁻¹
  have hl : 0 ≤ l := inv_nonneg.mpr hCpos.le
  have hsup :
      -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
        t * covLegendre (mixedCounterexampleCoeffs p C) (l / t) ≤
        sSup {v : ℝ | ∃ l' : ℝ, 0 ≤ l' ∧
          v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l') * z)) ∂gaussianReal 0 1) + l' -
            t * covLegendre (mixedCounterexampleCoeffs p C) (l' / t)} :=
    le_csSup (bddAbove_hopfLax_set hc hxi1_pos ht) ⟨l, hl, rfl⟩
  have hL := paperParisiInf_le_hopfLax hc hxi1_pos hβ.ne'
  change paperParisiInf (mixedCounterexampleCoeffs p C) β 0 ≤
    t * xi0 (mixedCounterexampleCoeffs p C) 1 -
      sSup {v : ℝ | ∃ l' : ℝ, 0 ≤ l' ∧
        v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l') * z)) ∂gaussianReal 0 1) + l' -
          t * covLegendre (mixedCounterexampleCoeffs p C) (l' / t)} at hL
  change paperParisiInf (mixedCounterexampleCoeffs p C) β 0 <
    t * xi0 (mixedCounterexampleCoeffs p C) 1
  have htaylor := integral_log_cosh_sqrt_sub_le l hl
  have hleg := covLegendre_mixedCounterexample_le hp hCpos (div_nonneg hl ht.le)
  have harg : (l / t) / C = C⁻¹ ^ 2 / t := by
    dsimp only [l]; field_simp [hCpos.ne', ht.ne']
  rw [harg] at hleg
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt
  have hsplit : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp [hp1_pos.ne']; ring
  have hbase_pos : 0 < C⁻¹ ^ 2 / t := by positivity
  have hrpow_split :
      (C⁻¹ ^ 2 / t) ^ ((p : ℝ) / ((p : ℝ) - 1)) =
        (C⁻¹ ^ 2 / t) * (C⁻¹ ^ 2 / t) ^ (1 / ((p : ℝ) - 1)) := by
    rw [hsplit, Real.rpow_add hbase_pos, Real.rpow_one]
  have hCsq : t⁻¹ * (3 : ℝ) ^ (p - 1) ≤ C ^ 2 := by
    have h1 : (1 : ℝ) ≤ C := by linarith
    have h2 : (3 : ℝ) ^ (p - 1) ≤ (3 : ℝ) ^ p :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le p 1)
    have h3 : t⁻¹ * (3 : ℝ) ^ (p - 1) ≤ t⁻¹ * (3 : ℝ) ^ p :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
    nlinarith
  have hbase_le : C⁻¹ ^ 2 / t ≤ (1 / 3 : ℝ) ^ ((p : ℝ) - 1) := by
    have hcast : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast, Real.rpow_natCast, one_div, inv_pow, inv_pow, div_eq_mul_inv,
      ← mul_inv, inv_le_inv₀ (mul_pos (sq_pos_of_pos hCpos) ht) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hCsq ht.le
    rwa [mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  have hdelta_le : (C⁻¹ ^ 2 / t) ^ (1 / ((p : ℝ) - 1)) ≤ 1 / 3 := by
    have h1 := Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity : 0 ≤ 1 / ((p : ℝ) - 1))
    rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at h1
  have hleg_term :
      t * covLegendre (mixedCounterexampleCoeffs p C) (l / t) ≤ (1 / 3) * C⁻¹ ^ 2 := by
    have htleg := mul_le_mul_of_nonneg_left hleg ht.le
    rw [hrpow_split] at htleg
    have hprod :
        t * ((((p : ℝ) - 1) / (p : ℝ)) * ((C⁻¹ ^ 2 / t) * (C⁻¹ ^ 2 / t) ^ (1 / ((p : ℝ) - 1)))) =
          (((p : ℝ) - 1) / (p : ℝ)) * (C⁻¹ ^ 2 / t) ^ (1 / ((p : ℝ) - 1)) * C⁻¹ ^ 2 := by
      field_simp [ht.ne']
    rw [hprod] at htleg
    have hfrac : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hcoeff :
        (((p : ℝ) - 1) / (p : ℝ)) * (C⁻¹ ^ 2 / t) ^ (1 / ((p : ℝ) - 1)) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hbase_pos.le _)).trans
        (by linarith)
    exact htleg.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg C⁻¹))
  have hcube : (8 / 3 : ℝ) * l ^ 3 ≤ (1 / 3) * C⁻¹ ^ 2 := by
    dsimp only [l]
    have hinv8 : C⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hC8
    have hpow3 : C⁻¹ ^ 3 = C⁻¹ * C⁻¹ ^ 2 := by ring
    rw [hpow3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C⁻¹)
  have hl2 : l ^ 2 = C⁻¹ ^ 2 := rfl
  have hposC2 : 0 < (1 / 3 : ℝ) * C⁻¹ ^ 2 := by positivity
  linarith

end HopfLaxDeduction

end Papers.arxiv_2602_04383
