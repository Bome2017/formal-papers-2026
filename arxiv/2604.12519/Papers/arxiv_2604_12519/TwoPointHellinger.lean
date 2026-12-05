module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
   Problems", arXiv:2604.12519 (v1), https://arxiv.org/abs/2604.12519v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.BernoulliHellinger
public import PaperLib.Probability.Decision.BoundedRiskMeasure
public import Papers.arxiv_2604_12519.ScalarMinimization

import PaperLib.InformationTheory.FDivergence.Kernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Interactive Statistical Decision Making and Two-Point Hellinger--CVaR Lower Bounds

This module formalizes the Interactive Statistical Decision Making (ISDM) setup (Section 2),
the bounded-hinge and Bayesian CVaR lower bounds (`cor:hinge-lower`, `cor:cvar-lower-bt`,
Section 2.1), the two-point Hellinger--CVaR lower bound (`lem:two-point-hellinger-cvar`) and its
balanced-pair specialization (`cor:balanced-two-point-hellinger`, Section 3 and Appendix A), and
the dominance of Bayesian CVaR over Bayesian expected loss (`prop:cvar-dominates-bayes-risk`).

## Main definitions and results

* `Papers.arxiv_2604_12519.bayesRisk`, `Papers.arxiv_2604_12519.bayesianCVaR`: Bayesian
  expected loss and Bayesian Conditional Value-at-Risk under the prior-predictive law `μ ⊗ₘ P`.
* `Papers.arxiv_2604_12519.hingeTransform`, `Papers.arxiv_2604_12519.hingeBenchmark`:
  bounded hinge transform `φ_t(ℓ) = (ℓ - t)_+ / L_max` and independent-reference benchmark `b_t`.
* `Papers.arxiv_2604_12519.bernoulliFDivLower`, `Papers.arxiv_2604_12519.bernoulliHellingerInv`:
  Bernoulli `f`-divergence and squared-Hellinger lower-inversion functionals `a_f^-(B; b)` and
  `a_{H^2}^-(B; b)`.
* `Papers.arxiv_2604_12519.bounded_hinge_fDiv_lower_bound`,
  `Papers.arxiv_2604_12519.bounded_hinge_hellinger_lower_bound`: Corollary 1 (`cor:hinge-lower`).
* `Papers.arxiv_2604_12519.bayesianCVaR_fDiv_lower_bound`,
  `Papers.arxiv_2604_12519.bayesianCVaR_hellinger_lower_bound`: Corollary 2 (`cor:cvar-lower-bt`).
* `Papers.arxiv_2604_12519.two_point_hellinger_cvar_lower_bound`: Lemma 1
  (`lem:two-point-hellinger-cvar`).
* `Papers.arxiv_2604_12519.balanced_two_point_hellinger_cvar_lower_bound`,
  `Papers.arxiv_2604_12519.balanced_two_point_hellinger_cvar_psiAlpha`: Corollary 3
  (`cor:balanced-two-point-hellinger`) and its `Psi_alpha` closed form.
* `Papers.arxiv_2604_12519.expected_le_rvExpectedShortfall`,
  `Papers.arxiv_2604_12519.bayesRisk_le_bayesianCVaR`,
  `Papers.arxiv_2604_12519.bayesianCVaR_ge_of_bayesRisk_ge`,
  `Papers.arxiv_2604_12519.sSup_bayesRisk_le_sSup_bayesianCVaR`,
  `Papers.arxiv_2604_12519.iSup_ereal_bayesRisk_le_bayesianCVaR`: Proposition 1
  (`prop:cvar-dominates-bayes-risk`).

## Source correspondence

* Section 2 (`bare_jrnl.tex:619-663`): `bayesRisk`, `bayesianCVaR`,
  `isLeast_bayesianCVaR_Icc`.
* `\label{cor:hinge-lower}` (`bare_jrnl.tex:1019-1050`): `hingeTransform`, `hingeBenchmark`,
  `bernoulliFDivLower`, `bernoulliHellingerInv`, `bounded_hinge_fDiv_lower_bound`,
  `bounded_hinge_hellinger_lower_bound`.
* `\label{cor:cvar-lower-bt}` (`bare_jrnl.tex:1052-1063`): `bayesianCVaR_fDiv_lower_bound`,
  `bayesianCVaR_hellinger_lower_bound`.
* `\label{lem:two-point-hellinger-cvar}` (`bare_jrnl.tex:1073-1109, 1586-1686`):
  `twoPointPrior`, `twoPointHellingerObj`, `two_point_hellinger_cvar_lower_bound`.
* `\label{cor:balanced-two-point-hellinger}` (`bare_jrnl.tex:1120-1144, 1688-1704`):
  `balancedHellingerObj`, `isLeast_balancedHellingerObj`, `sInf_balancedHellingerObj`,
  `balanced_two_point_hellinger_cvar_lower_bound`,
  `balanced_two_point_hellinger_cvar_psiAlpha`.
* `\label{prop:cvar-dominates-bayes-risk}` (`bare_jrnl.tex:1151-1177, 1706-1727`):
  `expected_le_rvExpectedShortfall`, `bayesRisk_le_bayesianCVaR`,
  `bayesianCVaR_ge_of_bayesRisk_ge`, `sSup_bayesRisk_le_sSup_bayesianCVaR`,
  `iSup_ereal_bayesRisk_le_bayesianCVaR`.

## Source notes

* The threshold parameter `t` is restricted to `0 ≤ t` in `cor:hinge-lower` and to `[0, L_max]`
  in `cor:cvar-lower-bt`, `lem:two-point-hellinger-cvar`, and `cor:balanced-two-point-hellinger`
  (with `L_max > 0`): for `t < 0`, `φ_t(L_max) = (L_max - t) / L_max > 1` leaves `[0, 1]`, and the
  unconstrained `min_{t in ℝ}` diverges to `-∞` at `α = 0` (`Γ_H > 0`) and strictly undercuts
  `L_max * Psi_alpha(sqrt(2 * Γ_H))` when `sqrt(2 * Γ_H) > α > 0`. Counterexamples are formalized
  in `Papers/arxiv_2604_12519/Errata.lean` and documented in `Papers/arxiv_2604_12519/README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2604_12519

/-! ### 1. ISDM Prior-Predictive Law, Bayes Risk, and Bayesian CVaR -/

section ISDMSetup

variable {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]

/-- Bayesian expected loss `E_{μ, P}[L(M, X)] = ∫ p, L p ∂(μ ⊗ₘ P)` under the prior-predictive
joint law `μ ⊗ₘ P`. -/
noncomputable def bayesRisk (μ : Measure M) (P : Kernel M X) (L : M × X → ℝ) : ℝ :=
  ∫ p, L p ∂(μ ⊗ₘ P)

/-- Definitional unfolding of `bayesRisk`. -/
lemma bayesRisk_def (μ : Measure M) (P : Kernel M X) (L : M × X → ℝ) :
    bayesRisk μ P L = ∫ p, L p ∂(μ ⊗ₘ P) := by rfl

/-- Pointwise evaluation of `bayesRisk`. -/
@[simp, grind =]
lemma bayesRisk_apply (μ : Measure M) (P : Kernel M X) (L : M × X → ℝ) :
    bayesRisk μ P L = ∫ p, L p ∂(μ ⊗ₘ P) := by rfl

/-- Bayesian Conditional Value-at-Risk `CVaR_α^{μ ⊗ P}(L)` under the prior-predictive mixture law
`μ ⊗ₘ P` at risk level `α ∈ [0, 1)`. -/
noncomputable def bayesianCVaR (μ : Measure M) (P : Kernel M X) (α : ℝ) (L : M × X → ℝ) : ℝ :=
  rvExpectedShortfall (μ ⊗ₘ P) α L

/-- Definitional unfolding of `bayesianCVaR`. -/
lemma bayesianCVaR_def (μ : Measure M) (P : Kernel M X) (α : ℝ) (L : M × X → ℝ) :
    bayesianCVaR μ P α L = rvExpectedShortfall (μ ⊗ₘ P) α L := by rfl

/-- Pointwise evaluation of `bayesianCVaR`. -/
@[simp, grind =]
lemma bayesianCVaR_apply (μ : Measure M) (P : Kernel M X) (α : ℝ) (L : M × X → ℝ) :
    bayesianCVaR μ P α L = rvExpectedShortfall (μ ⊗ₘ P) α L := by rfl

/-- At risk level `α = 0`, Bayesian CVaR coincides with Bayes expected risk. -/
theorem bayesianCVaR_zero_eq_bayesRisk {μ : Measure M} [IsProbabilityMeasure μ]
    {P : Kernel M X} [IsMarkovKernel P] {L : M × X → ℝ} (hL : Measurable L) :
    bayesianCVaR μ P 0 L = bayesRisk μ P L := by
  rw [bayesianCVaR_apply, bayesRisk_apply]
  exact rvExpectedShortfall_zero_eq_integral hL.aestronglyMeasurable

/-- For a bounded measurable loss `0 ≤ L(m, x) ≤ L_max` (`0 ≤ L_max`) and `α ∈ [0, 1)`,
`bayesianCVaR μ P α L` is the attained minimum of the Rockafellar–Uryasev excess-loss objective
over `t ∈ [0, L_max]`. -/
theorem isLeast_bayesianCVaR_Icc {μ : Measure M} [IsProbabilityMeasure μ]
    {P : Kernel M X} [IsMarkovKernel P] {α Lmax : ℝ} (hα : α ∈ Set.Ico 0 1) (hLmax : 0 ≤ Lmax)
    {L : M × X → ℝ} (hL_meas : Measurable L) (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    IsLeast ((fun t ↦ t + (1 - α)⁻¹ * ∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P)) '' Set.Icc 0 Lmax)
      (bayesianCVaR μ P α L) := by
  rw [bayesianCVaR_apply]
  exact isLeast_rockafellarUryasev_Icc_of_bounded hα hLmax hL_meas.aemeasurable
    (Filter.Eventually.of_forall hL_bdd)

end ISDMSetup

/-! ### 2. Bounded-Hinge and Bayesian CVaR Lower Bounds (`cor:hinge-lower`, `cor:cvar-lower-bt`) -/

section HingeAndCVaRLower

/-- Normalized bounded-hinge transform `φ_t(ℓ) := max (ℓ - t) 0 / L_max` (`cor:hinge-lower`). -/
noncomputable def hingeTransform (Lmax t ℓ : ℝ) : ℝ :=
  max (ℓ - t) 0 / Lmax

/-- Definitional unfolding of `hingeTransform`. -/
lemma hingeTransform_def (Lmax t ℓ : ℝ) :
    hingeTransform Lmax t ℓ = max (ℓ - t) 0 / Lmax := by rfl

/-- When `0 < L_max`, `0 ≤ ℓ ≤ L_max`, and `0 ≤ t`, the hinge transform `φ_t(ℓ)` lies in `[0, 1]`.
(`t ∈ [0, L_max]` repairs the `t ∈ ℝ` range claim of `cor:hinge-lower`.) -/
lemma hingeTransform_mem_unitInterval {Lmax t ℓ : ℝ} (hLmax : 0 < Lmax)
    (ht0 : 0 ≤ t) (hℓ : ℓ ∈ Set.Icc 0 Lmax) :
    hingeTransform Lmax t ℓ ∈ unitInterval := by
  rw [hingeTransform_def]
  refine ⟨div_nonneg (le_max_right _ _) hLmax.le, (div_le_one hLmax).mpr ?_⟩
  exact max_le (by linarith [hℓ.2]) hLmax.le

/-- Bundled `[0, 1]`-valued bounded-hinge transform for `t ≥ 0` and `[0, L_max]`-valued loss. -/
noncomputable def hingeUnitTransform {Ω : Type*} (L : Ω → ℝ) {Lmax t : ℝ}
    (hLmax : 0 < Lmax) (ht0 : 0 ≤ t) (hL_bdd : ∀ ω, L ω ∈ Set.Icc 0 Lmax) (ω : Ω) :
    unitInterval :=
  ⟨hingeTransform Lmax t (L ω), hingeTransform_mem_unitInterval hLmax ht0 (hL_bdd ω)⟩

private lemma measurable_hingeUnitTransform {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℝ} (hL : Measurable L) {Lmax t : ℝ} (hLmax : 0 < Lmax) (ht0 : 0 ≤ t)
    (hL_bdd : ∀ ω, L ω ∈ Set.Icc 0 Lmax) :
    Measurable (hingeUnitTransform L hLmax ht0 hL_bdd) :=
  Measurable.subtype_mk (((hL.sub_const t).max measurable_const).div_const Lmax)

/-- Independent-reference hinge benchmark `b_t := E_{μ ⊗ Q}[(L - t)_+] / L_max`
(`cor:hinge-lower`). -/
noncomputable def hingeBenchmark {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) (Q : Measure X) (Lmax : ℝ) (L : M × X → ℝ) (t : ℝ) : ℝ :=
  (∫ p, max (L p - t) 0 ∂(μ.prod Q)) / Lmax

/-- Definitional unfolding of `hingeBenchmark`. -/
lemma hingeBenchmark_def {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) (Q : Measure X) (Lmax : ℝ) (L : M × X → ℝ) (t : ℝ) :
    hingeBenchmark μ Q Lmax L t = (∫ p, max (L p - t) 0 ∂(μ.prod Q)) / Lmax := by rfl

/-- Bernoulli `f`-divergence lower-inversion functional
`a_f^-(B; b) := inf {a ∈ [0, 1] | D_f(Bern(a) || Bern(b)) ≤ B}` (`cor:hinge-lower`),
where `B : ℝ≥0∞` and `b : unitInterval`. -/
noncomputable def bernoulliFDivLower (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) : ℝ :=
  sInf {(a : ℝ) | (a : unitInterval) (_ : fDiv f (bernoulliMeasure true false a)
    (bernoulliMeasure true false b) ≤ B)}

/-- Definitional unfolding of `bernoulliFDivLower`. -/
lemma bernoulliFDivLower_def (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliFDivLower f B b =
      sInf {(a : ℝ) | (a : unitInterval) (_ : fDiv f (bernoulliMeasure true false a)
        (bernoulliMeasure true false b) ≤ B)} := by rfl

/-- Bernoulli squared-Hellinger lower-inversion functional
`a_{H^2}^-(B; b) := inf {a ∈ [0, 1] | D_{H^2}(Bern(a) || Bern(b)) ≤ B}`
(`lem:two-point-hellinger-cvar`). -/
noncomputable def bernoulliHellingerInv (B : ℝ) (b : unitInterval) : ℝ :=
  sInf {(a : ℝ) | (a : unitInterval) (_ : (ehellingerSq (bernoulliMeasure true false a)
    (bernoulliMeasure true false b)).toReal ≤ B)}

/-- Definitional unfolding of `bernoulliHellingerInv`. -/
lemma bernoulliHellingerInv_def (B : ℝ) (b : unitInterval) :
    bernoulliHellingerInv B b =
      sInf {(a : ℝ) | (a : unitInterval) (_ : (ehellingerSq (bernoulliMeasure true false a)
        (bernoulliMeasure true false b)).toReal ≤ B)} := by rfl

/-- If `D_f(Bern(a) || Bern(b)) ≤ B`, then `bernoulliFDivLower f B b ≤ a`. -/
lemma bernoulliFDivLower_le {f : ℝ → ℝ} {B : ℝ≥0∞} {a b : unitInterval}
    (hle : fDiv f (bernoulliMeasure true false a) (bernoulliMeasure true false b) ≤ B) :
    bernoulliFDivLower f B b ≤ (a : ℝ) := by
  rw [bernoulliFDivLower_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, hle, rfl⟩
  rintro _ ⟨c, _, rfl⟩; exact c.2.1

/-- If `D_{H^2}(Bern(a) || Bern(b)) ≤ B`, then `bernoulliHellingerInv B b ≤ a`. -/
lemma bernoulliHellingerInv_le {B : ℝ} {a b : unitInterval}
    (hle : (ehellingerSq (bernoulliMeasure true false a)
      (bernoulliMeasure true false b)).toReal ≤ B) :
    bernoulliHellingerInv B b ≤ (a : ℝ) := by
  rw [bernoulliHellingerInv_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, hle, rfl⟩
  rintro _ ⟨c, _, rfl⟩; exact c.2.1

/-- Explicit quadratic lower bound `(sqrt b - sqrt (2 * B))_+^2 ≤ a_{H^2}^-(B; b)`
(`bare_jrnl.tex:1672`, Eq. A.10). -/
theorem bernoulliHellingerLower_le_bernoulliHellingerInv {B : ℝ} (hB : 0 ≤ B) (b : unitInterval) :
    bernoulliHellingerLower B (b : ℝ) ≤ bernoulliHellingerInv B b := by
  rw [bernoulliHellingerInv_def]
  refine le_csInf ⟨(b : ℝ), b, ?_, rfl⟩ ?_
  · simp [hB]
  · rintro _ ⟨a, ha, rfl⟩
    exact bernoulliHellingerLower_le hB ha

/-- Membership of `hingeBenchmark μ Q Lmax L t` in `[0, 1]` when `L ∈ [0, L_max]` and `t ≥ 0`. -/
lemma hingeBenchmark_mem_unitInterval {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (Q : Measure X) [IsProbabilityMeasure Q]
    {Lmax t : ℝ} (hLmax : 0 < Lmax) (ht0 : 0 ≤ t) {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    hingeBenchmark μ Q Lmax L t ∈ unitInterval := by
  have hmem := integral_coe_unitInterval_mem
    (hingeUnitTransform L hLmax ht0 hL_bdd)
    (measurable_hingeUnitTransform hL_meas hLmax ht0 hL_bdd) (μ.prod Q)
  have heq : (∫ p, (hingeUnitTransform L hLmax ht0 hL_bdd p : ℝ) ∂(μ.prod Q)) =
      hingeBenchmark μ Q Lmax L t := by
    simp only [hingeUnitTransform, hingeTransform_def, hingeBenchmark_def, div_eq_mul_inv,
      integral_mul_const]
  rwa [heq] at hmem

/-- **Bounded-hinge `f`-divergence lower bound (`cor:hinge-lower`)**:
for any convex generator `f` with `f(1) = 0`, bounded measurable loss `0 ≤ L ≤ L_max`
(`L_max > 0`), reference law `Q`, and threshold `t ≥ 0` (restricting `t ∈ ℝ` to `t ≥ 0` so
`φ_t(ℓ) ∈ [0, 1]`), `E_{μ ⊗ P}[(L - t)_+] ≥ L_max * a_f^-(E_{M ~ μ}[D_f(P^M || Q)]; b_t)`. -/
theorem bounded_hinge_fDiv_lower_bound {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated M X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    (Q : Measure X) [IsProbabilityMeasure Q] {Lmax t : ℝ} (hLmax : 0 < Lmax)
    (ht0 : 0 ≤ t) {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    Lmax * bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t,
          hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ ≤
      ∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P) := by
  let φ := hingeUnitTransform L hLmax ht0 hL_bdd
  have hφ : Measurable φ := measurable_hingeUnitTransform hL_meas hLmax ht0 hL_bdd
  have hcontr := fDiv_bernoulli_integral_le hf hf1 φ hφ (μ ⊗ₘ P) (μ.prod Q)
  rw [fDiv_compProd_prod hf μ P Q] at hcontr
  have ha_eq : (∫ p, (φ p : ℝ) ∂(μ ⊗ₘ P)) = (∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P)) / Lmax := by
    simp only [φ, hingeUnitTransform, hingeTransform_def, div_eq_mul_inv, integral_mul_const]
  have hb_eq : (⟨∫ p, (φ p : ℝ) ∂(μ.prod Q), integral_coe_unitInterval_mem φ hφ (μ.prod Q)⟩ :
      unitInterval) =
      ⟨hingeBenchmark μ Q Lmax L t,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ := by
    ext; simp only [φ, hingeUnitTransform, hingeTransform_def, hingeBenchmark_def,
      div_eq_mul_inv, integral_mul_const]
  rw [hb_eq] at hcontr
  have hle : bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
      ⟨hingeBenchmark μ Q Lmax L t,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ ≤
      (∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P)) / Lmax := by
    simpa only [ha_eq] using bernoulliFDivLower_le hcontr
  exact (le_div_iff₀' hLmax).mp hle

/-- **Bounded-hinge squared-Hellinger lower bound (`cor:hinge-lower`, `f = H^2`)**:
holds unconditionally without any absolute-continuity assumption `P^M ≪ Q`. -/
theorem bounded_hinge_hellinger_lower_bound {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated M X]
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    (Q : Measure X) [IsProbabilityMeasure Q] {Lmax t : ℝ} (hLmax : 0 < Lmax)
    (ht0 : 0 ≤ t) {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    Lmax * bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t,
          hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ ≤
      ∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P) := by
  let φ := hingeUnitTransform L hLmax ht0 hL_bdd
  have hφ : Measurable φ := measurable_hingeUnitTransform hL_meas hLmax ht0 hL_bdd
  have hcontr := toReal_ehellingerSq_bernoulli_integral_le φ hφ (μ ⊗ₘ P) (μ.prod Q)
  rw [toReal_ehellingerSq_compProd_prod μ P Q] at hcontr
  have ha_eq : (∫ p, (φ p : ℝ) ∂(μ ⊗ₘ P)) = (∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P)) / Lmax := by
    simp only [φ, hingeUnitTransform, hingeTransform_def, div_eq_mul_inv, integral_mul_const]
  have hb_eq : (⟨∫ p, (φ p : ℝ) ∂(μ.prod Q), integral_coe_unitInterval_mem φ hφ (μ.prod Q)⟩ :
      unitInterval) =
      ⟨hingeBenchmark μ Q Lmax L t,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ := by
    ext; simp only [φ, hingeUnitTransform, hingeTransform_def, hingeBenchmark_def,
      div_eq_mul_inv, integral_mul_const]
  rw [hb_eq] at hcontr
  have hle : bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
      ⟨hingeBenchmark μ Q Lmax L t,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht0 hL_meas hL_bdd⟩ ≤
      (∫ p, max (L p - t) 0 ∂(μ ⊗ₘ P)) / Lmax := by
    simpa only [ha_eq] using bernoulliHellingerInv_le hcontr
  exact (le_div_iff₀' hLmax).mp hle

/-- **Bayesian CVaR `f`-divergence lower bound (`cor:cvar-lower-bt`)**:
for any convex generator `f` with `f(1) = 0`, bounded measurable loss `0 ≤ L ≤ L_max`
(`L_max > 0`), reference law `Q`, and risk level `α ∈ [0, 1)`, `bayesianCVaR μ P α L` is bounded
below by the infimum over `t ∈ [0, L_max]` of `t + (L_max / (1 - α)) * a_f^-(B; b_t)`. -/
theorem bayesianCVaR_fDiv_lower_bound {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated M X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    (Q : Measure X) [IsProbabilityMeasure Q] {α Lmax : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hLmax : 0 < Lmax) {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    sInf ((fun t : Set.Icc (0 : ℝ) Lmax ↦
        (t : ℝ) + Lmax / (1 - α) * bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
          ⟨hingeBenchmark μ Q Lmax L t,
            hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩) '' Set.univ) ≤
      bayesianCVaR μ P α L := by
  obtain ⟨⟨t₀, ht₀, ht₀_eq⟩, _⟩ := isLeast_bayesianCVaR_Icc (μ := μ) (P := P) hα hLmax.le
    hL_meas hL_bdd
  rw [← ht₀_eq]
  have hbdd_below : BddBelow ((fun t : Set.Icc (0 : ℝ) Lmax ↦
      (t : ℝ) + Lmax / (1 - α) * bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t,
          hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩) '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hb_nn : 0 ≤ bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t,
          hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩ := by
      rw [bernoulliFDivLower_def]
      set b : unitInterval := ⟨hingeBenchmark μ Q Lmax L t,
        hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩
      refine le_csInf ⟨(b : ℝ), b, ?_, rfl⟩ ?_
      · rw [fDiv_self hf1]; exact bot_le
      · rintro _ ⟨a, _, rfl⟩; exact a.2.1
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    exact add_nonneg t.2.1 (mul_nonneg (div_nonneg hLmax.le h1α.le) hb_nn)
  refine (csInf_le hbdd_below ⟨⟨t₀, ht₀⟩, trivial, rfl⟩).trans ?_
  have hhinge := bounded_hinge_fDiv_lower_bound hf hf1 μ P Q hLmax ht₀.1 hL_meas hL_bdd
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmul := mul_le_mul_of_nonneg_left hhinge (inv_nonneg.mpr h1α.le)
  linarith [show (1 - α)⁻¹ * (Lmax * bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
      ⟨hingeBenchmark μ Q Lmax L t₀,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht₀.1 hL_meas hL_bdd⟩) =
      Lmax / (1 - α) * bernoulliFDivLower f (∫⁻ m, fDiv f (P m) Q ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t₀,
          hingeBenchmark_mem_unitInterval μ Q hLmax ht₀.1 hL_meas hL_bdd⟩ by ring]

/-- **Bayesian CVaR squared-Hellinger lower bound (`cor:cvar-lower-bt`, `f = H^2`)**:
holds unconditionally without any absolute-continuity assumption `P^M ≪ Q`. -/
theorem bayesianCVaR_hellinger_lower_bound {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated M X]
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    (Q : Measure X) [IsProbabilityMeasure Q] {α Lmax : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hLmax : 0 < Lmax) {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∀ p, L p ∈ Set.Icc 0 Lmax) :
    sInf ((fun t : Set.Icc (0 : ℝ) Lmax ↦
        (t : ℝ) + Lmax / (1 - α) *
          bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
            ⟨hingeBenchmark μ Q Lmax L t,
              hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩) '' Set.univ) ≤
      bayesianCVaR μ P α L := by
  obtain ⟨⟨t₀, ht₀, ht₀_eq⟩, _⟩ := isLeast_bayesianCVaR_Icc (μ := μ) (P := P) hα hLmax.le
    hL_meas hL_bdd
  rw [← ht₀_eq]
  have hB_nn : 0 ≤ ∫ m, (ehellingerSq (P m) Q).toReal ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hbdd_below : BddBelow ((fun t : Set.Icc (0 : ℝ) Lmax ↦
      (t : ℝ) + Lmax / (1 - α) *
        bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
          ⟨hingeBenchmark μ Q Lmax L t,
            hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩) '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hb_nn : 0 ≤ bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t,
          hingeBenchmark_mem_unitInterval μ Q hLmax t.2.1 hL_meas hL_bdd⟩ :=
      (bernoulliHellingerLower_nonneg _ _).trans
        (bernoulliHellingerLower_le_bernoulliHellingerInv hB_nn _)
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    exact add_nonneg t.2.1 (mul_nonneg (div_nonneg hLmax.le h1α.le) hb_nn)
  refine (csInf_le hbdd_below ⟨⟨t₀, ht₀⟩, trivial, rfl⟩).trans ?_
  have hhinge := bounded_hinge_hellinger_lower_bound μ P Q hLmax ht₀.1 hL_meas hL_bdd
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmul := mul_le_mul_of_nonneg_left hhinge (inv_nonneg.mpr h1α.le)
  linarith [show (1 - α)⁻¹ * (Lmax * bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
      ⟨hingeBenchmark μ Q Lmax L t₀,
        hingeBenchmark_mem_unitInterval μ Q hLmax ht₀.1 hL_meas hL_bdd⟩) =
      Lmax / (1 - α) * bernoulliHellingerInv (∫ m, (ehellingerSq (P m) Q).toReal ∂μ)
        ⟨hingeBenchmark μ Q Lmax L t₀,
          hingeBenchmark_mem_unitInterval μ Q hLmax ht₀.1 hL_meas hL_bdd⟩ by ring]

end HingeAndCVaRLower

/-! ### 3. Two-Point Hellinger--CVaR Template (`lem:two-point-hellinger-cvar`,
`cor:balanced-two-point-hellinger`) -/

section TwoPointHellinger

/-- Symmetric two-point prior `μ = (1 / 2) δ_{M₁} + (1 / 2) δ_{M₂}`
(`bernoulliMeasure M₁ M₂ (1 / 2)`). -/
noncomputable def twoPointPrior {M : Type*} [MeasurableSpace M] (M₁ M₂ : M) : Measure M :=
  bernoulliMeasure M₁ M₂ ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `twoPointPrior`. -/
lemma twoPointPrior_def {M : Type*} [MeasurableSpace M] (M₁ M₂ : M) :
    twoPointPrior M₁ M₂ = bernoulliMeasure M₁ M₂ ⟨1 / 2, by constructor <;> norm_num⟩ := by rfl

/-- `twoPointPrior M₁ M₂` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointPrior {M : Type*} [MeasurableSpace M] (M₁ M₂ : M) :
    IsProbabilityMeasure (twoPointPrior M₁ M₂) := by
  rw [twoPointPrior_def]; infer_instance

/-- Explicit decomposition `twoPointPrior M₁ M₂ = (1/2) • δ_{M₁} + (1/2) • δ_{M₂}` in `ℝ≥0∞`. -/
lemma twoPointPrior_eq_add_dirac {M : Type*} [MeasurableSpace M] (M₁ M₂ : M) :
    twoPointPrior M₁ M₂ =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac M₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac M₂ := by
  rw [twoPointPrior_def, bernoulliMeasure_def]
  have h1 : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = 2⁻¹ := by
    ext; norm_num
  have h2 : unitInterval.toNNReal (unitInterval.symm
      ⟨1 / 2, by constructor <;> norm_num⟩) = 2⁻¹ := by
    ext; norm_num
  change ((unitInterval.toNNReal ⟨1 / 2, _⟩ : ℝ≥0) • Measure.dirac M₁ +
      (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, _⟩) : ℝ≥0) • Measure.dirac M₂) =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac M₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac M₂
  simp only [ENNReal.smul_def, h1, h2, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat]

/-- Variational objective of `lem:two-point-hellinger-cvar`:
`t + (L_max / (1 - α)) * (sqrt (max ((C / 2 - t) / L_max) 0) - sqrt Γ_H)_+^2`. -/
noncomputable def twoPointHellingerObj (Lmax C ΓH α t : ℝ) : ℝ :=
  t + Lmax / (1 - α) * (max (Real.sqrt (max ((C / 2 - t) / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2

/-- Definitional unfolding of `twoPointHellingerObj`. -/
lemma twoPointHellingerObj_def (Lmax C ΓH α t : ℝ) :
    twoPointHellingerObj Lmax C ΓH α t =
      t + Lmax / (1 - α) *
        (max (Real.sqrt (max ((C / 2 - t) / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2 := by rfl

/-- Balanced-pair variational objective of `cor:balanced-two-point-hellinger` (`C = L_max`):
`t + (L_max / (1 - α)) * (sqrt (max (1 / 2 - t / L_max) 0) - sqrt Γ_H)_+^2`. -/
noncomputable def balancedHellingerObj (Lmax ΓH α t : ℝ) : ℝ :=
  t + Lmax / (1 - α) * (max (Real.sqrt (max (1 / 2 - t / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2

/-- Definitional unfolding of `balancedHellingerObj`. -/
lemma balancedHellingerObj_def (Lmax ΓH α t : ℝ) :
    balancedHellingerObj Lmax ΓH α t =
      t + Lmax / (1 - α) *
        (max (Real.sqrt (max (1 / 2 - t / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2 := by rfl

private lemma balancedHellingerObj_eq_twoPoint {Lmax : ℝ} (hLmax : Lmax ≠ 0) (ΓH α t : ℝ) :
    balancedHellingerObj Lmax ΓH α t = twoPointHellingerObj Lmax Lmax ΓH α t := by
  rw [balancedHellingerObj_def, twoPointHellingerObj_def]
  congr 5
  field_simp [hLmax]

private noncomputable def twoPointKernelBool {X : Type*} [MeasurableSpace X]
    (P₁ P₂ : Measure X) : Kernel Bool X :=
  Kernel.ofFunOfCountable fun b ↦ if b then P₁ else P₂

private lemma twoPointKernelBool_apply {X : Type*} [MeasurableSpace X]
    (P₁ P₂ : Measure X) (b : Bool) :
    twoPointKernelBool P₁ P₂ b = if b then P₁ else P₂ := rfl

private instance instIsMarkovKernelTwoPointKernelBool {X : Type*} [MeasurableSpace X]
    (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IsMarkovKernel (twoPointKernelBool P₁ P₂) := by
  refine ⟨fun b ↦ ?_⟩
  rw [twoPointKernelBool_apply]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; infer_instance
  · simp only [↓reduceIte]; infer_instance

private lemma dirac_compProd_eq_map {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (m : M) (P : Kernel M X) [IsMarkovKernel P] :
    Measure.dirac m ⊗ₘ P = (P m).map (Prod.mk m) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' m (Kernel.measurable_kernel_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]

private lemma map_twoPointBool_compProd {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (M₁ M₂ : M) (P : Kernel M X) [IsMarkovKernel P] :
    ((twoPointPrior true false) ⊗ₘ (twoPointKernelBool (P M₁) (P M₂))).map
        (fun p : Bool × X ↦ (if p.1 then M₁ else M₂, p.2)) =
      (twoPointPrior M₁ M₂) ⊗ₘ P := by
  have hmeas_embed : Measurable (fun p : Bool × X ↦ (if p.1 then M₁ else M₂, p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      measurable_const measurable_const
  ext s hs
  rw [Measure.map_apply hmeas_embed hs, twoPointPrior_eq_add_dirac true false,
    twoPointPrior_eq_add_dirac M₁ M₂, Measure.compProd_add_left, Measure.compProd_add_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left,
    dirac_compProd_eq_map true, dirac_compProd_eq_map false,
    dirac_compProd_eq_map M₁, dirac_compProd_eq_map M₂,
    twoPointKernelBool_apply, twoPointKernelBool_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ↓reduceIte, Bool.false_eq_true,
    Measure.map_apply measurable_prodMk_left (hmeas_embed hs),
    Measure.map_apply measurable_prodMk_left hs]
  rfl

private lemma bayesianCVaR_twoPoint_eq_bool {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (M₁ M₂ : M) (P : Kernel M X) [IsMarkovKernel P] (α : ℝ)
    {L : M × X → ℝ} (hL : Measurable L) :
    bayesianCVaR (twoPointPrior M₁ M₂) P α L =
      bayesianCVaR (twoPointPrior true false) (twoPointKernelBool (P M₁) (P M₂)) α
        (fun p : Bool × X ↦ L (if p.1 then M₁ else M₂, p.2)) := by
  have hmeas_embed : Measurable (fun p : Bool × X ↦ (if p.1 then M₁ else M₂, p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      measurable_const measurable_const
  rw [bayesianCVaR_apply, bayesianCVaR_apply, rvExpectedShortfall_apply, rvExpectedShortfall_apply,
    ← map_twoPointBool_compProd M₁ M₂ P, Measure.map_map hL hmeas_embed]
  rfl

/-- **Two-point Hellinger--CVaR lower bound (`lem:two-point-hellinger-cvar`)**:
for any model pair `M₁, M₂ : M`, symmetric prior `μ = (1/2) δ_{M₁} + (1/2) δ_{M₂}`, algorithm law
`P : Kernel M X`, measurable loss `L : M × X → ℝ` satisfying `0 ≤ L(M_i, x) ≤ L_max` (`L_max > 0`,
`i = 1, 2`), separation constant `C : ℝ` with `L(M₁, x) + L(M₂, x) ≥ C` for all `x`, and
Hellinger budget `D_{H^2}(P(M₁) || P(M₂)) ≤ Γ_H`, for every `α ∈ [0, 1)`,
`bayesianCVaR μ P α L ≥ inf_{t ∈ [0, L_max]} twoPointHellingerObj L_max C Γ_H α t`
(generalizing `C ∈ [0, 2 * L_max]` to arbitrary `C : ℝ` and requiring boundedness only on the
support `{M₁, M₂}`).

Note: by lifting the two-point mixture through `Bool`, this holds on **arbitrary** measurable
spaces `(M, X)` without requiring `MeasurableSingletonClass M` or countably generated `X`. -/
theorem two_point_hellinger_cvar_lower_bound {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (M₁ M₂ : M) (P : Kernel M X) [IsMarkovKernel P] {Lmax C ΓH α : ℝ}
    (hLmax : 0 < Lmax) (hα : α ∈ Set.Ico 0 1)
    {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd₁ : ∀ x : X, L (M₁, x) ∈ Set.Icc 0 Lmax)
    (hL_bdd₂ : ∀ x : X, L (M₂, x) ∈ Set.Icc 0 Lmax)
    (hH1 : ∀ x : X, C ≤ L (M₁, x) + L (M₂, x))
    (hH2 : (ehellingerSq (P M₁) (P M₂)).toReal ≤ ΓH) :
    sInf ((twoPointHellingerObj Lmax C ΓH α) '' Set.Icc 0 Lmax) ≤
      bayesianCVaR (twoPointPrior M₁ M₂) P α L := by
  let μB : Measure Bool := twoPointPrior true false
  let PB : Kernel Bool X := twoPointKernelBool (P M₁) (P M₂)
  let LB : Bool × X → ℝ := fun p ↦ L (if p.1 then M₁ else M₂, p.2)
  have hLB_meas : Measurable LB :=
    hL_meas.comp (Measurable.prodMk
      (Measurable.ite (measurable_fst (MeasurableSet.singleton true))
        measurable_const measurable_const) measurable_snd)
  have hLB_bdd : ∀ p, LB p ∈ Set.Icc 0 Lmax := fun ⟨b, x⟩ ↦ by
    cases b
    · exact hL_bdd₂ x
    · exact hL_bdd₁ x
  rw [bayesianCVaR_twoPoint_eq_bool M₁ M₂ P α hL_meas]
  refine le_trans ?_
    (bayesianCVaR_hellinger_lower_bound μB PB (P M₂) hα hLmax hLB_meas hLB_bdd)
  have hbdd_below : BddBelow ((twoPointHellingerObj Lmax C ΓH α) '' Set.Icc 0 Lmax) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [twoPointHellingerObj_def]
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    exact add_nonneg ht.1 (mul_nonneg (div_nonneg hLmax.le h1α.le) (sq_nonneg _))
  refine le_csInf ⟨_, ⟨(⟨0, ⟨le_rfl, hLmax.le⟩⟩ : Set.Icc (0 : ℝ) Lmax), trivial, rfl⟩⟩ ?_
  rintro _ ⟨⟨t, ht⟩, _, rfl⟩
  refine (csInf_le hbdd_below ⟨t, ht, rfl⟩).trans ?_
  -- Step A.7: lower bound `b_t ≥ max ((C / 2 - t) / L_max) 0`
  have hbt_ge : max ((C / 2 - t) / Lmax) 0 ≤ hingeBenchmark μB (P M₂) Lmax LB t := by
    rw [hingeBenchmark_def]
    have hf_meas : Measurable (fun p : Bool × X ↦ max (LB p - t) 0) :=
      (hLB_meas.sub_const t).max measurable_const
    have hf_int : Integrable (fun p : Bool × X ↦ max (LB p - t) 0) (μB.prod (P M₂)) := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable (Lmax + |t|)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hLB_bdd p).2, neg_abs_le t]) (by positivity)
    rw [integral_prod _ hf_int, show μB = bernoulliMeasure true false ⟨1 / 2, by
      constructor <;> norm_num⟩ from rfl, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12]
    have hint1 : Integrable (fun x : X ↦ max (L (M₁, x) - t) 0) (P M₂) := by
      have hm1 : Measurable (fun x : X ↦ max (L (M₁, x) - t) 0) :=
        ((hL_meas.comp measurable_prodMk_left).sub_const t).max measurable_const
      refine Integrable.of_bound hm1.aestronglyMeasurable
        (Lmax + |t|) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hL_bdd₁ x).2, neg_abs_le t]) (by positivity)
    have hint2 : Integrable (fun x : X ↦ max (L (M₂, x) - t) 0) (P M₂) := by
      have hm2 : Measurable (fun x : X ↦ max (L (M₂, x) - t) 0) :=
        ((hL_meas.comp measurable_prodMk_left).sub_const t).max measurable_const
      refine Integrable.of_bound hm2.aestronglyMeasurable
        (Lmax + |t|) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hL_bdd₂ x).2, neg_abs_le t]) (by positivity)
    have hsum_ge : max (C / 2 - t) 0 ≤
        1 / 2 * (∫ x, max (L (M₁, x) - t) 0 ∂(P M₂)) +
          1 / 2 * (∫ x, max (L (M₂, x) - t) 0 ∂(P M₂)) := by
      have hcomb : 1 / 2 * (∫ x, max (L (M₁, x) - t) 0 ∂(P M₂)) +
          1 / 2 * (∫ x, max (L (M₂, x) - t) 0 ∂(P M₂)) =
          ∫ x, (1 / 2 * max (L (M₁, x) - t) 0 + 1 / 2 * max (L (M₂, x) - t) 0) ∂(P M₂) := by
        rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hcomb]
      calc max (C / 2 - t) 0
          = ∫ _, max (C / 2 - t) 0 ∂(P M₂) := by simp
        _ ≤ ∫ x, (1 / 2 * max (L (M₁, x) - t) 0 + 1 / 2 * max (L (M₂, x) - t) 0) ∂(P M₂) := by
            refine integral_mono (integrable_const _)
              ((hint1.const_mul _).add (hint2.const_mul _)) fun x ↦ ?_
            have h1 := le_max_left (L (M₁, x) - t) 0
            have h2 := le_max_left (L (M₂, x) - t) 0
            have h3 := le_max_right (L (M₁, x) - t) 0
            have h4 := le_max_right (L (M₂, x) - t) 0
            exact max_le (by linarith [hH1 x]) (by linarith)
    have hdiv : max ((C / 2 - t) / Lmax) 0 = max (C / 2 - t) 0 / Lmax := by
      rcases le_total 0 (C / 2 - t) with h | h
      · rw [max_eq_left (div_nonneg h hLmax.le), max_eq_left h]
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hLmax.le), max_eq_right h, zero_div]
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by simpa [LB] using hsum_ge) hLmax.le
  -- Step A.8: upper bound Hellinger budget `B = (1/2) D_{H^2}(P₁ || P₂) ≤ Γ_H / 2`
  have hB_le : (∫ b, (ehellingerSq (PB b) (P M₂)).toReal ∂μB) ≤ ΓH / 2 := by
    rw [show μB = bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ from rfl,
      integral_bernoulliMeasure]
    simp only [PB, twoPointKernelBool_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
      ehellingerSq_self, ENNReal.toReal_zero, mul_zero, add_zero]
    linarith
  have hB_nn : 0 ≤ ∫ b, (ehellingerSq (PB b) (P M₂)).toReal ∂μB :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  -- Step A.10: combine `bernoulliHellingerLower` monotonicity and inversion
  have ha_ge : (max (Real.sqrt (max ((C / 2 - t) / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2 ≤
      bernoulliHellingerInv (∫ b, (ehellingerSq (PB b) (P M₂)).toReal ∂μB)
        ⟨hingeBenchmark μB (P M₂) Lmax LB t,
          hingeBenchmark_mem_unitInterval μB (P M₂) hLmax ht.1 hLB_meas hLB_bdd⟩ := by
    have h2 : 2 * (ΓH / 2) = ΓH := by ring
    calc (max (Real.sqrt (max ((C / 2 - t) / Lmax) 0) - Real.sqrt ΓH) 0) ^ 2
        = bernoulliHellingerLower (ΓH / 2) (max ((C / 2 - t) / Lmax) 0) := by
          rw [bernoulliHellingerLower_def, h2]
      _ ≤ bernoulliHellingerLower (ΓH / 2) (hingeBenchmark μB (P M₂) Lmax LB t) :=
          bernoulliHellingerLower_mono_right (ΓH / 2) hbt_ge
      _ ≤ bernoulliHellingerLower (∫ b, (ehellingerSq (PB b) (P M₂)).toReal ∂μB)
            (hingeBenchmark μB (P M₂) Lmax LB t) :=
          bernoulliHellingerLower_antitone_left _ hB_le
      _ ≤ bernoulliHellingerInv (∫ b, (ehellingerSq (PB b) (P M₂)).toReal ∂μB)
            ⟨hingeBenchmark μB (P M₂) Lmax LB t,
              hingeBenchmark_mem_unitInterval μB (P M₂) hLmax ht.1 hLB_meas hLB_bdd⟩ :=
          bernoulliHellingerLower_le_bernoulliHellingerInv hB_nn
            ⟨hingeBenchmark μB (P M₂) Lmax LB t,
              hingeBenchmark_mem_unitInterval μB (P M₂) hLmax ht.1 hLB_meas hLB_bdd⟩
  rw [twoPointHellingerObj_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha_ge (div_nonneg hLmax.le h1α.le)) t

/-- Attainment of the minimum of `balancedHellingerObj Lmax ΓH α` on `[0, Lmax]` with value
`Lmax * psiAlpha α (Real.sqrt (2 * ΓH))` (Step 4 reduction to `lem:scalar-min`). -/
theorem isLeast_balancedHellingerObj {Lmax : ℝ} (ΓH : ℝ) {α : ℝ} (hLmax : 0 < Lmax)
    (hα : α ∈ Set.Ico 0 1) :
    IsLeast ((balancedHellingerObj Lmax ΓH α) '' Set.Icc 0 Lmax)
      (Lmax * psiAlpha α (Real.sqrt (2 * ΓH))) := by
  set ρ := Real.sqrt (2 * ΓH)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_div : ρ / Real.sqrt 2 = Real.sqrt ΓH := by
    dsimp [ρ]
    rw [Real.sqrt_mul (by norm_num), mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, hx₀_min⟩ := isLeast_scalarMinObj hα.1 hα.2 hρ
  refine ⟨?_, ?_⟩
  · refine ⟨Lmax * (1 / 2 - x₀), ⟨by nlinarith [hx₀.2], by nlinarith [hx₀.1]⟩, ?_⟩
    rw [balancedHellingerObj_def]
    have hdiv : 1 / 2 - Lmax * (1 / 2 - x₀) / Lmax = x₀ := by
      field_simp [hLmax.ne']; ring
    rw [hdiv, max_eq_left hx₀.1, ← hρ_div]
    calc Lmax * (1 / 2 - x₀) +
          Lmax / (1 - α) * (max (Real.sqrt x₀ - ρ / Real.sqrt 2) 0) ^ 2
        = Lmax * scalarMinObj α ρ x₀ := by rw [scalarMinObj_def]; ring
      _ = Lmax * psiAlpha α ρ := by rw [hx₀_eq]
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hthalf : t ≤ Lmax / 2
    · set x := 1 / 2 - t / Lmax
      have hx : x ∈ Set.Icc 0 (1 / 2) := by
        refine ⟨?_, ?_⟩
        · have : t / Lmax ≤ 1 / 2 := by rw [div_le_div_iff₀ hLmax (by norm_num)]; linarith
          dsimp [x]; linarith
        · have : 0 ≤ t / Lmax := div_nonneg ht.1 hLmax.le
          dsimp [x]; linarith
      have ht_eq : t = Lmax * (1 / 2 - x) := by dsimp [x]; field_simp [hLmax.ne']; ring
      have hobj : balancedHellingerObj Lmax ΓH α t = Lmax * scalarMinObj α ρ x := by
        rw [balancedHellingerObj_def, show 1 / 2 - t / Lmax = x from rfl, max_eq_left hx.1,
          ← hρ_div, scalarMinObj_def]
        nth_rw 1 [ht_eq]; ring
      rw [hobj]
      exact mul_le_mul_of_nonneg_left (hx₀_min ⟨x, hx, rfl⟩) hLmax.le
    · have hnonpos : 1 / 2 - t / Lmax ≤ 0 := by
        have : 1 / 2 < t / Lmax := by rw [div_lt_div_iff₀ (by norm_num) hLmax]; linarith
        linarith
      rw [balancedHellingerObj_def, max_eq_right hnonpos, Real.sqrt_zero, zero_sub,
        max_eq_right (neg_nonpos.mpr (Real.sqrt_nonneg ΓH)), zero_pow (by norm_num),
        mul_zero, add_zero]
      calc Lmax * psiAlpha α ρ ≤ Lmax * (1 / 2) :=
            mul_le_mul_of_nonneg_left (psiAlpha_le_half hα.1 hα.2 hρ) hLmax.le
        _ = Lmax / 2 := by ring
        _ ≤ t := (not_le.mp hthalf).le

/-- Infimum form on `[0, Lmax]`:
`sInf (balancedHellingerObj Lmax ΓH α '' [0, Lmax]) = Lmax * psiAlpha α (sqrt (2 * ΓH))`. -/
theorem sInf_balancedHellingerObj {Lmax : ℝ} (ΓH : ℝ) {α : ℝ} (hLmax : 0 < Lmax)
    (hα : α ∈ Set.Ico 0 1) :
    sInf ((balancedHellingerObj Lmax ΓH α) '' Set.Icc 0 Lmax) =
      Lmax * psiAlpha α (Real.sqrt (2 * ΓH)) :=
  (isLeast_balancedHellingerObj ΓH hLmax hα).csInf_eq

/-- **Balanced-pair Hellinger simplification (`cor:balanced-two-point-hellinger`)**:
when `L(M₁, x) + L(M₂, x) ≥ L_max` for all `x` and `0 ≤ L(M_i, x) ≤ L_max` (`i = 1, 2`),
`bayesianCVaR (twoPointPrior M₁ M₂) P α L` is at least the minimum of
`balancedHellingerObj Lmax ΓH α` over `t ∈ [0, L_max]`. -/
theorem balanced_two_point_hellinger_cvar_lower_bound {M X : Type*}
    [MeasurableSpace M] [MeasurableSpace X] (M₁ M₂ : M) (P : Kernel M X) [IsMarkovKernel P]
    {Lmax ΓH α : ℝ} (hLmax : 0 < Lmax) (hα : α ∈ Set.Ico 0 1)
    {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd₁ : ∀ x : X, L (M₁, x) ∈ Set.Icc 0 Lmax)
    (hL_bdd₂ : ∀ x : X, L (M₂, x) ∈ Set.Icc 0 Lmax)
    (hH3 : ∀ x : X, Lmax ≤ L (M₁, x) + L (M₂, x))
    (hH2 : (ehellingerSq (P M₁) (P M₂)).toReal ≤ ΓH) :
    sInf ((balancedHellingerObj Lmax ΓH α) '' Set.Icc 0 Lmax) ≤
      bayesianCVaR (twoPointPrior M₁ M₂) P α L := by
  have heq : (balancedHellingerObj Lmax ΓH α) '' Set.Icc 0 Lmax =
      (twoPointHellingerObj Lmax Lmax ΓH α) '' Set.Icc 0 Lmax := by
    ext y; simp [balancedHellingerObj_eq_twoPoint hLmax.ne']
  rw [heq]
  exact two_point_hellinger_cvar_lower_bound M₁ M₂ P hLmax hα
    hL_meas hL_bdd₁ hL_bdd₂ hH3 hH2

/-- **Closed-form balanced-pair Hellinger--CVaR lower bound (`cor:balanced-two-point-hellinger` +
`lem:scalar-min`)**:
`L_max * Psi_alpha(sqrt(2 * Γ_H)) ≤ bayesianCVaR (twoPointPrior M₁ M₂) P α L`. -/
theorem balanced_two_point_hellinger_cvar_psiAlpha {M X : Type*}
    [MeasurableSpace M] [MeasurableSpace X] (M₁ M₂ : M) (P : Kernel M X) [IsMarkovKernel P]
    {Lmax ΓH α : ℝ} (hLmax : 0 < Lmax) (hα : α ∈ Set.Ico 0 1)
    {L : M × X → ℝ} (hL_meas : Measurable L)
    (hL_bdd₁ : ∀ x : X, L (M₁, x) ∈ Set.Icc 0 Lmax)
    (hL_bdd₂ : ∀ x : X, L (M₂, x) ∈ Set.Icc 0 Lmax)
    (hH3 : ∀ x : X, Lmax ≤ L (M₁, x) + L (M₂, x))
    (hH2 : (ehellingerSq (P M₁) (P M₂)).toReal ≤ ΓH) :
    Lmax * psiAlpha α (Real.sqrt (2 * ΓH)) ≤
      bayesianCVaR (twoPointPrior M₁ M₂) P α L := by
  rw [← sInf_balancedHellingerObj ΓH hLmax hα]
  exact balanced_two_point_hellinger_cvar_lower_bound M₁ M₂ P hLmax hα hL_meas hL_bdd₁ hL_bdd₂
    hH3 hH2

end TwoPointHellinger

/-! ### 4. Dominance of Bayesian CVaR over Bayes Risk (`prop:cvar-dominates-bayes-risk`) -/

section DominanceOverBayesRisk

/-- **Proposition 1, Part 1 (`prop:cvar-dominates-bayes-risk`, `bare_jrnl.tex:1151-1156`)**:
for any integrable random loss `L` on a probability space `(Ω, P)` and any `α ∈ [0, 1)`,
`E[L] ≤ CVaR_α(L)`, proved via the dual density representation of Expected Shortfall
(`bare_jrnl.tex:1706-1719`) by testing the feasible constant density `Z ≡ 1`. -/
theorem expected_le_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {L : Ω → ℝ} (hL : Integrable L P) :
    ∫ ω, L ω ∂P ≤ rvExpectedShortfall P α L := by
  have h1_le : (1 : ℝ) ≤ (1 - α)⁻¹ := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    rw [le_inv_comm₀ zero_lt_one h1α]; linarith [hα.1]
  have hdual := integral_mul_le_rvExpectedShortfall (P := P) hα hL
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℝ)) P)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ h1_le)
    (by simp)
  simpa only [mul_one] using hdual

/-- **Proposition 1, Part 2 (`prop:cvar-dominates-bayes-risk`, `bare_jrnl.tex:1157-1162`)**:
for any prior `μ`, Markov kernel `P`, `α ∈ [0, 1)`, and `μ ⊗ₘ P`-integrable loss `L`,
`bayesRisk μ P L ≤ bayesianCVaR μ P α L`. -/
theorem bayesRisk_le_bayesianCVaR {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) {L : M × X → ℝ} (hL : Integrable L (μ ⊗ₘ P)) :
    bayesRisk μ P L ≤ bayesianCVaR μ P α L := by
  rw [bayesRisk_apply, bayesianCVaR_apply]
  exact expected_le_rvExpectedShortfall hα hL

/-- **Proposition 1, Part 3 (`prop:cvar-dominates-bayes-risk`, `bare_jrnl.tex:1163-1170`)**:
if for some prior `μ`, constant `c > 0`, and quantity `ψ > 0` one has
`bayesRisk μ P L ≥ c * ψ`, then `bayesianCVaR μ P α L ≥ c * ψ` (and in particular is strictly
positive). -/
theorem bayesianCVaR_ge_of_bayesRisk_ge {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) [IsProbabilityMeasure μ] (P : Kernel M X) [IsMarkovKernel P]
    {α c ψ : ℝ} (hα : α ∈ Set.Ico 0 1) (hc : 0 < c) (hψ : 0 < ψ)
    {L : M × X → ℝ} (hL : Integrable L (μ ⊗ₘ P))
    (hge : c * ψ ≤ bayesRisk μ P L) :
    c * ψ ≤ bayesianCVaR μ P α L ∧ 0 < bayesianCVaR μ P α L := by
  have hle := hge.trans (bayesRisk_le_bayesianCVaR μ P hα hL)
  exact ⟨hle, (mul_pos hc hψ).trans_le hle⟩

/-- **Proposition 1, Part 4 (`prop:cvar-dominates-bayes-risk`, `bare_jrnl.tex:1171-1176`)**:
taking suprema in `EReal` over all probability priors `μ` on `M` (avoiding real `sSup` junk values
when unbounded above), `⨆ μ, bayesRisk μ P L ≤ ⨆ μ, bayesianCVaR μ P α L`. -/
theorem iSup_ereal_bayesRisk_le_bayesianCVaR {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (P : Kernel M X) [IsMarkovKernel P] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {L : M × X → ℝ} (hL : ∀ (μ : Measure M) [IsProbabilityMeasure μ], Integrable L (μ ⊗ₘ P)) :
    (⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ), (bayesRisk μ P L : EReal)) ≤
      ⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ), (bayesianCVaR μ P α L : EReal) := by
  refine iSup₂_mono fun μ hμ ↦ ?_
  exact EReal.coe_le_coe_iff.mpr (@bayesRisk_le_bayesianCVaR M X _ _ μ hμ P _ α hα L (@hL μ hμ))

/-- Real `sSup` version of Proposition 1, Part 4 over any nonempty family `S` of probability priors
when `{bayesianCVaR μ P α L | μ ∈ S}` is bounded above (for instance when `L` is bounded above). -/
theorem sSup_bayesRisk_le_sSup_bayesianCVaR {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (S : Set (Measure M)) (hS_ne : S.Nonempty) (hS_prob : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (P : Kernel M X) [IsMarkovKernel P] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {L : M × X → ℝ} (hL : ∀ μ ∈ S, Integrable L (μ ⊗ₘ P))
    (hbdd : BddAbove ((fun μ ↦ bayesianCVaR μ P α L) '' S)) :
    sSup ((fun μ ↦ bayesRisk μ P L) '' S) ≤
      sSup ((fun μ ↦ bayesianCVaR μ P α L) '' S) := by
  refine csSup_le (hS_ne.image _) ?_
  rintro _ ⟨μ, hμS, rfl⟩
  let _ : IsProbabilityMeasure μ := hS_prob μ hμS
  exact (bayesRisk_le_bayesianCVaR μ P hα (hL μ hμS)).trans
    (le_csSup hbdd ⟨μ, hμS, rfl⟩)

end DominanceOverBayesRisk

end Papers.arxiv_2604_12519
