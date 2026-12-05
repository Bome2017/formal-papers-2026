module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalVariance
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_04638.Defs

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropy Mirror Geometry, Dual Readout, Regression Target, and Gaussian Continuous Readout

Formalizes the background and algorithmic identities from Sections 3–4 and Appendix A of
Peng, Gordon, and Brantley (`arXiv:2610.04638v1`):

- Statewise negative entropy bounds and equivalence of its Bregman divergence with Kullback-Leibler
  divergence (`klDiv`), invariant under action-independent gradient offsets.
- Density-weighted average advantage score representation (Eq. (2)) and exact closed-form softmax
  maximizer of the regularized dual averaging update (Eqs. (1) and (3)), including supportwise
  uniqueness and general stabilizer schedules $\{\beta_t\}$.
- General probability-measure squared dual regression loss (Eq. (4)), Doob–Dynkin
  conditional-mean Bayes target `condMeanScore`, Pythagorean decomposition, $L^2$ Bayes
  optimality, and finite-buffer clipped dual regression bounds (Appendix A.4).
- Continuous-action quadratic dual score and exact diagonal Gaussian Boltzmann readout
  (Appendix A.2).

## Main declarations

- `Papers.«arxiv-2610.04638».negEntropy_eq_sum`,
  `Papers.«arxiv-2610.04638».neg_log_card_le_negEntropy`,
  `Papers.«arxiv-2610.04638».negEntropy_le_zero`,
  `Papers.«arxiv-2610.04638».negEntropy_sub_negEntropy_le`.
- `Papers.«arxiv-2610.04638».klDiv_toMeasure_eq_bregman`,
  `Papers.«arxiv-2610.04638».bregman_offset_invariant`.
- `Papers.«arxiv-2610.04638».avg_policyScoreInner_eq`,
  `Papers.«arxiv-2610.04638».expectation_sub_mul_negEntropy_le_softMax`,
  `Papers.«arxiv-2610.04638».softmaxPolicy_maximizes_rda`,
  `Papers.«arxiv-2610.04638».softmaxPolicy_eq_of_pos_of_maximizes_rda`,
  `Papers.«arxiv-2610.04638».softmaxPolicy_eq_of_maximizes_rda`,
  `Papers.«arxiv-2610.04638».avgAdvantageScore_softmaxPolicy_maximizes_schedule`,
  `Papers.«arxiv-2610.04638».avgAdvantageScore_softmaxPolicy_maximizes`.
- `Papers.«arxiv-2610.04638».dualRegressionLoss`,
  `Papers.«arxiv-2610.04638».condMeanScore`,
  `Papers.«arxiv-2610.04638».dualRegressionLoss_pythagorean`,
  `Papers.«arxiv-2610.04638».dualRegressionLoss_condMeanScore_le`,
  `Papers.«arxiv-2610.04638».dualRegressionLoss_eq_condMeanScore_iff`,
  `Papers.«arxiv-2610.04638».condMeanScore_eq_setIntegral_div`,
  `Papers.«arxiv-2610.04638».dualRegressionLoss_toMeasure_eq`,
  `Papers.«arxiv-2610.04638».condMeanScore_toMeasure_eq_sum_div`.
- `Papers.«arxiv-2610.04638».abs_clippedScore_sub_le`,
  `Papers.«arxiv-2610.04638».clippedScore_eq_self_of_abs_sub_le`,
  `Papers.«arxiv-2610.04638».dualRegressionLoss_toMeasure_le_two_mul_clippedDualLoss`.
- `Papers.«arxiv-2610.04638».quadDualScore`,
  `Papers.«arxiv-2610.04638».integral_exp_quadDualScore_div`,
  `Papers.«arxiv-2610.04638».boltzmann_quadDualScore_eq_prod_gaussianPDFReal`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Section 3 (Background): `negEntropy_eq_sum`, `klDiv_toMeasure_eq_bregman`,
  `bregman_offset_invariant`.
- Eqs. (1), (2), and (3) (Sections 3.2 and 4.1): `avg_policyScoreInner_eq`,
  `softmaxPolicy_maximizes_rda`, `softmaxPolicy_eq_of_pos_of_maximizes_rda`,
  `avgAdvantageScore_softmaxPolicy_maximizes_schedule`,
  `avgAdvantageScore_softmaxPolicy_maximizes`.
- Eq. (4) (Section 4.2): `dualRegressionLoss`, `condMeanScore`,
  `dualRegressionLoss_pythagorean`, `dualRegressionLoss_condMeanScore_le`,
  `dualRegressionLoss_eq_condMeanScore_iff`, `condMeanScore_eq_setIntegral_div`,
  `dualRegressionLoss_toMeasure_eq`, `condMeanScore_toMeasure_eq_sum_div`.
- Appendix A.4 (Optional clipped dual regression): `abs_clippedScore_sub_le`,
  `clippedScore_eq_self_of_abs_sub_le`,
  `dualRegressionLoss_toMeasure_le_two_mul_clippedDualLoss`.
- Appendix A.2 (Continuous-action Gaussian readout): `quadDualScore`,
  `integral_exp_quadDualScore_div`, `boltzmann_quadDualScore_eq_prod_gaussianPDFReal`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_04638

section EntropyAndBregman

variable {A : Type*} [Fintype A]

/-- Explicit sum representation $\varphi(p) = \sum_{a \in A} p(a)\,\log p(a)$ of `negEntropy`. -/
lemma negEntropy_eq_sum (p : PMF A) :
    negEntropy p = ∑ a : A, (p a).toReal * Real.log (p a).toReal := by
  rw [negEntropy_def, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

/-- Lower bound $-\ln |A| \le \varphi(p)$ for every action distribution `p : PMF A`. -/
lemma neg_log_card_le_negEntropy (p : PMF A) :
    -Real.log (Fintype.card A) ≤ negEntropy p := by
  rw [negEntropy_def]
  exact neg_le_neg (pmfShannonEntropyReal_le_log_card p)

/-- Upper bound $\varphi(p) \le 0$ for every action distribution `p : PMF A`. -/
lemma negEntropy_le_zero (p : PMF A) : negEntropy p ≤ 0 := by
  rw [negEntropy_def]
  exact neg_nonpos.mpr (pmfShannonEntropyReal_nonneg p)

/-- Difference bound $\varphi(p) - \varphi(q) \le \ln |A|$ for any two distributions
`p, q : PMF A`. -/
lemma negEntropy_sub_negEntropy_le (p q : PMF A) :
    negEntropy p - negEntropy q ≤ Real.log (Fintype.card A) := by
  linarith [negEntropy_le_zero p, neg_log_card_le_negEntropy q]

/-- Bregman divergence induced by `negEntropy` equals the discrete Kullback-Leibler divergence
`InformationTheory.klDiv p.toMeasure q.toMeasure` when `p.support ⊆ q.support`. -/
theorem klDiv_toMeasure_eq_bregman [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : PMF A} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      negEntropy p - negEntropy q -
        ∑ a : A, ((p a).toReal - (q a).toReal) * Real.log (q a).toReal := by
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q
  rw [pmfCrossEntropy_fintype hsub] at hce
  have hfin_sh : pmfShannonEntropy p ≠ ∞ := by
    rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  have hfin_sum : pmfShannonEntropy p + klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    rw [← hce]
    exact ENNReal.ofReal_ne_top
  have hfin_kl : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hfin_sum
    exact hfin_sum rfl
  have htoReal := congrArg ENNReal.toReal hce
  have hnn : 0 ≤ ∑ a : A, -(p a).toReal * Real.log (q a).toReal := by
    refine Finset.sum_nonneg fun a _ ↦ ?_
    by_cases hpa : p a = 0
    · simp [hpa]
    · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).mpr hpa)
      have hqpos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hqle1 : (q a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one a)
      nlinarith [ENNReal.toReal_nonneg (a := p a), Real.log_nonpos hqpos.le hqle1]
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_add hfin_sh hfin_kl,
    toReal_pmfShannonEntropy] at htoReal
  have hsplit : ∑ a : A, ((p a).toReal - (q a).toReal) * Real.log (q a).toReal =
      (∑ a : A, (p a).toReal * Real.log (q a).toReal) - negEntropy q := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, negEntropy_eq_sum]
  have hneg : ∑ a : A, -(p a).toReal * Real.log (q a).toReal =
      -∑ a : A, (p a).toReal * Real.log (q a).toReal := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg] at htoReal
  rw [hsplit, negEntropy_def]
  linarith

/-- Adding an action-independent constant offset `c` to the log-gradient term leaves the
Bregman expression invariant. -/
lemma bregman_offset_invariant (p q : PMF A) (c : ℝ) :
    ∑ a : A, ((p a).toReal - (q a).toReal) * (Real.log (q a).toReal + c) =
      ∑ a : A, ((p a).toReal - (q a).toReal) * Real.log (q a).toReal := by
  have hzero : ∑ a : A, ((p a).toReal - (q a).toReal) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
      PMF.sum_toReal_eq_one, sub_self, zero_mul]
  calc
    ∑ a : A, ((p a).toReal - (q a).toReal) * (Real.log (q a).toReal + c)
      = ∑ a : A, (((p a).toReal - (q a).toReal) * Real.log (q a).toReal +
          ((p a).toReal - (q a).toReal) * c) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ a : A, ((p a).toReal - (q a).toReal) * Real.log (q a).toReal) +
          ∑ a : A, ((p a).toReal - (q a).toReal) * c := Finset.sum_add_distrib
    _ = ∑ a : A, ((p a).toReal - (q a).toReal) * Real.log (q a).toReal := by
          rw [hzero, add_zero]

end EntropyAndBregman

section RDAScoreAndReadout

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Eq. (2) (Section 4.1): the uniform average over rounds
$1, \dots, t$ of state-visitation-weighted advantage inner products equals the single inner
product against `avgAdvantageScore` under `avgStateDist`. -/
theorem avg_policyScoreInner_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (π : S → PMF A) (t : ℕ) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
      policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
        (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) π =
      policyScoreInner (avgStateDist P hγ₀ hγ₁ ρ₀ πs t)
        (avgAdvantageScore P r hγ₀ hγ₁ ρ₀ πs t) π := by
  simp only [policyScoreInner_def, avgStateDist_apply]
  have hswap : (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, ∑ s : S,
      stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal =
      ∑ s : S, ∑ k ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set denom := ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s
  by_cases hpos : 0 < denom
  · have hsum_a : ∑ k ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) =
        ∑ a : A, (t : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 t,
          stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
          (π s a).toReal := by
      calc
        ∑ k ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
            ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal)
          = ∑ k ∈ Finset.Icc 1 t, ∑ a : A, (t : ℝ)⁻¹ *
              (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
                randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) * (π s a).toReal := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : A, ∑ k ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ *
              (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
                randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) * (π s a).toReal :=
              Finset.sum_comm
        _ = ∑ a : A, (t : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 t,
              stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
              (π s a).toReal := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [avgAdvantageScore_def]
    dsimp only
    rw [ite_eq_left hpos]
    have ht_ne : t ≠ 0 := by
      intro h0
      subst h0
      simp [denom] at hpos
    have ht_real_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne
    have hne : denom ≠ 0 := hpos.ne'
    change (t : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 t,
        stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
        (π s a).toReal =
      (t : ℝ)⁻¹ * denom * ((∑ k ∈ Finset.Icc 1 t,
        stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) / denom *
        (π s a).toReal)
    field_simp [hne, ht_real_ne]
  · have hnn : ∀ k ∈ Finset.Icc 1 t, 0 ≤ stateDist P hγ₀ hγ₁ ρ₀ (πs k) s :=
      fun k _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ (πs k) s
    have hden0 : denom = 0 := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg hnn)
    have hzero : ∀ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hden0
    have hlhs : ∑ k ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul, mul_zero]
    rw [hlhs, hden0, mul_zero, zero_mul]

/-- Statewise Fenchel variational inequality for negative entropy: for $\alpha > 0$,
$\langle p, q \rangle - \alpha \varphi(p) \le \mathrm{softmax}_\alpha(q)$, with equality
iff $p = \mathrm{gibbsPMF}\,\alpha\,q$. -/
lemma expectation_sub_mul_negEntropy_le_softMax [Nonempty A] {α : ℝ} (hα : 0 < α) (q : A → ℝ)
    (p : PMF A) :
    ∑ a : A, (p a).toReal * q a - α * negEntropy p ≤ softMax α q := by
  have h := expectation_add_entropy_le_softMax hα q p
  rw [negEntropy_def, pmfShannonEntropyReal_def]
  linarith

/-- Statewise equality characterization for `expectation_sub_mul_negEntropy_le_softMax`. -/
lemma expectation_sub_mul_negEntropy_eq_softMax_iff [Nonempty A] {α : ℝ} (hα : 0 < α)
    (q : A → ℝ) (p : PMF A) :
    ∑ a : A, (p a).toReal * q a - α * negEntropy p = softMax α q ↔ p = gibbsPMF α q := by
  have h := softMax_sub_expectation_add_entropy_eq_zero_iff hα q p
  rw [negEntropy_def, pmfShannonEntropyReal_def]
  constructor <;> intro heq
  · exact h.mp (by linarith)
  · linarith [h.mpr heq]

omit [Fintype S] in
private lemma statewise_rda_maximizer [Nonempty A] {α : ℝ} (hα : 0 < α) (z : A → ℝ)
    (p : PMF A) :
    ∑ a : A, z a * (p a).toReal - α * negEntropy p ≤
      ∑ a : A, z a * (gibbsPMF α z a).toReal - α * negEntropy (gibbsPMF α z) := by
  have h1 := expectation_sub_mul_negEntropy_le_softMax hα z p
  have h2 := (expectation_sub_mul_negEntropy_eq_softMax_iff hα z (gibbsPMF α z)).mpr rfl
  simp_rw [mul_comm (z _)]
  linarith

/-- Closed-form maximizer of the policy-space RDA objective (Eq. (3)): for
nonnegative state weights `d` and temperature $\alpha > 0$, `softmaxPolicy α Z` maximizes
$\langle Z, \pi \rangle_d - \alpha\,\varphi_d(\pi)$ over all policies $\pi$. -/
theorem softmaxPolicy_maximizes_rda [Nonempty A] {α : ℝ} (hα : 0 < α) {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) (Z : S → A → ℝ) (π : S → PMF A) :
    policyScoreInner d Z π - α * policyNegEntropy d π ≤
      policyScoreInner d Z (softmaxPolicy α Z) - α * policyNegEntropy d (softmaxPolicy α Z) := by
  rw [policyScoreInner_def, policyScoreInner_def, policyNegEntropy_def, policyNegEntropy_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hterm : d s * ∑ a : A, Z s a * (π s a).toReal - α * (d s * negEntropy (π s)) =
      d s * (∑ a : A, Z s a * (π s a).toReal - α * negEntropy (π s)) := by ring
  have hterm' : d s * ∑ a : A, Z s a * (softmaxPolicy α Z s a).toReal -
      α * (d s * negEntropy (softmaxPolicy α Z s)) =
      d s * (∑ a : A, Z s a * (gibbsPMF α (Z s) a).toReal -
        α * negEntropy (gibbsPMF α (Z s))) := by
    rw [softmaxPolicy_apply]
    ring
  rw [hterm, hterm']
  exact mul_le_mul_of_nonneg_left (statewise_rda_maximizer hα (Z s) (π s)) (hd s)

/-- Supportwise uniqueness of `softmaxPolicy α Z` as the maximizer of the policy-space RDA
objective: for nonnegative state weights `d`, any policy `π` attaining the maximum agrees with
`softmaxPolicy α Z` at every state `s` with `0 < d s` (`main_arxiv.tex:241`). -/
theorem softmaxPolicy_eq_of_pos_of_maximizes_rda [Nonempty A] {α : ℝ} (hα : 0 < α) {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) (Z : S → A → ℝ) {π : S → PMF A}
    (hmax : policyScoreInner d Z π - α * policyNegEntropy d π =
      policyScoreInner d Z (softmaxPolicy α Z) - α * policyNegEntropy d (softmaxPolicy α Z))
    {s : S} (hs : 0 < d s) :
    π s = softmaxPolicy α Z s := by
  have hgap_nn : ∀ s' ∈ (Finset.univ : Finset S),
      0 ≤ d s' * (∑ a : A, Z s' a * (gibbsPMF α (Z s') a).toReal -
        α * negEntropy (gibbsPMF α (Z s'))) -
        d s' * (∑ a : A, Z s' a * (π s' a).toReal - α * negEntropy (π s')) := fun s' _ ↦
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (statewise_rda_maximizer hα (Z s') (π s')) (hd s'))
  have hsum0 : ∑ s' : S,
      (d s' * (∑ a : A, Z s' a * (gibbsPMF α (Z s') a).toReal -
        α * negEntropy (gibbsPMF α (Z s'))) -
        d s' * (∑ a : A, Z s' a * (π s' a).toReal - α * negEntropy (π s'))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hl : ∑ s' : S, d s' * (∑ a : A, Z s' a * (gibbsPMF α (Z s') a).toReal -
        α * negEntropy (gibbsPMF α (Z s'))) =
        policyScoreInner d Z (softmaxPolicy α Z) - α * policyNegEntropy d (softmaxPolicy α Z) := by
      rw [policyScoreInner_def, policyNegEntropy_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [softmaxPolicy_apply]
      ring
    have hr : ∑ s' : S, d s' * (∑ a : A, Z s' a * (π s' a).toReal - α * negEntropy (π s')) =
        policyScoreInner d Z π - α * policyNegEntropy d π := by
      rw [policyScoreInner_def, policyNegEntropy_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hl, hr, hmax, sub_self]
  have hs0 := (Finset.sum_eq_zero_iff_of_nonneg hgap_nn).mp hsum0 s (Finset.mem_univ s)
  have heq : ∑ a : A, Z s a * (π s a).toReal - α * negEntropy (π s) =
      ∑ a : A, Z s a * (gibbsPMF α (Z s) a).toReal - α * negEntropy (gibbsPMF α (Z s)) := by
    nlinarith [hs]
  have hsoft := (expectation_sub_mul_negEntropy_eq_softMax_iff hα (Z s) (gibbsPMF α (Z s))).mpr rfl
  have hsoft' : ∑ a : A, (π s a).toReal * Z s a - α * negEntropy (π s) = softMax α (Z s) := by
    simp_rw [mul_comm (Z s _)] at heq hsoft
    linarith
  exact ((expectation_sub_mul_negEntropy_eq_softMax_iff hα (Z s) (π s)).mp hsoft').trans
    (softmaxPolicy_apply α Z s).symm

/-- Global uniqueness of `softmaxPolicy α Z` as the maximizer of the policy-space RDA objective
when all state weights `d s` are strictly positive. -/
theorem softmaxPolicy_eq_of_maximizes_rda [Nonempty A] {α : ℝ} (hα : 0 < α) {d : S → ℝ}
    (hd : ∀ s, 0 < d s) (Z : S → A → ℝ) {π : S → PMF A}
    (hmax : policyScoreInner d Z π - α * policyNegEntropy d π =
      policyScoreInner d Z (softmaxPolicy α Z) - α * policyNegEntropy d (softmaxPolicy α Z)) :
    π = softmaxPolicy α Z :=
  funext fun s ↦ softmaxPolicy_eq_of_pos_of_maximizes_rda hα (fun s' ↦ (hd s').le) Z hmax (hd s)

/-- Eqs. (1) and (3) for a general nonnegative stabilizer
schedule `βt : ℕ → ℝ` (`0 ≤ βt t`): with $\alpha_t = \lambda + \beta_t / t$, the softmax readout
of `avgAdvantageScore` maximizes the historical average advantage objective regularized by
$\alpha_t \varphi_{\bar d_t}$. -/
theorem avgAdvantageScore_softmaxPolicy_maximizes_schedule [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A)
    (t : ℕ) {lam : ℝ} (βt : ℕ → ℝ) (hlam : 0 < lam) (hbeta : 0 ≤ βt t) (π : S → PMF A) :
    let α := tempSchedule lam (βt t) t
    let dbar := avgStateDist P hγ₀ hγ₁ ρ₀ πs t
    let Zt := avgAdvantageScore P r hγ₀ hγ₁ ρ₀ πs t
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
          (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) π -
      α * policyNegEntropy dbar π ≤
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
          policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
            (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) (softmaxPolicy α Zt) -
        α * policyNegEntropy dbar (softmaxPolicy α Zt) := by
  dsimp only
  rw [avg_policyScoreInner_eq, avg_policyScoreInner_eq]
  exact softmaxPolicy_maximizes_rda (tempSchedule_pos hlam hbeta t)
    (avgStateDist_nonneg P hγ₀ hγ₁ ρ₀ πs t) _ π

/-- Constant-stabilizer specialization (`βt ≡ beta`) of
`avgAdvantageScore_softmaxPolicy_maximizes_schedule`. -/
theorem avgAdvantageScore_softmaxPolicy_maximizes [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A)
    (t : ℕ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 ≤ beta) (π : S → PMF A) :
    let α := tempSchedule lam beta t
    let dbar := avgStateDist P hγ₀ hγ₁ ρ₀ πs t
    let Zt := avgAdvantageScore P r hγ₀ hγ₁ ρ₀ πs t
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
          (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) π -
      α * policyNegEntropy dbar π ≤
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
          policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
            (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) (softmaxPolicy α Zt) -
        α * policyNegEntropy dbar (softmaxPolicy α Zt) :=
  avgAdvantageScore_softmaxPolicy_maximizes_schedule P r hγ₀ hγ₁ ρ₀ πs t (fun _ ↦ beta) hlam
    hbeta π

end RDAScoreAndReadout

section DualRegressionAndClipping

variable {S A : Type*}

/-- Population squared dual regression loss
$\mathcal{L}_{\mathrm{dual}}(Z) = \mathbb{E}_{(s, a, \hat A) \sim \mu}[(Z(s, a) - \hat A)^2]$
for a measure `μ` on sample space `Ω`, state-action projection `sa : Ω → S × A`, and advantage
label `Ahat : Ω → ℝ` (Eq. (4)). -/
def dualRegressionLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (sa : Ω → S × A)
    (Ahat : Ω → ℝ) (Z : S × A → ℝ) : ℝ :=
  ∫ ω, (Z (sa ω) - Ahat ω) ^ 2 ∂μ

/-- Definitional unfolding of `dualRegressionLoss`. -/
lemma dualRegressionLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (sa : Ω → S × A)
    (Ahat : Ω → ℝ) (Z : S × A → ℝ) :
    dualRegressionLoss μ sa Ahat Z = ∫ ω, (Z (sa ω) - Ahat ω) ^ 2 ∂μ := (rfl)

/-- Population conditional-mean replay Bayes target
$\widehat Z(s, a) = \mathbb{E}_\mu[\hat A \mid S = s, A = a]$ (Eq. (4)),
constructed via Doob–Dynkin factorization of `μ[Ahat | MeasurableSpace.comap sa inferInstance]`. -/
def condMeanScore {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure Ω) (sa : Ω → S × A) (Ahat : Ω → ℝ) : S × A → ℝ :=
  (stronglyMeasurable_condExp (m := MeasurableSpace.comap sa inferInstance) (μ := μ)
    (f := Ahat)).exists_eq_measurable_comp.choose

/-- Strong measurability of `condMeanScore` on `S × A`. -/
lemma condMeanScore_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) (sa : Ω → S × A) (Ahat : Ω → ℝ) :
    StronglyMeasurable (condMeanScore μ sa Ahat) :=
  (stronglyMeasurable_condExp (m := MeasurableSpace.comap sa inferInstance) (μ := μ)
    (f := Ahat)).exists_eq_measurable_comp.choose_spec.1

/-- Measurability of `condMeanScore` on `S × A`. -/
lemma condMeanScore_measurable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) (sa : Ω → S × A) (Ahat : Ω → ℝ) :
    Measurable (condMeanScore μ sa Ahat) :=
  (condMeanScore_stronglyMeasurable μ sa Ahat).measurable

/-- Composition with `sa` recovers the conditional expectation
`μ[Ahat | MeasurableSpace.comap sa inferInstance]` everywhere on `Ω`. -/
lemma condMeanScore_comp_sa {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) (sa : Ω → S × A) (Ahat : Ω → ℝ) :
    condMeanScore μ sa Ahat ∘ sa = μ[Ahat | MeasurableSpace.comap sa inferInstance] :=
  (stronglyMeasurable_condExp (m := MeasurableSpace.comap sa inferInstance) (μ := μ)
    (f := Ahat)).exists_eq_measurable_comp.choose_spec.2.symm

/-- Pointwise form of `condMeanScore_comp_sa`. -/
lemma condMeanScore_apply_sa {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) (sa : Ω → S × A) (Ahat : Ω → ℝ) (ω : Ω) :
    condMeanScore μ sa Ahat (sa ω) = (μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω :=
  congr_fun (condMeanScore_comp_sa μ sa Ahat) ω

/-- Square-integrability of `condMeanScore μ sa Ahat ∘ sa` when `Ahat ∈ L²(μ)`. -/
lemma memLp_condMeanScore_comp {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) (sa : Ω → S × A) {Ahat : Ω → ℝ}
    (hAhat : MemLp Ahat 2 μ) :
    MemLp (fun ω ↦ condMeanScore μ sa Ahat (sa ω)) 2 μ := by
  change MemLp (condMeanScore μ sa Ahat ∘ sa) 2 μ
  rw [condMeanScore_comp_sa]
  exact hAhat.condExp one_le_two

/-- Pythagorean decomposition of `dualRegressionLoss` around the conditional mean Bayes target
`condMeanScore` for an arbitrary finite (or probability) replay measure `μ`. -/
theorem dualRegressionLoss_pythagorean {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) [IsFiniteMeasure μ] {sa : Ω → S × A}
    (hsa : Measurable sa) {Ahat : Ω → ℝ} (hAhat : MemLp Ahat 2 μ)
    {Z : S × A → ℝ} (hZ_meas : Measurable Z) (hZ : MemLp (fun ω ↦ Z (sa ω)) 2 μ) :
    dualRegressionLoss μ sa Ahat Z =
      (∫ ω, (Z (sa ω) - condMeanScore μ sa Ahat (sa ω)) ^ 2 ∂μ) +
        dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) := by
  have hZm : StronglyMeasurable[MeasurableSpace.comap sa inferInstance] (fun ω ↦ Z (sa ω)) :=
    hZ_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hpyth := integral_sq_sub_eq_add_of_stronglyMeasurable hsa.comap_le hAhat hZ hZm
  have hlhs : dualRegressionLoss μ sa Ahat Z = ∫ ω, (Ahat ω - Z (sa ω)) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
  have hrhs1 : (∫ ω, (Z (sa ω) - condMeanScore μ sa Ahat (sa ω)) ^ 2 ∂μ) =
      ∫ ω, ((μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω - Z (sa ω)) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [condMeanScore_apply_sa μ sa Ahat ω]
    ring
  have hrhs2 : dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) =
      ∫ ω, (Ahat ω - (μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [condMeanScore_apply_sa μ sa Ahat ω]
    ring
  rw [hlhs, hrhs1, hrhs2]
  linarith

/-- Bayes optimality of `condMeanScore` for the population squared dual regression loss
(Eq. (4)). -/
theorem dualRegressionLoss_condMeanScore_le {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) [IsFiniteMeasure μ] {sa : Ω → S × A}
    (hsa : Measurable sa) {Ahat : Ω → ℝ} (hAhat : MemLp Ahat 2 μ)
    {Z : S × A → ℝ} (hZ_meas : Measurable Z) (hZ : MemLp (fun ω ↦ Z (sa ω)) 2 μ) :
    dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) ≤ dualRegressionLoss μ sa Ahat Z := by
  have hZm : AEStronglyMeasurable[MeasurableSpace.comap sa inferInstance]
      (fun ω ↦ Z (sa ω)) μ :=
    (hZ_meas.stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  have hle := integral_sub_condExp_sq_le hsa.comap_le hAhat hZm hZ
  have hlhs : dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) =
      ∫ ω, (Ahat ω - (μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [condMeanScore_apply_sa μ sa Ahat ω]
    ring
  have hrhs : dualRegressionLoss μ sa Ahat Z = ∫ ω, (Ahat ω - Z (sa ω)) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
  rwa [hlhs, hrhs]

/-- Almost-everywhere uniqueness of the Bayes-optimal dual score estimator: a measurable
`Z : S × A → ℝ` in `L²(μ)` minimizes `dualRegressionLoss μ sa Ahat` iff
`Z ∘ sa = condMeanScore μ sa Ahat ∘ sa` `μ`-almost everywhere. -/
theorem dualRegressionLoss_eq_condMeanScore_iff {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace A] (μ : Measure Ω) [IsFiniteMeasure μ]
    {sa : Ω → S × A} (hsa : Measurable sa) {Ahat : Ω → ℝ} (hAhat : MemLp Ahat 2 μ)
    {Z : S × A → ℝ} (hZ_meas : Measurable Z) (hZ : MemLp (fun ω ↦ Z (sa ω)) 2 μ) :
    dualRegressionLoss μ sa Ahat Z = dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) ↔
      (fun ω ↦ Z (sa ω)) =ᵐ[μ] (fun ω ↦ condMeanScore μ sa Ahat (sa ω)) := by
  have hZm : AEStronglyMeasurable[MeasurableSpace.comap sa inferInstance]
      (fun ω ↦ Z (sa ω)) μ :=
    (hZ_meas.stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  have hiff := integral_sub_sq_eq_condExp_iff hsa.comap_le hAhat hZm hZ
  have hlhs : dualRegressionLoss μ sa Ahat Z = ∫ ω, (Ahat ω - Z (sa ω)) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
  have hrhs : dualRegressionLoss μ sa Ahat (condMeanScore μ sa Ahat) =
      ∫ ω, (Ahat ω - (μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω) ^ 2 ∂μ := by
    rw [dualRegressionLoss_def]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [condMeanScore_apply_sa μ sa Ahat ω]
    ring
  have hae : ((fun ω ↦ Z (sa ω)) =ᵐ[μ] μ[Ahat | MeasurableSpace.comap sa inferInstance]) ↔
      (fun ω ↦ Z (sa ω)) =ᵐ[μ] (fun ω ↦ condMeanScore μ sa Ahat (sa ω)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · filter_upwards [h] with ω hω
      simpa only [condMeanScore_apply_sa μ sa Ahat ω] using hω
  rw [hlhs, hrhs, hiff, hae]

/-- Pointwise atomic conditional-mean identity: at any measurable singleton `p : S × A` with
positive replay probability `0 < μ.real (sa ⁻¹' {p})`, `condMeanScore μ sa Ahat p` equals the
fiber conditional expectation quotient `(∫ ω in sa ⁻¹' {p}, Ahat ω ∂μ) / μ.real (sa ⁻¹' {p})`. -/
theorem condMeanScore_eq_setIntegral_div {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] (μ : Measure Ω) [IsFiniteMeasure μ] {sa : Ω → S × A}
    (hsa : Measurable sa) {Ahat : Ω → ℝ} (hAhat : Integrable Ahat μ) {p : S × A}
    (hp : MeasurableSet ({p} : Set (S × A))) (hpos : 0 < μ.real (sa ⁻¹' {p})) :
    condMeanScore μ sa Ahat p = (∫ ω in sa ⁻¹' {p}, Ahat ω ∂μ) / μ.real (sa ⁻¹' {p}) := by
  have hfib : MeasurableSet[MeasurableSpace.comap sa inferInstance] (sa ⁻¹' {p}) :=
    ⟨{p}, hp, rfl⟩
  have hset := setIntegral_condExp hsa.comap_le hAhat hfib
  have hcongr : ∫ ω in sa ⁻¹' {p},
      (μ[Ahat | MeasurableSpace.comap sa inferInstance]) ω ∂μ =
      ∫ _ in sa ⁻¹' {p}, condMeanScore μ sa Ahat p ∂μ := by
    refine setIntegral_congr_fun (hsa hp) fun ω hω ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← condMeanScore_apply_sa μ sa Ahat ω, hω]
  rw [hcongr, setIntegral_const, smul_eq_mul] at hset
  exact (eq_div_iff hpos.ne').mpr (by linarith)

/-- Finite-buffer specialization of `dualRegressionLoss` under `w.toMeasure`: recovers the finite
weighted sum $\sum_i w(i)\,(Z(s_i, a_i) - \hat A_i)^2$. -/
lemma dualRegressionLoss_toMeasure_eq {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (w : PMF ι) (sa : ι → S × A) (Ahat : ι → ℝ)
    (Z : S × A → ℝ) :
    dualRegressionLoss w.toMeasure sa Ahat Z = ∑ i : ι, (w i).toReal * (Z (sa i) - Ahat i) ^ 2 := by
  rw [dualRegressionLoss_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, w.toMeasure_apply_singleton i (measurableSet_singleton i), smul_eq_mul]

/-- Finite-buffer specialization of `condMeanScore` under `w.toMeasure`: on any state-action pair
`p` with positive empirical replay weight, `condMeanScore w.toMeasure sa Ahat p` equals the exact
fiberwise empirical average. -/
lemma condMeanScore_toMeasure_eq_sum_div {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (w : PMF ι) (sa : ι → S × A)
    (Ahat : ι → ℝ) {p : S × A}
    (hpos : 0 < ∑ i : ι, (sa ⁻¹' {p}).indicator (fun i ↦ (w i).toReal) i) :
    condMeanScore w.toMeasure sa Ahat p =
      (∑ i : ι, (sa ⁻¹' {p}).indicator (fun i ↦ (w i).toReal * Ahat i) i) /
        (∑ i : ι, (sa ⁻¹' {p}).indicator (fun i ↦ (w i).toReal) i) := by
  have hsa : Measurable sa := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hfib : MeasurableSet (sa ⁻¹' {p}) := (Set.toFinite _).measurableSet
  have hreal : w.toMeasure.real (sa ⁻¹' {p}) =
      ∑ i : ι, (sa ⁻¹' {p}).indicator (fun i ↦ (w i).toReal) i := by
    have hconst : w.toMeasure.real (sa ⁻¹' {p}) =
        ∫ i : ι, (sa ⁻¹' {p}).indicator (fun _ ↦ (1 : ℝ)) i ∂w.toMeasure := by
      rw [integral_indicator hfib, setIntegral_const, smul_eq_mul, mul_one]
    rw [hconst, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_def, w.toMeasure_apply_singleton i (measurableSet_singleton i), smul_eq_mul]
    by_cases hi : i ∈ sa ⁻¹' {p} <;> simp [hi]
  have hint : ∫ i in sa ⁻¹' {p}, Ahat i ∂w.toMeasure =
      ∑ i : ι, (sa ⁻¹' {p}).indicator (fun i ↦ (w i).toReal * Ahat i) i := by
    rw [← integral_indicator hfib, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_def, w.toMeasure_apply_singleton i (measurableSet_singleton i), smul_eq_mul]
    by_cases hi : i ∈ sa ⁻¹' {p} <;> simp [hi]
  rw [← hreal, ← hint]
  exact condMeanScore_eq_setIntegral_div w.toMeasure hsa Integrable.of_finite
    (measurableSet_singleton p) (hreal ▸ hpos)

/-- Clipped score predictions stay within `epsClip` of `Zold`. -/
lemma abs_clippedScore_sub_le (Z Zold : S × A → ℝ) {epsClip : ℝ} (heps : 0 ≤ epsClip)
    (p : S × A) : |clippedScore Z Zold epsClip p - Zold p| ≤ epsClip := by
  rw [clippedScore_apply, add_sub_cancel_left]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le.mpr (by linarith)) (min_le_left _ _)⟩

/-- When `|Z p - Zold p| ≤ epsClip`, `clippedScore` coincides with `Z p`. -/
lemma clippedScore_eq_self_of_abs_sub_le {Z Zold : S × A → ℝ} {epsClip : ℝ} {p : S × A}
    (h : |Z p - Zold p| ≤ epsClip) : clippedScore Z Zold epsClip p = Z p := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  rw [clippedScore_apply, min_eq_right hhi, max_eq_right hlo, add_sub_cancel]

/-- On a finite replay buffer `w : PMF ι`, `dualRegressionLoss w.toMeasure` is controlled by
`2 * clippedDualLoss` (Appendix A.4). -/
lemma dualRegressionLoss_toMeasure_le_two_mul_clippedDualLoss {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (w : PMF ι) (sa : ι → S × A)
    (Ahat : ι → ℝ) (Z Zold : S × A → ℝ) (epsClip : ℝ) :
    dualRegressionLoss w.toMeasure sa Ahat Z ≤ 2 * clippedDualLoss w sa Ahat Z Zold epsClip := by
  rw [dualRegressionLoss_toMeasure_eq, clippedDualLoss_def, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by ring, one_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (le_max_left _ _) ENNReal.toReal_nonneg

end DualRegressionAndClipping

section ContinuousGaussianReadout

/-- Quadratic continuous-action dual score
$Z_\theta(a) = -\frac{1}{2} \sum_{i=1}^d (a_i - \mu_i)^2 / \sigma_i^2 + b$
(Appendix A.2). -/
def quadDualScore {d : ℕ} (μ σ : Fin d → ℝ) (b : ℝ) (a : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin d, (a i - μ i) ^ 2 / (σ i) ^ 2 + b

/-- Definitional unfolding of `quadDualScore`. -/
lemma quadDualScore_def {d : ℕ} (μ σ : Fin d → ℝ) (b : ℝ) (a : Fin d → ℝ) :
    quadDualScore μ σ b a =
      -(1 / 2 : ℝ) * ∑ i : Fin d, (a i - μ i) ^ 2 / (σ i) ^ 2 + b := (rfl)

private lemma exp_quadDualScore_eq_prod {d : ℕ} (μ σ : Fin d → ℝ) (b : ℝ) {α : ℝ}
    (hα : 0 < α) (hσ : ∀ i, 0 < σ i) (a : Fin d → ℝ) :
    Real.exp (quadDualScore μ σ b a / α) =
      Real.exp (b / α) *
        ∏ i : Fin d, (Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2)) *
          gaussianPDFReal (μ i) (Real.toNNReal (α * (σ i) ^ 2)) (a i)) := by
  have hterm : ∀ i : Fin d,
      Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2)) *
        gaussianPDFReal (μ i) (Real.toNNReal (α * (σ i) ^ 2)) (a i) =
        Real.exp (-((a i - μ i) ^ 2 / (2 * α * (σ i) ^ 2))) := fun i ↦ by
    have hvnn : 0 ≤ α * (σ i) ^ 2 := mul_nonneg hα.le (sq_nonneg (σ i))
    have hvpos : 0 < 2 * Real.pi * (α * (σ i) ^ 2) :=
      mul_pos (mul_pos zero_lt_two Real.pi_pos) (mul_pos hα (sq_pos_of_pos (hσ i)))
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ hvnn]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hvpos).ne', one_mul]
    congr 1
    have hne : α ≠ 0 := hα.ne'
    have hσne : σ i ≠ 0 := (hσ i).ne'
    field_simp [hne, hσne]
  simp_rw [hterm, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [quadDualScore_def, add_div, add_comm]
  congr 1
  rw [neg_mul, neg_div, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : α ≠ 0 := hα.ne'
  have hσne : σ i ≠ 0 := (hσ i).ne'
  field_simp [hne, hσne]

/-- Normalization integral of $\exp(Z_\theta(a)/\alpha)$ over $\mathbb{R}^d$ for the quadratic
dual score class (Appendix A.2). -/
theorem integral_exp_quadDualScore_div {d : ℕ} (μ σ : Fin d → ℝ) (b : ℝ) {α : ℝ} (hα : 0 < α)
    (hσ : ∀ i, 0 < σ i) :
    ∫ a : Fin d → ℝ, Real.exp (quadDualScore μ σ b a / α) =
      Real.exp (b / α) * ∏ i : Fin d, Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2)) := by
  have heq : (fun a : Fin d → ℝ ↦ Real.exp (quadDualScore μ σ b a / α)) =
      fun a ↦ Real.exp (b / α) *
        ∏ i : Fin d, (Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2)) *
          gaussianPDFReal (μ i) (Real.toNNReal (α * (σ i) ^ 2)) (a i)) :=
    funext (exp_quadDualScore_eq_prod μ σ b hα hσ)
  rw [heq, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun i y ↦ Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2)) *
        gaussianPDFReal (μ i) (Real.toNNReal (α * (σ i) ^ 2)) y)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hvpos : 0 < α * (σ i) ^ 2 := mul_pos hα (sq_pos_of_pos (hσ i))
  have hvne : Real.toNNReal (α * (σ i) ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.mpr hvpos).ne'
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one (μ i) hvne, mul_one]

/-- Exact continuous-action Boltzmann readout (Appendix A.2): normalizing
$\exp(Z_\theta(a) / \alpha)$ produces the diagonal Gaussian density
$\mathcal{N}(\mu, \alpha\,\mathrm{diag}(\sigma^2))$ independently of the state bias `b`. -/
theorem boltzmann_quadDualScore_eq_prod_gaussianPDFReal {d : ℕ} (μ σ : Fin d → ℝ) (b : ℝ)
    {α : ℝ} (hα : 0 < α) (hσ : ∀ i, 0 < σ i) (a : Fin d → ℝ) :
    Real.exp (quadDualScore μ σ b a / α) /
        (∫ a' : Fin d → ℝ, Real.exp (quadDualScore μ σ b a' / α)) =
      ∏ i : Fin d,
        gaussianPDFReal (μ i) (Real.toNNReal (α * (σ i) ^ 2)) (a i) := by
  rw [exp_quadDualScore_eq_prod μ σ b hα hσ a, integral_exp_quadDualScore_div μ σ b hα hσ]
  have hprod_ne : (∏ i : Fin d, Real.sqrt (2 * Real.pi * (α * (σ i) ^ 2))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    exact (Real.sqrt_pos.mpr
      (mul_pos (mul_pos zero_lt_two Real.pi_pos) (mul_pos hα (sq_pos_of_pos (hσ i))))).ne'
  rw [Finset.prod_mul_distrib, mul_div_mul_left _ _ (Real.exp_pos (b / α)).ne',
    mul_div_cancel_left₀ _ hprod_ne]

end ContinuousGaussianReadout

end Papers.arxiv_2610_04638

end
end
