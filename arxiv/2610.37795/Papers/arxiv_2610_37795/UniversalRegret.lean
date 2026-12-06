module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.TernaryKrichevskyTrofimov
public import Papers.arxiv_2610_37795.Defs
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Universal Schedule Mixture and Ternary Dirichlet-Multinomial Prior

This module formalizes Section IV-A, Section IV-B, and the Dirichlet-multinomial prior
construction of Section IV-C of `arXiv:2610.37795v1` under standard Lean axioms:

1. **Exponential Loss-to-Likelihood Mapping**: cumulative resolution loss $D_M(\tau)$,
   competitive exponential likelihood $P(\widetilde{\mathbf{x}}^M \mid \tau) = \exp(-\beta
   D_M(\tau))$, and the hindsight oracle likelihood identity over $\mathcal{T}_{k,M}$.
2. **Universal Schedule Mixture**: prior-weighted mixture
   $\widetilde{P}_u(\widetilde{\mathbf{x}}^M)$, cumulative mix-loss $L_M^{\mathrm{mix}}$, and
   the mixture domination inequality.
3. **Ternary Dirichlet-Multinomial Prior**: marginal integral over the 2-simplex $\Delta^2$
   via `TauCeti.Probability.dirichletMeasure`, closed-form Gamma ratio weight
   $P_{\mathrm{Dir}}(r, g, u)$, ternary Krichevsky--Trofimov sequential predictive rules,
   schedule prior $P(\tau)$, sub-probability normalization $\sum_{\tau \in \mathcal{T}_M} P(\tau)
   \le 1$, and nonnegativity of mix-loss for nonnegative frame losses.

## Main declarations

* `Papers.arxiv_2610_37795.cumulativeLoss`, `Papers.arxiv_2610_37795.pathLikelihood`,
  `Papers.arxiv_2610_37795.bestScheduleLoss`,
  `Papers.arxiv_2610_37795.hindsightOracleLikelihood`,
  `Papers.arxiv_2610_37795.hindsightOracleLikelihood_eq_exp_neg_mul_bestScheduleLoss`:
  cumulative loss, competitive likelihood, and hindsight oracle identity.
* `Papers.arxiv_2610_37795.universalMixture`, `Papers.arxiv_2610_37795.mixLoss`,
  `Papers.arxiv_2610_37795.mixLoss_le_cumulativeLoss_add`: universal schedule mixture,
  cumulative mix-loss, and mixture domination bound.
* `Papers.arxiv_2610_37795.ktResetProb`, `Papers.arxiv_2610_37795.ktGrowProb`,
  `Papers.arxiv_2610_37795.ktMaintainProb`,
  `Papers.arxiv_2610_37795.dirichletMultinomialWeight`,
  `Papers.arxiv_2610_37795.dirichletIntegral`,
  `Papers.arxiv_2610_37795.dirichletIntegral_eq_dirichletMultinomialWeight`,
  `Papers.arxiv_2610_37795.dirichletSchedulePrior`,
  `Papers.arxiv_2610_37795.dirichletSchedulePrior_eq_mul_dirichletIntegral`,
  `Papers.arxiv_2610_37795.sum_dirichletSchedulePrior_le_one`,
  `Papers.arxiv_2610_37795.mixLoss_dirichletSchedulePrior_nonneg`: ternary
  Krichevsky--Trofimov rules, canonical Dirichlet integral, closed-form schedule prior, and
  sub-probability normalization.

## Source correspondence

* `paper.tex`, Section IV (lines 209–291):
  - Eqs. (17)–(19) (`paper.tex:215-236`): `cumulativeLoss`,
    `pathLikelihood`, `bestScheduleLoss`, `hindsightOracleLikelihood`,
    `hindsightOracleLikelihood_eq_exp_neg_mul_bestScheduleLoss`.
  - Eqs. (20)–(21) (`paper.tex:241-256`):
    `universalMixture`, `mixLoss`, `mixLoss_le_cumulativeLoss_add`.
  - Eq. (22) (`paper.tex:262-271`): `dirichletIntegral`,
    `dirichletIntegral_eq_dirichletMultinomialWeight`.
  - Eqs. (23)–(25) (`paper.tex:273-283`): `ktResetProb`, `ktGrowProb`,
    `ktMaintainProb`, `dirichletMultinomialWeight_succ_reset`,
    `dirichletMultinomialWeight_succ_grow`, `dirichletMultinomialWeight_succ_maintain`.
  - Eq. (26) (`paper.tex:285-290`): `dirichletSchedulePrior`,
    `dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight`,
    `dirichletSchedulePrior_eq_mul_dirichletIntegral`, `sum_dirichletSchedulePrior_le_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_37795

open scoped BigOperators

/-! ### Exponential Loss-to-Likelihood Mapping and Universal Schedule Mixture -/

/-- Cumulative standardized resolution loss $D_M(\tau) = \sum_{m=1}^M d_{m,s_m}$ along schedule
$\tau$. -/
def cumulativeLoss {s_max M : ℕ} (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : ℝ :=
  ∑ m : Fin M, d m (τ m)

/-- Definitional formula for `cumulativeLoss`. -/
theorem cumulativeLoss_def {s_max M : ℕ} (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : cumulativeLoss d τ = ∑ m : Fin M, d m (τ m) := by rfl

/-- Pointwise evaluation formula for `cumulativeLoss`. -/
@[simp, grind =]
theorem cumulativeLoss_apply {s_max M : ℕ} (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : cumulativeLoss d τ = ∑ m : Fin M, d m (τ m) := by rfl

/-- On a static window schedule maintaining state $s^*$, the cumulative loss equals the sum of
frame losses at state $s^*$. -/
theorem cumulativeLoss_constSchedule {s_max M : ℕ} (d : Fin M → Fin (s_max + 1) → ℝ)
    (sStar : Fin (s_max + 1)) :
    cumulativeLoss d (constSchedule M sStar) = ∑ m : Fin M, d m sStar := by
  simp only [cumulativeLoss_apply, constSchedule_apply]

/-- Competitive exponential likelihood $P(\widetilde{\mathbf{x}}^M \mid \tau) =
\exp(-\beta D_M(\tau))$ assigned to schedule $\tau$ at inverse temperature $\beta > 0$. -/
noncomputable def pathLikelihood {s_max M : ℕ} (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : ℝ :=
  Real.exp (-β * cumulativeLoss d τ)

/-- Definitional formula for `pathLikelihood`. -/
theorem pathLikelihood_def {s_max M : ℕ} (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) :
    pathLikelihood β d τ = Real.exp (-β * cumulativeLoss d τ) := by rfl

/-- Pointwise evaluation formula for `pathLikelihood`. -/
@[simp, grind =]
theorem pathLikelihood_apply {s_max M : ℕ} (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) :
    pathLikelihood β d τ = Real.exp (-β * cumulativeLoss d τ) := by rfl

/-- Every competitive exponential path likelihood is strictly positive. -/
theorem pathLikelihood_pos {s_max M : ℕ} (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : 0 < pathLikelihood β d τ := Real.exp_pos _

/-- Minimum cumulative loss $\min_{\tau \in \mathcal{T}_{k,M}} D_M(\tau)$ over the bounded-switch
comparison class $\mathcal{T}_{k,M}$. -/
noncomputable def bestScheduleLoss (s_max k M : ℕ) (d : Fin M → Fin (s_max + 1) → ℝ) : ℝ :=
  ((boundedSwitchSchedules s_max k M).image (cumulativeLoss d)).min'
    (by simp [boundedSwitchSchedules_nonempty])

/-- Definitional formula for `bestScheduleLoss`. -/
theorem bestScheduleLoss_def (s_max k M : ℕ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    bestScheduleLoss s_max k M d =
      ((boundedSwitchSchedules s_max k M).image (cumulativeLoss d)).min'
        (by simp [boundedSwitchSchedules_nonempty]) := by rfl

/-- The minimum cumulative loss over $\mathcal{T}_{k,M}$ is at most the cumulative loss of any
schedule $\tau \in \mathcal{T}_{k,M}$. -/
theorem bestScheduleLoss_le {s_max k M : ℕ} (d : Fin M → Fin (s_max + 1) → ℝ)
    {τ : Fin M → Fin (s_max + 1)} (hτ : τ ∈ boundedSwitchSchedules s_max k M) :
    bestScheduleLoss s_max k M d ≤ cumulativeLoss d τ :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)

/-- Maximum competitive likelihood $P^*(\widetilde{\mathbf{x}}^M) =
\max_{\tau \in \mathcal{T}_{k,M}} P(\widetilde{\mathbf{x}}^M \mid \tau)$ attained by the hindsight
oracle over $\mathcal{T}_{k,M}$. -/
noncomputable def hindsightOracleLikelihood (s_max k M : ℕ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) : ℝ :=
  ((boundedSwitchSchedules s_max k M).image (pathLikelihood β d)).max'
    (by simp [boundedSwitchSchedules_nonempty])

/-- Definitional formula for `hindsightOracleLikelihood`. -/
theorem hindsightOracleLikelihood_def (s_max k M : ℕ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) :
    hindsightOracleLikelihood s_max k M β d =
      ((boundedSwitchSchedules s_max k M).image (pathLikelihood β d)).max'
        (by simp [boundedSwitchSchedules_nonempty]) := by rfl

/-- Every schedule $\tau \in \mathcal{T}_{k,M}$ has competitive likelihood at most the hindsight
oracle likelihood. -/
theorem le_hindsightOracleLikelihood {s_max k M : ℕ} (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ)
    {τ : Fin M → Fin (s_max + 1)} (hτ : τ ∈ boundedSwitchSchedules s_max k M) :
    pathLikelihood β d τ ≤ hindsightOracleLikelihood s_max k M β d :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hτ)

/-- Hindsight oracle likelihood identity: maximizing $P(\widetilde{\mathbf{x}}^M \mid \tau)$ over
$\tau \in \mathcal{T}_{k,M}$ equals $\exp(-\beta \min_{\tau \in \mathcal{T}_{k,M}} D_M(\tau))$. -/
theorem hindsightOracleLikelihood_eq_exp_neg_mul_bestScheduleLoss {s_max k M : ℕ} {β : ℝ}
    (hβ : 0 < β) (d : Fin M → Fin (s_max + 1) → ℝ) :
    hindsightOracleLikelihood s_max k M β d =
      Real.exp (-β * bestScheduleLoss s_max k M d) := by
  apply le_antisymm
  · rw [hindsightOracleLikelihood_def]
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨τ, hτ, rfl⟩
    rw [pathLikelihood_apply]
    apply Real.exp_le_exp.mpr
    have hle := bestScheduleLoss_le d hτ
    linarith [mul_le_mul_of_nonneg_left hle hβ.le]
  · have hmem : bestScheduleLoss s_max k M d ∈
        (boundedSwitchSchedules s_max k M).image (cumulativeLoss d) := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨τ, hτ, hτ_eq⟩
    rw [← hτ_eq]
    exact le_hindsightOracleLikelihood β d hτ

/-- The universal prior-weighted schedule mixture
$\widetilde{P}_u(\widetilde{\mathbf{x}}^M) =
\sum_{\tau \in \mathcal{T}_M} P(\tau) \exp(-\beta D_M(\tau))$. -/
noncomputable def universalMixture {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) : ℝ :=
  ∑ τ ∈ admissibleSchedules s_max M, P τ * pathLikelihood β d τ

/-- Definitional formula for `universalMixture`. -/
theorem universalMixture_def {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    universalMixture P β d =
      ∑ τ ∈ admissibleSchedules s_max M, P τ * pathLikelihood β d τ := by rfl

/-- Pointwise evaluation formula for `universalMixture`. -/
@[simp, grind =]
theorem universalMixture_apply {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    universalMixture P β d =
      ∑ τ ∈ admissibleSchedules s_max M, P τ * pathLikelihood β d τ := by rfl

/-- Any individual schedule's prior-weighted likelihood lower-bounds the universal mixture whenever
the prior is nonnegative on $\mathcal{T}_M$. -/
theorem single_le_universalMixture {s_max M : ℕ} {P : (Fin M → Fin (s_max + 1)) → ℝ}
    (hP_nonneg : ∀ τ ∈ admissibleSchedules s_max M, 0 ≤ P τ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) {τStar : Fin M → Fin (s_max + 1)}
    (hτ : τStar ∈ admissibleSchedules s_max M) :
    P τStar * pathLikelihood β d τStar ≤ universalMixture P β d := by
  rw [universalMixture_apply]
  exact Finset.single_le_sum
    (fun τ hτ_mem ↦ mul_nonneg (hP_nonneg τ hτ_mem) (pathLikelihood_pos β d τ).le) hτ

/-- Cumulative mix-loss
$L_M^{\mathrm{mix}} = -\beta^{-1} \ln \widetilde{P}_u(\widetilde{\mathbf{x}}^M)$
of the universal schedule mixture. -/
noncomputable def mixLoss {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) : ℝ :=
  -β⁻¹ * Real.log (universalMixture P β d)

/-- Definitional formula for `mixLoss`. -/
theorem mixLoss_def {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    mixLoss P β d = -β⁻¹ * Real.log (universalMixture P β d) := by rfl

/-- Pointwise evaluation formula for `mixLoss`. -/
@[simp, grind =]
theorem mixLoss_apply {s_max M : ℕ} (P : (Fin M → Fin (s_max + 1)) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    mixLoss P β d = -β⁻¹ * Real.log (universalMixture P β d) := by rfl

/-- Mixture domination inequality: the cumulative mix-loss of the universal schedule mixture is
bounded above by the cumulative loss of any admissible schedule $\tau^*$ plus its scaled negative
log-prior code length $\beta^{-1} \ln(1 / P(\tau^*))$. -/
theorem mixLoss_le_cumulativeLoss_add {s_max M : ℕ}
    {P : (Fin M → Fin (s_max + 1)) → ℝ} {β : ℝ} (hβ : 0 < β)
    (hP_nonneg : ∀ τ ∈ admissibleSchedules s_max M, 0 ≤ P τ)
    (d : Fin M → Fin (s_max + 1) → ℝ) {τStar : Fin M → Fin (s_max + 1)}
    (hτ : τStar ∈ admissibleSchedules s_max M) (hP_pos : 0 < P τStar) :
    mixLoss P β d ≤ cumulativeLoss d τStar + β⁻¹ * Real.log (1 / P τStar) := by
  have hterm_pos : 0 < P τStar * pathLikelihood β d τStar :=
    mul_pos hP_pos (pathLikelihood_pos β d τStar)
  have hle : P τStar * pathLikelihood β d τStar ≤ universalMixture P β d :=
    single_le_universalMixture hP_nonneg β d hτ
  have hlog : Real.log (P τStar * pathLikelihood β d τStar) ≤
      Real.log (universalMixture P β d) := Real.log_le_log hterm_pos hle
  rw [Real.log_mul hP_pos.ne' (pathLikelihood_pos β d τStar).ne', pathLikelihood_apply,
    Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hβ).le
  have hlog_inv : Real.log (1 / P τStar) = -Real.log (P τStar) := by rw [one_div, Real.log_inv]
  rw [mixLoss_apply, hlog_inv]
  have hcancel : β⁻¹ * (-β * cumulativeLoss d τStar) = -cumulativeLoss d τStar := by
    have hβ_ne : β ≠ 0 := hβ.ne'; field_simp [hβ_ne]
  linarith

/-! ### Ternary Dirichlet-Multinomial Prior and Krichevsky--Trofimov Rules -/

/-- Krichevsky--Trofimov sequential predictive probability of a `reset` transition given prior
action counts $(r, g, u)$ with symmetric Dirichlet parameter $1/3$. -/
noncomputable abbrev ktResetProb (r g u : ℕ) : ℝ :=
  ProbabilityTheory.ternaryKTResetProb r g u

/-- Definitional formula for `ktResetProb`. -/
theorem ktResetProb_def (r g u : ℕ) :
    ktResetProb r g u = ((r : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) :=
  ProbabilityTheory.ternaryKTResetProb_apply r g u

/-- Krichevsky--Trofimov sequential predictive probability of a `grow` transition given prior
action counts $(r, g, u)$ with symmetric Dirichlet parameter $1/3$. -/
noncomputable abbrev ktGrowProb (r g u : ℕ) : ℝ :=
  ProbabilityTheory.ternaryKTGrowProb r g u

/-- Definitional formula for `ktGrowProb`. -/
theorem ktGrowProb_def (r g u : ℕ) :
    ktGrowProb r g u = ((g : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) :=
  ProbabilityTheory.ternaryKTGrowProb_apply r g u

/-- Krichevsky--Trofimov sequential predictive probability of a `maintain` transition given prior
action counts $(r, g, u)$ with symmetric Dirichlet parameter $1/3$. -/
noncomputable abbrev ktMaintainProb (r g u : ℕ) : ℝ :=
  ProbabilityTheory.ternaryKTMaintainProb r g u

/-- Definitional formula for `ktMaintainProb`. -/
theorem ktMaintainProb_def (r g u : ℕ) :
    ktMaintainProb r g u = ((u : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) :=
  ProbabilityTheory.ternaryKTMaintainProb_apply r g u

/-- The Krichevsky--Trofimov `reset` predictive probability is strictly positive. -/
theorem ktResetProb_pos (r g u : ℕ) : 0 < ktResetProb r g u :=
  ProbabilityTheory.ternaryKTResetProb_pos r g u

/-- The Krichevsky--Trofimov `grow` predictive probability is strictly positive. -/
theorem ktGrowProb_pos (r g u : ℕ) : 0 < ktGrowProb r g u :=
  ProbabilityTheory.ternaryKTGrowProb_pos r g u

/-- The Krichevsky--Trofimov `maintain` predictive probability is strictly positive. -/
theorem ktMaintainProb_pos (r g u : ℕ) : 0 < ktMaintainProb r g u :=
  ProbabilityTheory.ternaryKTMaintainProb_pos r g u

/-- The ternary Krichevsky--Trofimov sequential transition probabilities sum to unity for all
action count triples $(r, g, u)$. -/
theorem ktResetProb_add_ktGrowProb_add_ktMaintainProb (r g u : ℕ) :
    ktResetProb r g u + ktGrowProb r g u + ktMaintainProb r g u = 1 :=
  ProbabilityTheory.ternaryKTResetProb_add_ternaryKTGrowProb_add_ternaryKTMaintainProb r g u

/-- Closed-form marginal Dirichlet-multinomial weight
$P_{\mathrm{Dir}}(r, g, u) = \frac{1}{\Gamma(r+g+u+1)}
\frac{\Gamma(r+1/3)}{\Gamma(1/3)} \frac{\Gamma(g+1/3)}{\Gamma(1/3)}
\frac{\Gamma(u+1/3)}{\Gamma(1/3)}$ obtained by integrating the symmetric $\mathrm{Dir}(1/3,1/3,1/3)$
density over the 2-simplex $\Delta^2$. -/
noncomputable abbrev dirichletMultinomialWeight (r g u : ℕ) : ℝ :=
  ProbabilityTheory.ternaryDirichletWeight r g u

/-- Definitional formula for `dirichletMultinomialWeight`. -/
theorem dirichletMultinomialWeight_def (r g u : ℕ) :
    dirichletMultinomialWeight r g u =
      (Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1))⁻¹ *
        ((Real.Gamma ((r : ℝ) + 1 / 3) / Real.Gamma (1 / 3)) *
          (Real.Gamma ((g : ℝ) + 1 / 3) / Real.Gamma (1 / 3)) *
          (Real.Gamma ((u : ℝ) + 1 / 3) / Real.Gamma (1 / 3))) := by
  change ProbabilityTheory.ternaryDirichletWeight r g u = _
  rw [ProbabilityTheory.ternaryDirichletWeight_apply]; ring

/-- The Dirichlet-multinomial weight is strictly positive for all action count triples. -/
theorem dirichletMultinomialWeight_pos (r g u : ℕ) : 0 < dirichletMultinomialWeight r g u :=
  ProbabilityTheory.ternaryDirichletWeight_pos r g u

/-- The empty action sequence has Dirichlet-multinomial weight $1$. -/
theorem dirichletMultinomialWeight_zero : dirichletMultinomialWeight 0 0 0 = 1 :=
  ProbabilityTheory.ternaryDirichletWeight_zero

/-- Appending a `reset` transition multiplies the Dirichlet-multinomial weight by the sequential
Krichevsky--Trofimov predictive probability `ktResetProb r g u`. -/
theorem dirichletMultinomialWeight_succ_reset (r g u : ℕ) :
    dirichletMultinomialWeight (r + 1) g u =
      dirichletMultinomialWeight r g u * ktResetProb r g u := by
  change ProbabilityTheory.ternaryDirichletWeight (r + 1) g u =
    ProbabilityTheory.ternaryDirichletWeight r g u * ProbabilityTheory.ternaryKTResetProb r g u
  rw [ProbabilityTheory.ternaryDirichletWeight_succ_reset, mul_comm]

/-- Appending a `grow` transition multiplies the Dirichlet-multinomial weight by the sequential
Krichevsky--Trofimov predictive probability `ktGrowProb r g u`. -/
theorem dirichletMultinomialWeight_succ_grow (r g u : ℕ) :
    dirichletMultinomialWeight r (g + 1) u =
      dirichletMultinomialWeight r g u * ktGrowProb r g u := by
  change ProbabilityTheory.ternaryDirichletWeight r (g + 1) u =
    ProbabilityTheory.ternaryDirichletWeight r g u * ProbabilityTheory.ternaryKTGrowProb r g u
  rw [ProbabilityTheory.ternaryDirichletWeight_succ_grow, mul_comm]

/-- Appending a `maintain` transition multiplies the Dirichlet-multinomial weight by the sequential
Krichevsky--Trofimov predictive probability `ktMaintainProb r g u`. -/
theorem dirichletMultinomialWeight_succ_maintain (r g u : ℕ) :
    dirichletMultinomialWeight r g (u + 1) =
      dirichletMultinomialWeight r g u * ktMaintainProb r g u := by
  change ProbabilityTheory.ternaryDirichletWeight r g (u + 1) =
    ProbabilityTheory.ternaryDirichletWeight r g u * ProbabilityTheory.ternaryKTMaintainProb r g u
  rw [ProbabilityTheory.ternaryDirichletWeight_succ_maintain, mul_comm]

/-- Marginal Dirichlet integral over the 2-simplex $\Delta^2$ under the symmetric
$\mathrm{Dir}(1/3, 1/3, 1/3)$ probability measure `TauCeti.Probability.dirichletMeasure`:
$P_{\mathrm{Dir}}(r, g, u) =
\frac{\Gamma(1)}{\Gamma(1/3)^3} \int_{\Delta^2} \theta_r^{r-2/3} \theta_g^{g-2/3}
\theta_u^{u-2/3} \, d\boldsymbol{\theta}$. -/
noncomputable def dirichletIntegral (r g u : ℕ) : ℝ :=
  ∫ θ, (θ .reset ^ r * θ .grow ^ g * θ .maintain ^ u)
    ∂TauCeti.Probability.dirichletMeasure (fun _ : TransitionAction ↦ (1 / 3 : ℝ))

/-- Definitional formula for `dirichletIntegral`. -/
theorem dirichletIntegral_def (r g u : ℕ) :
    dirichletIntegral r g u =
      ∫ θ, (θ .reset ^ r * θ .grow ^ g * θ .maintain ^ u)
        ∂TauCeti.Probability.dirichletMeasure (fun _ : TransitionAction ↦ (1 / 3 : ℝ)) := by rfl

private def transitionActionEquivFin3 : TransitionAction ≃ Fin 3 where
  toFun
    | .reset => 0
    | .grow => 1
    | .maintain => 2
  invFun
    | ⟨0, _⟩ => .reset
    | ⟨1, _⟩ => .grow
    | ⟨2, _⟩ => .maintain
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluating the symmetric $\mathrm{Dir}(1/3, 1/3, 1/3)$ mixed-moment integral over the
2-simplex $\Delta^2$ yields the closed-form Gamma-ratio weight `dirichletMultinomialWeight`. -/
theorem dirichletIntegral_eq_dirichletMultinomialWeight (r g u : ℕ) :
    dirichletIntegral r g u = dirichletMultinomialWeight r g u := by
  have : Nonempty TransitionAction := ⟨.reset⟩
  let k : TransitionAction → ℕ
    | .reset => r
    | .grow => g
    | .maintain => u
  have hintegrand :
      (fun θ : EuclideanSpace ℝ TransitionAction ↦
        θ .reset ^ r * θ .grow ^ g * θ .maintain ^ u) =
      (fun θ : EuclideanSpace ℝ TransitionAction ↦ ∏ a : TransitionAction, θ a ^ k a) := by
    funext θ
    rw [prod_transitionAction]
  rw [dirichletIntegral_def, hintegrand,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ by norm_num) k]
  have hsum_a : ∑ _a : TransitionAction, (1 / 3 : ℝ) = 1 := by
    rw [sum_transitionAction]; norm_num
  have hsum_k : ∑ a : TransitionAction, (k a : ℝ) = (r : ℝ) + (g : ℝ) + (u : ℝ) := by
    rw [sum_transitionAction]
  rw [hsum_a, hsum_k, Real.Gamma_one, one_div, prod_transitionAction,
    dirichletMultinomialWeight_def]
  simp only [k]
  rw [add_comm (1 : ℝ), add_comm (1 / 3 : ℝ) (r : ℝ), add_comm (1 / 3 : ℝ) (g : ℝ),
    add_comm (1 / 3 : ℝ) (u : ℝ)]

/-- The closed-form Dirichlet-multinomial prior probability assigned to an $M$-frame window
schedule $\tau$:
$P(\tau) = \pi_0(s_1) \frac{1}{\Gamma(M)} \prod_{a \in \mathcal{A}}
\frac{\Gamma(c_a(\tau) + 1/3)}{\Gamma(1/3)}$. -/
noncomputable def dirichletSchedulePrior {s_max M : ℕ} (hM : 0 < M)
    (π₀ : Fin (s_max + 1) → ℝ) (τ : Fin M → Fin (s_max + 1)) : ℝ :=
  π₀ (τ ⟨0, hM⟩) * (Real.Gamma (M : ℝ))⁻¹ *
    (∏ a : TransitionAction, (Real.Gamma ((actionCount τ a : ℝ) + 1 / 3) / Real.Gamma (1 / 3)))

/-- Definitional formula for `dirichletSchedulePrior`. -/
theorem dirichletSchedulePrior_def {s_max M : ℕ} (hM : 0 < M)
    (π₀ : Fin (s_max + 1) → ℝ) (τ : Fin M → Fin (s_max + 1)) :
    dirichletSchedulePrior hM π₀ τ =
      π₀ (τ ⟨0, hM⟩) * (Real.Gamma (M : ℝ))⁻¹ *
        (∏ a : TransitionAction,
          (Real.Gamma ((actionCount τ a : ℝ) + 1 / 3) / Real.Gamma (1 / 3))) := by rfl

/-- Pointwise evaluation formula for `dirichletSchedulePrior`. -/
@[simp, grind =]
theorem dirichletSchedulePrior_apply {s_max M : ℕ} (hM : 0 < M)
    (π₀ : Fin (s_max + 1) → ℝ) (τ : Fin M → Fin (s_max + 1)) :
    dirichletSchedulePrior hM π₀ τ =
      π₀ (τ ⟨0, hM⟩) * (Real.Gamma (M : ℝ))⁻¹ *
        (∏ a : TransitionAction,
          (Real.Gamma ((actionCount τ a : ℝ) + 1 / 3) / Real.Gamma (1 / 3))) := by rfl

/-- The schedule prior $P(\tau)$ factors into the initial state prior $\pi_0(s_1)$ times the
Dirichlet-multinomial weight of the action counts $(r, g, u)$. -/
theorem dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight {s_max M : ℕ} (hM : 0 < M)
    (π₀ : Fin (s_max + 1) → ℝ) (τ : Fin M → Fin (s_max + 1)) :
    dirichletSchedulePrior hM π₀ τ =
      π₀ (τ ⟨0, hM⟩) *
        dirichletMultinomialWeight
          (actionCount τ .reset) (actionCount τ .grow) (actionCount τ .maintain) := by
  rw [dirichletSchedulePrior_apply, dirichletMultinomialWeight_def, prod_transitionAction]
  have hsum : ((actionCount τ .reset : ℝ) + (actionCount τ .grow : ℝ) +
      (actionCount τ .maintain : ℝ) + 1) = (M : ℝ) := by
    have hnat := actionCount_reset_add_grow_add_maintain τ
    have hM1 : (M - 1) + 1 = M := Nat.sub_add_cancel hM
    exact_mod_cast congrArg (· + 1) hnat |>.trans hM1
  rw [hsum]; ring

/-- The schedule prior $P(\tau)$ equals the initial state prior $\pi_0(s_1)$ multiplied by the
marginal $\mathrm{Dir}(1/3, 1/3, 1/3)$ integral over $\Delta^2$. -/
theorem dirichletSchedulePrior_eq_mul_dirichletIntegral {s_max M : ℕ} (hM : 0 < M)
    (π₀ : Fin (s_max + 1) → ℝ) (τ : Fin M → Fin (s_max + 1)) :
    dirichletSchedulePrior hM π₀ τ =
      π₀ (τ ⟨0, hM⟩) *
        dirichletIntegral
          (actionCount τ .reset) (actionCount τ .grow) (actionCount τ .maintain) := by
  rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight,
    dirichletIntegral_eq_dirichletMultinomialWeight]

/-- The Dirichlet-multinomial schedule prior is nonnegative whenever $\pi_0$ is nonnegative. -/
theorem dirichletSchedulePrior_nonneg {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s) (τ : Fin M → Fin (s_max + 1)) :
    0 ≤ dirichletSchedulePrior hM π₀ τ := by
  rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight]
  exact mul_nonneg (hπ₀ _) (dirichletMultinomialWeight_pos _ _ _).le

/-- The Dirichlet-multinomial schedule prior is strictly positive on schedule $\tau$ whenever its
initial state has strictly positive prior mass $\pi_0(\tau_0) > 0$. -/
theorem dirichletSchedulePrior_pos {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (τ : Fin M → Fin (s_max + 1)) (hπ₀ : 0 < π₀ (τ ⟨0, hM⟩)) :
    0 < dirichletSchedulePrior hM π₀ τ := by
  rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight]
  exact mul_pos hπ₀ (dirichletMultinomialWeight_pos _ _ _)

/-- Minimum initial prior mass $\pi_{\min} = \min_{s \in \mathcal{S}} \pi_0(s)$. -/
noncomputable def minInitialPrior {s_max : ℕ} (π₀ : Fin (s_max + 1) → ℝ) : ℝ :=
  (Finset.univ.image π₀).min' (by simp)

/-- Definitional formula for `minInitialPrior`. -/
theorem minInitialPrior_def {s_max : ℕ} (π₀ : Fin (s_max + 1) → ℝ) :
    minInitialPrior π₀ = (Finset.univ.image π₀).min' (by simp) := by rfl

/-- The minimum initial prior mass lower-bounds $\pi_0(s)$ for every state $s$. -/
theorem minInitialPrior_le {s_max : ℕ} (π₀ : Fin (s_max + 1) → ℝ) (s : Fin (s_max + 1)) :
    minInitialPrior π₀ ≤ π₀ s :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- The minimum initial prior mass is strictly positive whenever $\pi_0$ is strictly positive on
every resolution state. -/
theorem minInitialPrior_pos {s_max : ℕ} {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s) :
    0 < minInitialPrior π₀ := by
  rw [minInitialPrior_def, Finset.lt_min'_iff]
  intro y hy; rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩; exact hπ₀ s

/-! ### Sub-Probability Normalization and Mix-Loss Nonnegativity -/

private def seqActionCount {n : ℕ} (a : Fin n → TransitionAction) (x : TransitionAction) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ a i = x)).card

private lemma seqActionCount_eq_seqCountFin3 {n : ℕ} (a : Fin n → TransitionAction)
    (x : TransitionAction) :
    seqActionCount a x =
      ProbabilityTheory.seqCountFin3 (fun i ↦ transitionActionEquivFin3 (a i))
        (transitionActionEquivFin3 x) := by
  unfold seqActionCount
  rw [ProbabilityTheory.seqCountFin3_apply]
  congr 1; ext i
  simp [transitionActionEquivFin3.apply_eq_iff_eq]

private lemma sum_dirichletMultinomialWeight_seq (n : ℕ) :
    ∑ a : Fin n → TransitionAction,
      dirichletMultinomialWeight
        (seqActionCount a .reset) (seqActionCount a .grow) (seqActionCount a .maintain) = 1 := by
  let e : (Fin n → TransitionAction) ≃ (Fin n → Fin 3) :=
    Equiv.piCongrRight fun _ ↦ transitionActionEquivFin3
  have he : ∑ a : Fin n → TransitionAction,
        dirichletMultinomialWeight
          (seqActionCount a .reset) (seqActionCount a .grow) (seqActionCount a .maintain) =
      ∑ b : Fin n → Fin 3,
        ProbabilityTheory.ternaryDirichletWeight
          (ProbabilityTheory.seqCountFin3 b 0)
          (ProbabilityTheory.seqCountFin3 b 1)
          (ProbabilityTheory.seqCountFin3 b 2) := by
    refine Fintype.sum_equiv e _ _ fun a ↦ ?_
    simp_rw [seqActionCount_eq_seqCountFin3]
    rfl
  exact he.trans (ProbabilityTheory.sum_ternaryDirichletWeight_seq_eq_one n)

private lemma next_eq_of_stepAction {s_max M : ℕ} {τ : Fin M → Fin (s_max + 1)}
    (hτ : IsAdmissibleSchedule τ) (m : ℕ) (hm : m + 1 < M) :
    (stepAction τ ⟨m, by omega⟩ = .maintain → τ ⟨m + 1, hm⟩ = τ ⟨m, Nat.lt_of_succ_lt hm⟩) ∧
    (stepAction τ ⟨m, by omega⟩ = .grow →
      (τ ⟨m + 1, hm⟩).1 = (τ ⟨m, Nat.lt_of_succ_lt hm⟩).1 + 1) ∧
    (stepAction τ ⟨m, by omega⟩ = .reset → (τ ⟨m + 1, hm⟩).1 = 0) := by
  have hadm := isAdmissibleTransition_iff.mp ((isAdmissibleSchedule_iff.mp hτ) m hm)
  refine ⟨fun h ↦ (stepAction_eq_maintain_iff τ ⟨m, by omega⟩).mp h, ?_, ?_⟩
  · intro h
    rw [stepAction_def] at h
    dsimp only at h
    split_ifs at h with hm_eq hg_eq
    exact hg_eq
  · intro h
    rw [stepAction_def] at h
    dsimp only at h
    split_ifs at h with hm_eq hg_eq
    rcases hadm with hEq | hGrow | hZero
    · exact absurd (Fin.ext hEq) hm_eq
    · exact absurd hGrow hg_eq
    · exact hZero

private lemma admissibleSchedule_eq_of_init_and_stepAction {s_max M : ℕ} (hM : 0 < M)
    {τ₁ τ₂ : Fin M → Fin (s_max + 1)}
    (h₁ : IsAdmissibleSchedule τ₁) (h₂ : IsAdmissibleSchedule τ₂)
    (h0 : τ₁ ⟨0, hM⟩ = τ₂ ⟨0, hM⟩) (hstep : stepAction τ₁ = stepAction τ₂) :
    τ₁ = τ₂ := by
  funext ⟨m, hm⟩
  induction m with
  | zero => exact h0
  | succ m ih =>
      have hm_lt : m < M := Nat.lt_of_succ_lt hm
      have hprev : τ₁ ⟨m, hm_lt⟩ = τ₂ ⟨m, hm_lt⟩ := ih hm_lt
      have hact : stepAction τ₁ ⟨m, by omega⟩ = stepAction τ₂ ⟨m, by omega⟩ :=
        congrFun hstep ⟨m, by omega⟩
      have hnext₁ := next_eq_of_stepAction h₁ m hm
      have hnext₂ := next_eq_of_stepAction h₂ m hm
      cases ha : stepAction τ₁ ⟨m, by omega⟩
      · have ha₂ : stepAction τ₂ ⟨m, by omega⟩ = .reset := hact.symm.trans ha
        exact Fin.ext ((hnext₁.2.2 ha).trans (hnext₂.2.2 ha₂).symm)
      · have ha₂ : stepAction τ₂ ⟨m, by omega⟩ = .grow := hact.symm.trans ha
        exact Fin.ext (by rw [hnext₁.2.1 ha, hnext₂.2.1 ha₂, hprev])
      · have ha₂ : stepAction τ₂ ⟨m, by omega⟩ = .maintain := hact.symm.trans ha
        exact (hnext₁.1 ha).trans (hprev.trans (hnext₂.1 ha₂).symm)

/-- The Dirichlet-multinomial schedule prior defines a sub-probability distribution over all
causally admissible window schedules $\mathcal{T}_M$: $\sum_{\tau \in \mathcal{T}_M} P(\tau)
\le 1$ (with strict inequality whenever boundary-infeasible `grow` transitions exist at
$s = s_{\max}$ or duplicate `reset`/`maintain` transitions occur at $s = 0$). -/
theorem sum_dirichletSchedulePrior_le_one {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀_nonneg : ∀ s, 0 ≤ π₀ s) (hπ₀_sum : ∑ s, π₀ s = 1) :
    ∑ τ ∈ admissibleSchedules s_max M, dirichletSchedulePrior hM π₀ τ ≤ 1 := by
  let φ : (Fin M → Fin (s_max + 1)) → Fin (s_max + 1) × (Fin (M - 1) → TransitionAction) :=
    fun τ ↦ (τ ⟨0, hM⟩, stepAction τ)
  let g : Fin (s_max + 1) × (Fin (M - 1) → TransitionAction) → ℝ :=
    fun p ↦
      π₀ p.1 *
        dirichletMultinomialWeight
          (seqActionCount p.2 .reset) (seqActionCount p.2 .grow) (seqActionCount p.2 .maintain)
  have hterm : ∀ τ ∈ admissibleSchedules s_max M, dirichletSchedulePrior hM π₀ τ = g (φ τ) := by
    intro τ _
    rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight]
    simp only [g, φ, seqActionCount, actionCount_def]
  have hinj : Set.InjOn φ (admissibleSchedules s_max M : Set (Fin M → Fin (s_max + 1))) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hφ
    have hpair := Prod.mk.inj hφ
    exact admissibleSchedule_eq_of_init_and_stepAction hM
      (mem_admissibleSchedules.mp hτ₁) (mem_admissibleSchedules.mp hτ₂) hpair.1 hpair.2
  calc
    ∑ τ ∈ admissibleSchedules s_max M, dirichletSchedulePrior hM π₀ τ
        = ∑ τ ∈ admissibleSchedules s_max M, g (φ τ) := Finset.sum_congr rfl hterm
    _ = ∑ p ∈ (admissibleSchedules s_max M).image φ, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p : Fin (s_max + 1) × (Fin (M - 1) → TransitionAction), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ ↦ mul_nonneg (hπ₀_nonneg p.1) (dirichletMultinomialWeight_pos _ _ _).le)
    _ = ∑ s : Fin (s_max + 1),
          ∑ a : Fin (M - 1) → TransitionAction,
            π₀ s *
              dirichletMultinomialWeight
                (seqActionCount a .reset) (seqActionCount a .grow) (seqActionCount a .maintain) :=
        Fintype.sum_prod_type g
    _ = ∑ s : Fin (s_max + 1),
          π₀ s *
            ∑ a : Fin (M - 1) → TransitionAction,
              dirichletMultinomialWeight
                (seqActionCount a .reset) (seqActionCount a .grow) (seqActionCount a .maintain) :=
        Finset.sum_congr rfl (fun s _ ↦ (Finset.mul_sum _ _ _).symm)
    _ = ∑ s : Fin (s_max + 1), π₀ s * 1 := by simp_rw [sum_dirichletMultinomialWeight_seq (M - 1)]
    _ = 1 := by simp [hπ₀_sum]

/-- When all frame losses are nonnegative and $\pi_0$ is a probability distribution over initial
states, the universal schedule mixture under the Dirichlet-multinomial prior is at most $1$. -/
theorem universalMixture_dirichletSchedulePrior_le_one {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀_nonneg : ∀ s, 0 ≤ π₀ s) (hπ₀_sum : ∑ s, π₀ s = 1)
    {β : ℝ} (hβ : 0 < β) {d : Fin M → Fin (s_max + 1) → ℝ}
    (hd : ∀ m s, 0 ≤ d m s) :
    universalMixture (dirichletSchedulePrior hM π₀) β d ≤ 1 := by
  rw [universalMixture_apply]
  have hle :
      ∑ τ ∈ admissibleSchedules s_max M,
        dirichletSchedulePrior hM π₀ τ * pathLikelihood β d τ ≤
      ∑ τ ∈ admissibleSchedules s_max M, dirichletSchedulePrior hM π₀ τ := by
    refine Finset.sum_le_sum (fun τ _ ↦ ?_)
    have hloss_nonneg : 0 ≤ cumulativeLoss d τ :=
      Finset.sum_nonneg (fun m _ ↦ hd m (τ m))
    have hlik_le : pathLikelihood β d τ ≤ 1 := by
      rw [pathLikelihood_apply]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hprior_nonneg := dirichletSchedulePrior_nonneg hM hπ₀_nonneg τ
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlik_le hprior_nonneg
  exact hle.trans (sum_dirichletSchedulePrior_le_one hM hπ₀_nonneg hπ₀_sum)

/-- When all frame losses are nonnegative and $\pi_0$ is a probability distribution over initial
states, the cumulative mix-loss under the Dirichlet-multinomial schedule prior is nonnegative. -/
theorem mixLoss_dirichletSchedulePrior_nonneg {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀_nonneg : ∀ s, 0 ≤ π₀ s) (hπ₀_sum : ∑ s, π₀ s = 1)
    {β : ℝ} (hβ : 0 < β) {d : Fin M → Fin (s_max + 1) → ℝ}
    (hd : ∀ m s, 0 ≤ d m s) :
    0 ≤ mixLoss (dirichletSchedulePrior hM π₀) β d := by
  have hmix_nonneg : 0 ≤ universalMixture (dirichletSchedulePrior hM π₀) β d := by
    rw [universalMixture_apply]
    exact Finset.sum_nonneg (fun τ _ ↦
      mul_nonneg (dirichletSchedulePrior_nonneg hM hπ₀_nonneg τ) (pathLikelihood_pos β d τ).le)
  have hmix_le : universalMixture (dirichletSchedulePrior hM π₀) β d ≤ 1 :=
    universalMixture_dirichletSchedulePrior_le_one hM hπ₀_nonneg hπ₀_sum hβ hd
  have hlog_nonpos : Real.log (universalMixture (dirichletSchedulePrior hM π₀) β d) ≤ 0 :=
    Real.log_nonpos hmix_nonneg hmix_le
  rw [mixLoss_apply]
  have hinv_nonneg : 0 ≤ β⁻¹ := (inv_pos.mpr hβ).le
  nlinarith

attribute [nolint defsWithUnderscore]
  cumulativeLoss pathLikelihood bestScheduleLoss hindsightOracleLikelihood universalMixture mixLoss
  ktResetProb ktGrowProb ktMaintainProb dirichletMultinomialWeight dirichletIntegral
  dirichletSchedulePrior minInitialPrior

end Papers.arxiv_2610_37795
