module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Cha, Seongchan Lee, Antonin Schrab,
   Ilmun Kim, "More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo
   Permutation Tests", arXiv:2605.03886 (v1), https://arxiv.org/abs/2605.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Monte Carlo Permutation Tests: Exact $p$-Values, Conditional Binomial Structure, and Power

Formalizes Section 2 (`\label{sec: setup}`), the automatic lower bound and degenerate boundary of
Section 3 (`\label{assumption: strict prob}`), and the randomized Monte Carlo permutation test of
Section 5 (`\label{sec: discussion}`) from:
Suman Cha, Seongchan Lee, Antonin Schrab, and Ilmun Kim,
*More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo Permutation Tests*
(`arXiv:2605.03886v1`).

## Main declarations

- `Papers.«arxiv-2605.03886».exactPValue`, `Papers.«arxiv-2605.03886».exactPValue_eq_sum_indicator`,
  `Papers.«arxiv-2605.03886».measureReal_exactPValue_le`: exact permutation $p$-value
  (`eq:p_exact`) and finite-sample super-uniformity under the null hypothesis.
- `Papers.«arxiv-2605.03886».mcUniformMeasure`, `Papers.«arxiv-2605.03886».exceedanceCount`,
  `Papers.«arxiv-2605.03886».mcPValue`, `Papers.«arxiv-2605.03886».mcPValue_eq_one_add_div`,
  `Papers.«arxiv-2605.03886».measureReal_prod_mcPValue_le`: Monte Carlo permutation $p$-value
  (`eq:p_mc`), exceedance count $R_B(\mathcal{X})$, positivity $(B + 1)^{-1} \le p_B(\mathcal{X})$,
  and finite-sample null validity.
- `Papers.«arxiv-2605.03886».exceedanceProbReal`, `Papers.«arxiv-2605.03886».exceedanceProb`,
  `Papers.«arxiv-2605.03886».exceedanceProbReal_eq_exactPValue`,
  `Papers.«arxiv-2605.03886».inv_card_le_exceedanceProb`,
  `Papers.«arxiv-2605.03886».exceedanceProb_pos`: single-draw conditional exceedance probability
  $q(\mathcal{X}) = \mathbb{P}(T(\mathcal{X}^\pi) \ge T(\mathcal{X}) \mid \mathcal{X})$
  (`eq:q_def`) and automatic lower bound $q(\mathcal{X}) \ge |\mathcal{G}|^{-1} > 0$.
- `Papers.«arxiv-2605.03886».hasLaw_exceedanceCount`,
  `Papers.«arxiv-2605.03886».criticalCount`,
  `Papers.«arxiv-2605.03886».mcPValue_le_iff_exceedanceCount_le`: conditional binomial law
  $R_B(\mathcal{X}) \mid \mathcal{X} \sim \mathrm{Binomial}(B, q(\mathcal{X}))$, integer critical
  count $k_B = \lfloor (B + 1)\alpha \rfloor - 1$, and equivalence of the rejection events
  $\{p_B(\mathcal{X}) \le \alpha\} = \{R_B(\mathcal{X}) \le k_B\}$ (`eq:rejection_event`).
- `Papers.«arxiv-2605.03886».condPower`, `Papers.«arxiv-2605.03886».condPower_eq_binomial`,
  `Papers.«arxiv-2605.03886».uncondPower`, `Papers.«arxiv-2605.03886».uncondPower_eq_prod_real`,
  `Papers.«arxiv-2605.03886».NonDegenerateExceedance`,
  `Papers.«arxiv-2605.03886».uncondPower_eq_zero_of_ae_eq_one`: conditional power
  $\phi_B(\mathcal{X})$, unconditional power $\mathrm{Pow}(B) = \mathbb{E}[\phi_B(\mathcal{X})]$,
  Assumption 1 (`assumption: strict prob`), and vanishing of $\mathrm{Pow}(B)$ in the degenerate
  regime $q(\mathcal{X}) = 1$ almost surely.
- `Papers.«arxiv-2605.03886».randomizedMcPValue`,
  `Papers.«arxiv-2605.03886».randomizedMcPValue_le_mcPValue`,
  `Papers.«arxiv-2605.03886».randomizedUncondPower`,
  `Papers.«arxiv-2605.03886».uncondPower_le_randomizedUncondPower`,
  `Papers.«arxiv-2605.03886».randomizedUncondPower_eq_of_isGroupInvariantLaw`: randomized Monte
  Carlo permutation $p$-value $p_B^{\mathrm{rand}}(\mathcal{X})$, exact null size $\alpha$, and
  power dominance over the non-randomized Monte Carlo test.

## Source correspondence

Source: `num_perm_v1.tex` (`arXiv:2605.03886v1`).

- `\label{sec: setup}`, `\label{eq:p_exact}`: `exactPValue`, `exactPValue_def`,
  `exactPValue_eq_sum_indicator`, `measureReal_exactPValue_le`.
- `\label{eq:p_mc}`: `mcUniformMeasure`, `exceedanceCount`, `mcPValue`,
  `mcPValue_eq_one_add_div`, `inv_succ_le_mcPValue`, `mcPValue_le_one`,
  `measureReal_prod_mcPValue_le`.
- `\label{eq:q_def}`: `exceedanceProbReal`, `exceedanceProb`,
  `exceedanceProbReal_eq_exactPValue`, `hasLaw_exceedanceCount`.
- `\label{eq:rejection_event}`: `criticalCount`, `mcPValue_le_iff_exceedanceCount_le`,
  `setOf_mcPValue_le_eq`, `condPower`, `condPower_eq_binomial`, `uncondPower`,
  `uncondPower_eq_prod_real`.
- `\label{assumption: strict prob}`: `NonDegenerateExceedance`, `inv_card_le_exceedanceProb`,
  `exceedanceProb_pos`, `mcPValue_eq_one_of_exceedanceProb_eq_one`,
  `condPower_eq_zero_of_exceedanceProb_eq_one`, `uncondPower_eq_zero_of_ae_eq_one`.
- `\label{sec: discussion}`: `mcTieCount`, `randomizedMcPValue`,
  `randomizedMcPValue_le_mcPValue`, `randomizedUncondPower`,
  `uncondPower_le_randomizedUncondPower`, `randomizedUncondPower_eq_of_isGroupInvariantLaw`.
-/

@[expose] public section

namespace Papers.arxiv_2605_03886

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Section 2.1: Exact permutation tests -/

section ExactPermutationTest

variable (G : Type*) [Fintype G] {𝒳 : Type*} [SMul G 𝒳]

/-- Exact permutation $p$-value
$p_{\mathrm{exact}}(\mathcal{X}) = \frac{1}{|\mathcal{G}|}
\sum_{\pi \in \mathcal{G}} \mathds{1}\{T(\mathcal{X}^\pi) \ge T(\mathcal{X})\}$
(`eq:p_exact`). -/
noncomputable def exactPValue (T : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ProbabilityTheory.randomizationPValue G T x

/-- Definitional equation for `exactPValue`. -/
theorem exactPValue_def (T : 𝒳 → ℝ) (x : 𝒳) :
    exactPValue G T x = ProbabilityTheory.randomizationPValue G T x := rfl

/-- Sum-of-indicators representation of the exact permutation $p$-value (`eq:p_exact`). -/
theorem exactPValue_eq_sum_indicator (T : 𝒳 → ℝ) (x : 𝒳) :
    exactPValue G T x =
      (by classical
          exact (Fintype.card G : ℝ)⁻¹ *
            ∑ π : G, if T x ≤ T (π • x) then (1 : ℝ) else 0) := by
  classical
  rw [exactPValue_def, ProbabilityTheory.randomizationPValue_def,
    ProbabilityTheory.orbitGeCount_def, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> simp

end ExactPermutationTest

section ExactPermutationGroup

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- The exact permutation $p$-value is bounded below by $|\mathcal{G}|^{-1}$. -/
theorem inv_card_le_exactPValue (T : 𝒳 → ℝ) (x : 𝒳) :
    (Fintype.card G : ℝ)⁻¹ ≤ exactPValue G T x :=
  ProbabilityTheory.inv_card_le_randomizationPValue G T x

/-- The exact permutation $p$-value is at most $1$. -/
theorem exactPValue_le_one (T : 𝒳 → ℝ) (x : 𝒳) : exactPValue G T x ≤ 1 :=
  ProbabilityTheory.randomizationPValue_le_one G T x

/-- The exact permutation $p$-value is nonnegative. -/
theorem exactPValue_nonneg (T : 𝒳 → ℝ) (x : 𝒳) : 0 ≤ exactPValue G T x :=
  ProbabilityTheory.randomizationPValue_nonneg G T x

/-- The exact permutation $p$-value is strictly positive because $\mathrm{id} \in \mathcal{G}$. -/
theorem exactPValue_pos (T : 𝒳 → ℝ) (x : 𝒳) : 0 < exactPValue G T x :=
  (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).trans_le (inv_card_le_exactPValue G T x)

/-- Super-uniformity of the exact permutation $p$-value under a $\mathcal{G}$-invariant null
distribution: $\mathbb{P}(p_{\mathrm{exact}}(\mathcal{X}) \le \alpha) \le \alpha$ for all
$\alpha \ge 0$. -/
theorem measureReal_exactPValue_le [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : ProbabilityTheory.IsGroupInvariantLaw G P)
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : 𝒳 | exactPValue G T x ≤ α} ≤ α :=
  ProbabilityTheory.measureReal_randomizationPValue_le G hP hT hα

end ExactPermutationGroup

/-! ### Section 2.2: Monte Carlo approximation and conditional exceedance probability -/

section MonteCarloDefs

/-- Product uniform probability measure $\mathrm{Unif}(\mathcal{G})^{\otimes B}$ modeling $B$
i.i.d. transformations drawn uniformly with replacement from $\mathcal{G}$. -/
noncomputable def mcUniformMeasure (G : Type*) [MeasurableSpace G] (B : ℕ) :
    Measure (Fin B → G) :=
  Measure.pi fun _ : Fin B ↦ ProbabilityTheory.uniformOn (Set.univ : Set G)

/-- Definitional equation for `mcUniformMeasure`. -/
theorem mcUniformMeasure_def (G : Type*) [MeasurableSpace G] (B : ℕ) :
    mcUniformMeasure G B =
      Measure.pi fun _ : Fin B ↦ ProbabilityTheory.uniformOn (Set.univ : Set G) := rfl

instance instIsProbabilityMeasureMcUniformMeasure (G : Type*) [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (B : ℕ) :
    IsProbabilityMeasure (mcUniformMeasure G B) := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set G)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [mcUniformMeasure_def]
  infer_instance

/-- Total number of Monte Carlo exceedances
$R_B(\mathcal{X}) = \sum_{i=1}^B \mathds{1}\{T(\mathcal{X}^{\pi_i}) \ge T(\mathcal{X})\}$ among
$B$ sampled transformations. -/
noncomputable def exceedanceCount {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin B ↦ T x ≤ T (π i • x)).card

/-- Definitional equation for `exceedanceCount`. -/
theorem exceedanceCount_def {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) :
    exceedanceCount T x π =
      (by classical exact (Finset.univ.filter fun i : Fin B ↦ T x ≤ T (π i • x)).card) := rfl

/-- Sum-of-indicators representation of the exceedance count $R_B(\mathcal{X})$. -/
theorem exceedanceCount_eq_sum_indicator {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) :
    exceedanceCount T x π =
      (by classical exact ∑ i : Fin B, if T x ≤ T (π i • x) then 1 else 0) := by
  classical
  rw [exceedanceCount_def, Finset.card_filter]

/-- The exceedance count $R_B(\mathcal{X})$ is at most $B$. -/
theorem exceedanceCount_le {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : exceedanceCount T x π ≤ B := by
  classical
  rw [exceedanceCount_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin B)) _

/-- Monte Carlo permutation $p$-value
$p_B(\mathcal{X}) = \frac{1 + \sum_{i=1}^B \mathds{1}\{T(\mathcal{X}^{\pi_i}) \ge T(\mathcal{X})\}}
{B + 1}$ (`eq:p_mc`). -/
noncomputable def mcPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : ℝ :=
  ProbabilityTheory.monteCarloPValue T x π

/-- Definitional equation for `mcPValue`. -/
theorem mcPValue_def {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) :
    mcPValue T x π = ProbabilityTheory.monteCarloPValue T x π := rfl

/-- Expression of $p_B(\mathcal{X})$ in terms of the exceedance count $R_B(\mathcal{X})$:
$p_B(\mathcal{X}) = (1 + R_B(\mathcal{X})) / (B + 1)$. -/
theorem mcPValue_eq_one_add_div {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) :
    mcPValue T x π = ((1 + exceedanceCount T x π : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := rfl

/-- The $+1$ adjustment ensures $(B + 1)^{-1} \le p_B(\mathcal{X})$. -/
theorem inv_succ_le_mcPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : (((B + 1 : ℕ) : ℝ))⁻¹ ≤ mcPValue T x π :=
  ProbabilityTheory.inv_succ_le_monteCarloPValue T x π

/-- The Monte Carlo $p$-value $p_B(\mathcal{X})$ is strictly positive (never zero). -/
theorem mcPValue_pos {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : 0 < mcPValue T x π :=
  (by positivity : (0 : ℝ) < (((B + 1 : ℕ) : ℝ))⁻¹).trans_le (inv_succ_le_mcPValue T x π)

/-- The Monte Carlo $p$-value $p_B(\mathcal{X})$ is at most $1$. -/
theorem mcPValue_le_one {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : mcPValue T x π ≤ 1 :=
  ProbabilityTheory.monteCarloPValue_le_one T x π

/-- Finite-sample validity of the $+1$-adjusted Monte Carlo permutation test under a
$\mathcal{G}$-invariant null distribution:
$\mathbb{P}(p_B(\mathcal{X}) \le \alpha) \le \alpha$ for all $\alpha \ge 0$. -/
theorem measureReal_prod_mcPValue_le {G 𝒳 : Type*} {B : ℕ} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : ProbabilityTheory.IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T)
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (mcUniformMeasure G B)).real
      {p : 𝒳 × (Fin B → G) | mcPValue T p.1 p.2 ≤ α} ≤ α :=
  ProbabilityTheory.measureReal_prod_monteCarloPValue_le hP hT hα

end MonteCarloDefs

/-! ### Conditional exceedance probability $q(\mathcal{X})$ and conditional binomial law -/

section ExceedanceProb

/-- Real-valued single-draw conditional exceedance probability
$q(\mathcal{X}) = \mathbb{P}_{\pi \sim \mathrm{Unif}(\mathcal{G})}(T(\mathcal{X}^\pi) \ge
T(\mathcal{X}) \mid \mathcal{X})$ (`eq:q_def`). -/
noncomputable def exceedanceProbReal (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (ProbabilityTheory.uniformOn (Set.univ : Set G)).real {π : G | T x ≤ T (π • x)}

/-- Definitional equation for `exceedanceProbReal`. -/
theorem exceedanceProbReal_def (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) :
    exceedanceProbReal G T x =
      (ProbabilityTheory.uniformOn (Set.univ : Set G)).real {π : G | T x ≤ T (π • x)} := rfl

/-- On any finite measurable group $\mathcal{G}$, the single-draw uniform exceedance probability
`exceedanceProbReal G T x` coincides with the exact permutation $p$-value `exactPValue G T x`. -/
theorem exceedanceProbReal_eq_exactPValue (G : Type*) [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [SMul G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) :
    exceedanceProbReal G T x = exactPValue G T x := by
  classical
  have hset : {π : G | T x ≤ T (π • x)} =
      ((Finset.univ.filter fun g : G ↦ T x ≤ T (g • x)) : Set G) := by
    ext π; simp
  rw [exceedanceProbReal_def, hset, measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset]
  simp [ENNReal.toReal_div, exactPValue_def, ProbabilityTheory.randomizationPValue_def,
    ProbabilityTheory.orbitGeCount_def]

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- Single-draw conditional exceedance probability $q(\mathcal{X}) \in [0, 1]$ bundled as an
element of `unitInterval` (`eq:q_def`). -/
noncomputable def exceedanceProb (T : 𝒳 → ℝ) (x : 𝒳) : unitInterval :=
  ⟨exactPValue G T x, exactPValue_nonneg G T x, exactPValue_le_one G T x⟩

/-- Coercion of `exceedanceProb G T x` to `ℝ` equals `exactPValue G T x`. -/
@[simp, grind =]
theorem coe_exceedanceProb (T : 𝒳 → ℝ) (x : 𝒳) :
    ((exceedanceProb G T x : unitInterval) : ℝ) = exactPValue G T x := rfl

/-- Coercion of `exceedanceProb G T x` to `ℝ` equals `exceedanceProbReal G T x`. -/
theorem coe_exceedanceProb_eq_exceedanceProbReal [MeasurableSpace G] [MeasurableSingletonClass G]
    (T : 𝒳 → ℝ) (x : 𝒳) :
    ((exceedanceProb G T x : unitInterval) : ℝ) = exceedanceProbReal G T x :=
  (exceedanceProbReal_eq_exactPValue G T x).symm

/-- Automatic lower bound $q(\mathcal{X}) \ge |\mathcal{G}|^{-1}$ holding because the group
$\mathcal{G}$ contains the identity transformation $\mathrm{id}$ for which
$T(\mathcal{X}^{\mathrm{id}}) = T(\mathcal{X})$. -/
theorem inv_card_le_exceedanceProb (T : 𝒳 → ℝ) (x : 𝒳) :
    (Fintype.card G : ℝ)⁻¹ ≤ (exceedanceProb G T x : ℝ) :=
  inv_card_le_exactPValue G T x

/-- Automatic strict positivity $q(\mathcal{X}) > 0$ for every dataset $\mathcal{X}$. -/
theorem exceedanceProb_pos (T : 𝒳 → ℝ) (x : 𝒳) :
    0 < (exceedanceProb G T x : ℝ) :=
  exactPValue_pos G T x

/-- Characterization of $q(\mathcal{X}) = 1$: all transformations $\pi \in \mathcal{G}$ produce
test statistics at least as large as $T(\mathcal{X})$. -/
theorem exceedanceProb_eq_one_iff (T : 𝒳 → ℝ) (x : 𝒳) :
    (exceedanceProb G T x : ℝ) = 1 ↔ ∀ π : G, T x ≤ T (π • x) := by
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [coe_exceedanceProb, exactPValue_def, ProbabilityTheory.randomizationPValue_def,
    div_eq_one_iff_eq hGpos.ne', Nat.cast_inj, ProbabilityTheory.orbitGeCount_def,
    ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

/-- Characterization of $q(\mathcal{X}) < 1$: there exists $\pi \in \mathcal{G}$ such that
$T(\pi \cdot \mathcal{X}) < T(\mathcal{X})$. -/
theorem exceedanceProb_lt_one_iff (T : 𝒳 → ℝ) (x : 𝒳) :
    (exceedanceProb G T x : ℝ) < 1 ↔ ∃ π : G, T (π • x) < T x := by
  rw [(unitInterval.le_one (exceedanceProb G T x)).lt_iff_ne, ne_eq, exceedanceProb_eq_one_iff]
  push Not
  rfl

/-- Measurability of `x ↦ (exceedanceProb G T x : ℝ)` for a measurable test statistic `T`. -/
theorem measurable_coe_exceedanceProb [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable fun x : 𝒳 ↦ (exceedanceProb G T x : ℝ) :=
  ProbabilityTheory.measurable_randomizationPValue G hT

/-- Measurability of `exceedanceProb G T` into `unitInterval` for a measurable test statistic
`T`. -/
theorem measurable_exceedanceProb [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable (exceedanceProb G T) :=
  (measurable_coe_exceedanceProb G hT).subtype_mk

end ExceedanceProb

section ConditionalBinomialLaw

variable (G : Type*) [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {𝒳 : Type*} [MulAction G 𝒳]

/-- For a fixed dataset $\mathcal{X}$, each Monte Carlo exceedance indicator
$\mathds{1}\{T(\mathcal{X}^{\pi_i}) \ge T(\mathcal{X})\}$ has law
$\mathrm{Bernoulli}(q(\mathcal{X}))$ under $\mathrm{Unif}(\mathcal{G})^{\otimes B}$. -/
theorem hasLaw_exceedanceIndicator {B : ℕ} (T : 𝒳 → ℝ) (x : 𝒳) (i : Fin B) :
    HasLaw (fun π : Fin B → G ↦ if T x ≤ T (π i • x) then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, exceedanceProb G T x) (mcUniformMeasure G B) := by
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set G)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have heval : HasLaw (fun π : Fin B → G ↦ π i)
      (ProbabilityTheory.uniformOn (Set.univ : Set G)) (mcUniformMeasure G B) :=
    (measurePreserving_eval
      (fun _ : Fin B ↦ ProbabilityTheory.uniformOn (Set.univ : Set G)) i).hasLaw
  let s : Set G := {g : G | T x ≤ T (g • x)}
  have hind0 := hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
    (P := ProbabilityTheory.uniformOn (Set.univ : Set G))
    (s := s) MeasurableSet.of_discrete.nullMeasurableSet
  have hprob : (⟨(ProbabilityTheory.uniformOn (Set.univ : Set G)).real s,
      by simp⟩ : unitInterval) = exceedanceProb G T x := by
    ext
    exact exceedanceProbReal_eq_exactPValue G T x
  rw [hprob] at hind0
  have hind : HasLaw (fun g : G ↦ if T x ≤ T (g • x) then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, exceedanceProb G T x)
      (ProbabilityTheory.uniformOn (Set.univ : Set G)) := by
    refine hind0.congr (Filter.Eventually.of_forall fun g ↦ ?_)
    by_cases hg : T x ≤ T (g • x) <;> simp [s, Set.indicator, hg]
  exact hind.comp heval

/-- For a fixed dataset $\mathcal{X}$, the Monte Carlo exceedance indicators
$\mathds{1}\{T(\mathcal{X}^{\pi_i}) \ge T(\mathcal{X})\}$ ($i \in \mathrm{Fin}\, B$) are mutually
independent under $\mathrm{Unif}(\mathcal{G})^{\otimes B}$. -/
theorem iIndepFun_exceedanceIndicator {H 𝒴 : Type*} [Group H] [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [MulAction H 𝒴] {B : ℕ} (T : 𝒴 → ℝ) (x : 𝒴) :
    iIndepFun (fun (i : Fin B) (π : Fin B → H) ↦ if T x ≤ T (π i • x) then (1 : ℕ) else 0)
      (mcUniformMeasure H B) := by
  have : Nonempty H := ⟨1⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set H)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  simpa [mcUniformMeasure_def, Function.comp_def] using
    (iIndepFun_pi (μ := fun _ : Fin B ↦ ProbabilityTheory.uniformOn (Set.univ : Set H))
      (fun _ ↦ aemeasurable_id)).comp
      (fun (_ : Fin B) (g : H) ↦ if T x ≤ T (g • x) then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete)

/-- **Conditional binomial law of the exceedance count**: for a fixed dataset $\mathcal{X}$,
$R_B(\mathcal{X}) = \sum_{i=1}^B \mathds{1}\{T(\mathcal{X}^{\pi_i}) \ge T(\mathcal{X})\}$ has law
$\mathrm{Binomial}(B, q(\mathcal{X}))$ under $\mathrm{Unif}(\mathcal{G})^{\otimes B}$. -/
theorem hasLaw_exceedanceCount {B : ℕ} (T : 𝒳 → ℝ) (x : 𝒳) :
    HasLaw (exceedanceCount T x) Bin(B, exceedanceProb G T x) (mcUniformMeasure G B) := by
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_exceedanceIndicator (H := G) (B := B) T x)
    (hasLaw_exceedanceIndicator G (B := B) T x)
  rw [Fintype.card_fin] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun π ↦ ?_)
  exact exceedanceCount_eq_sum_indicator T x π

end ConditionalBinomialLaw

/-! ### Critical count $k_B$, rejection event equivalence, and conditional/unconditional power -/

section CriticalCountAndPower

/-- Integer-valued critical count $k_B \coloneqq \lfloor (B + 1)\alpha \rfloor - 1 \in \mathbb{Z}$.
-/
noncomputable def criticalCount (α : ℝ) (B : ℕ) : ℤ :=
  ⌊((B + 1 : ℕ) : ℝ) * α⌋ - 1

/-- Definitional equation for `criticalCount`. -/
theorem criticalCount_def (α : ℝ) (B : ℕ) :
    criticalCount α B = ⌊((B + 1 : ℕ) : ℝ) * α⌋ - 1 := rfl

/-- Equivalence of the Monte Carlo rejection condition $p_B(\mathcal{X}) \le \alpha$ and the
integer critical-count threshold $R_B(\mathcal{X}) \le k_B$ (`eq:rejection_event`). -/
theorem mcPValue_le_iff_exceedanceCount_le {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) (α : ℝ) :
    mcPValue T x π ≤ α ↔ (exceedanceCount T x π : ℤ) ≤ criticalCount α B := by
  have hBpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  rw [mcPValue_eq_one_add_div, div_le_iff₀ hBpos, mul_comm α,
    show ((1 + exceedanceCount T x π : ℕ) : ℝ) = ((1 + (exceedanceCount T x π : ℤ) : ℤ) : ℝ) by
      push_cast; rfl,
    ← Int.le_floor, criticalCount_def]
  omega

/-- Set-level equality of the Monte Carlo rejection event
$\{p_B(\mathcal{X}) \le \alpha\} = \{R_B(\mathcal{X}) \le k_B\}$ (`eq:rejection_event`). -/
theorem setOf_mcPValue_le_eq {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (α : ℝ) :
    {π : Fin B → G | mcPValue T x π ≤ α} =
      {π : Fin B → G | (exceedanceCount T x π : ℤ) ≤ criticalCount α B} := by
  ext π
  exact mcPValue_le_iff_exceedanceCount_le T x π α

/-- Conditional rejection probability for a fixed dataset $\mathcal{X}$:
$\phi_B(\mathcal{X}) \coloneqq \mathbb{P}(p_B(\mathcal{X}) \le \alpha \mid \mathcal{X})$. -/
noncomputable def condPower (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) : ℝ :=
  (mcUniformMeasure G B).real {π : Fin B → G | mcPValue T x π ≤ α}

/-- Definitional equation for `condPower`. -/
theorem condPower_def (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) :
    condPower G T α B x = (mcUniformMeasure G B).real {π : Fin B → G | mcPValue T x π ≤ α} := rfl

/-- Expression of $\phi_B(\mathcal{X})$ via the exceedance count threshold
$\mathbb{P}(R_B(\mathcal{X}) \le k_B \mid \mathcal{X})$. -/
theorem condPower_eq_exceedanceCount_le (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) :
    condPower G T α B x =
      (mcUniformMeasure G B).real
        {π : Fin B → G | (exceedanceCount T x π : ℤ) ≤ criticalCount α B} := by
  rw [condPower_def, setOf_mcPValue_le_eq]

/-- Expression of $\phi_B(\mathcal{X})$ via the native binomial distribution
$\mathrm{Binomial}(B, q(\mathcal{X}))$ at cutoff $k_B$. -/
theorem condPower_eq_binomial (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MulAction G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) :
    condPower G T α B x =
      Bin(B, exceedanceProb G T x).real {r : ℕ | (r : ℤ) ≤ criticalCount α B} := by
  rw [condPower_eq_exceedanceCount_le,
    ← (hasLaw_exceedanceCount G T x).measureReal_eq
      (p := fun r : ℕ ↦ (r : ℤ) ≤ criticalCount α B) MeasurableSet.of_discrete]

/-- When $k_B < 0$, the conditional rejection probability $\phi_B(\mathcal{X})$ is zero. -/
theorem condPower_eq_zero_of_criticalCount_neg (G : Type*) [MeasurableSpace G] {𝒳 : Type*}
    [SMul G 𝒳] (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ} (hk : criticalCount α B < 0) (x : 𝒳) :
    condPower G T α B x = 0 := by
  rw [condPower_eq_exceedanceCount_le]
  have hempty : {π : Fin B → G | (exceedanceCount T x π : ℤ) ≤ criticalCount α B} = ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hk.trans_le (Nat.cast_nonneg _)
  rw [hempty, measureReal_empty]

/-- When $k_B \ge 0$, $\phi_B(\mathcal{X}) = \mathrm{Binomial}(B, q(\mathcal{X}))(\mathrm{Iic}\,
k_B.\mathrm{toNat})$. -/
theorem condPower_eq_binomial_Iic (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MulAction G 𝒳]
    (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ} (hk : 0 ≤ criticalCount α B) (x : 𝒳) :
    condPower G T α B x =
      Bin(B, exceedanceProb G T x).real (Set.Iic (criticalCount α B).toNat) := by
  rw [condPower_eq_binomial]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  omega

/-- Pascal recurrence for the binomial point mass at $r + 1$ as the number of trials increases
from $B$ to $B + 1$. -/
theorem binomial_real_succ_singleton_succ (B r : ℕ) (q : unitInterval) :
    Bin(B + 1, q).real {r + 1} =
      (1 - (q : ℝ)) * Bin(B, q).real {r + 1} + (q : ℝ) * Bin(B, q).real {r} := by
  rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
    Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  rcases lt_or_ge B (r + 1) with hlt | hle
  · have h1 : B.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · simp
      ring
    · have h3 : B.choose r = 0 := Nat.choose_eq_zero_of_lt hlt'
      simp [h1, h3]
  · have hsub : B - r = B - (r + 1) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    ring

/-- One-step plateau recursion for the binomial cumulative mass: adding a trial while holding the
cutoff $m$ fixed decreases $\mathbb{P}(\mathrm{Binomial}(B, q) \le m)$ by
$q \, \mathbb{P}(\mathrm{Binomial}(B, q) = m)$. -/
theorem binomial_real_succ_Iic (B m : ℕ) (q : unitInterval) :
    Bin(B + 1, q).real (Set.Iic m) =
      Bin(B, q).real (Set.Iic m) - (q : ℝ) * Bin(B, q).real {m} := by
  induction m with
  | zero =>
    have h0 : Set.Iic (0 : ℕ) = {0} := by ext r; simp
    rw [h0, binomial_real_zero, binomial_real_zero, pow_succ]
    ring
  | succ m ih =>
    have hsplit : Set.Iic (m + 1) = Set.Iic m ∪ {m + 1} := by
      ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
    have hdisj : Disjoint (Set.Iic m) ({m + 1} : Set ℕ) := by
      simp [Set.disjoint_singleton_right]
    rw [hsplit, measureReal_union hdisj MeasurableSet.of_discrete,
      measureReal_union hdisj MeasurableSet.of_discrete, ih,
      binomial_real_succ_singleton_succ]
    ring

/-- One-step jump recursion for the binomial cumulative mass: adding a trial and increasing the
cutoff from $m$ to $m + 1$ increases $\mathbb{P}(\mathrm{Binomial}(B, q) \le m)$ by
$(1 - q) \, \mathbb{P}(\mathrm{Binomial}(B, q) = m + 1)$. -/
theorem binomial_real_succ_Iic_succ (B m : ℕ) (q : unitInterval) :
    Bin(B + 1, q).real (Set.Iic (m + 1)) =
      Bin(B, q).real (Set.Iic m) + (1 - (q : ℝ)) * Bin(B, q).real {m + 1} := by
  have hsplit : Set.Iic (m + 1) = Set.Iic m ∪ {m + 1} := by
    ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint (Set.Iic m) ({m + 1} : Set ℕ) := by
    simp [Set.disjoint_singleton_right]
  rw [binomial_real_succ_Iic, hsplit, measureReal_union hdisj MeasurableSet.of_discrete]
  ring

/-- Conditional rejection probability $\phi_B(\mathcal{X})$ lies in $[0, 1]$. -/
theorem condPower_nonneg (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) :
    0 ≤ condPower G T α B x :=
  measureReal_nonneg

/-- Conditional rejection probability $\phi_B(\mathcal{X})$ is at most $1$. -/
theorem condPower_le_one (G : Type*) [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MulAction G 𝒳]
    (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) (x : 𝒳) :
    condPower G T α B x ≤ 1 := by
  have : Nonempty G := ⟨1⟩
  rw [condPower_def]
  exact measureReal_le_one

/-- Unconditional power $\mathrm{Pow}(B) \coloneqq \mathbb{E}[\phi_B(\mathcal{X})]$ under an
alternative data distribution $P$. -/
noncomputable def uncondPower (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [SMul G 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) : ℝ :=
  ∫ x, condPower G T α B x ∂P

/-- Definitional equation for `uncondPower`. -/
theorem uncondPower_def (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [SMul G 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) :
    uncondPower G P T α B = ∫ x, condPower G T α B x ∂P := rfl

/-- Measurability of the conditional power `x ↦ condPower G T α B x` for measurable `T`. -/
theorem measurable_condPower (G : Type*) [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] {T : 𝒳 → ℝ} (hT : Measurable T) (α : ℝ) (B : ℕ) :
    Measurable (condPower G T α B) := by
  have : Nonempty G := ⟨1⟩
  have hE : MeasurableSet {p : 𝒳 × (Fin B → G) | mcPValue T p.1 p.2 ≤ α} :=
    measurableSet_le (ProbabilityTheory.measurable_monteCarloPValue_uncurry hT) measurable_const
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- Integrability of `condPower G T α B` under any probability measure $P$ for measurable $T$. -/
theorem integrable_condPower (G : Type*) [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (α : ℝ) (B : ℕ) :
    Integrable (condPower G T α B) P := by
  refine Integrable.of_bound (measurable_condPower G hT α B).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (condPower_nonneg G T α B x)]
  exact condPower_le_one G T α B x

/-- Fubini identity equating the unconditional power $\mathrm{Pow}(B) = \mathbb{E}[\phi_B]$ to the
joint rejection probability under $P \otimes \mathrm{Unif}(\mathcal{G})^{\otimes B}$. -/
theorem uncondPower_eq_prod_real (G : Type*) [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] (P : Measure 𝒳)
    {T : 𝒳 → ℝ} (hT : Measurable T) (α : ℝ) (B : ℕ) :
    uncondPower G P T α B =
      (P.prod (mcUniformMeasure G B)).real
        {p : 𝒳 × (Fin B → G) | mcPValue T p.1 p.2 ≤ α} := by
  have : Nonempty G := ⟨1⟩
  let E : Set (𝒳 × (Fin B → G)) := {p | mcPValue T p.1 p.2 ≤ α}
  have hE : MeasurableSet E :=
    measurableSet_le (ProbabilityTheory.measurable_monteCarloPValue_uncurry hT) measurable_const
  rw [uncondPower_def, Measure.real, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top (mcUniformMeasure G B) _)]
  rfl

/-! ### Assumption 1 and the degenerate regime $q(\mathcal{X}) = 1$ almost surely -/

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- **Assumption 1 (`\label{assumption: strict prob}`)**: Non-degeneracy of the conditional
exceedance probability, $\mathbb{P}(q(\mathcal{X}) < 1) > 0$. -/
def NonDegenerateExceedance [MeasurableSpace 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) : Prop :=
  0 < P.real {x : 𝒳 | (exceedanceProb G T x : ℝ) < 1}

/-- Definitional equation for `NonDegenerateExceedance`. -/
theorem nonDegenerateExceedance_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) :
    NonDegenerateExceedance G P T = (0 < P.real {x : 𝒳 | (exceedanceProb G T x : ℝ) < 1}) := rfl

/-- Unfolding equivalence for `NonDegenerateExceedance`. -/
@[simp, grind =]
theorem nonDegenerateExceedance_iff [MeasurableSpace 𝒳] {P : Measure 𝒳} {T : 𝒳 → ℝ} :
    NonDegenerateExceedance G P T ↔ 0 < P.real {x : 𝒳 | (exceedanceProb G T x : ℝ) < 1} := Iff.rfl

/-- If $q(\mathcal{X}) = 1$, then every permutation produces a test statistic at least as large as
$T(\mathcal{X})$, so $R_B(\mathcal{X}) = B$ and $p_B(\mathcal{X}) = 1$ for all Monte Carlo draws
$\pi$. -/
theorem mcPValue_eq_one_of_exceedanceProb_eq_one {B : ℕ} {T : 𝒳 → ℝ} {x : 𝒳}
    (hq : (exceedanceProb G T x : ℝ) = 1) (π : Fin B → G) :
    mcPValue T x π = 1 := by
  classical
  have hall : ∀ g : G, T x ≤ T (g • x) := (exceedanceProb_eq_one_iff G T x).1 hq
  rw [mcPValue_eq_one_add_div, exceedanceCount_def,
    Finset.filter_true_of_mem (fun i _ ↦ hall (π i)), Finset.card_univ, Fintype.card_fin,
    add_comm 1 B, div_self (by positivity)]

/-- If $q(\mathcal{X}) = 1$ and $\alpha < 1$, the Monte Carlo test never rejects for dataset
$\mathcal{X}$: $\phi_B(\mathcal{X}) = 0$. -/
theorem condPower_eq_zero_of_exceedanceProb_eq_one [MeasurableSpace G] {B : ℕ} {T : 𝒳 → ℝ}
    {x : 𝒳} {α : ℝ} (hq : (exceedanceProb G T x : ℝ) = 1) (hα : α < 1) :
    condPower G T α B x = 0 := by
  rw [condPower_def]
  have hempty : {π : Fin B → G | mcPValue T x π ≤ α} = ∅ := by
    ext π
    simp [mcPValue_eq_one_of_exceedanceProb_eq_one G hq π, not_le.2 hα]
  rw [hempty, measureReal_empty]

/-- If $q(\mathcal{X}) = 1$ almost surely under $P$ (i.e., Assumption 1 fails) and $\alpha < 1$,
then the unconditional power $\mathrm{Pow}(B)$ is identically zero for every Monte Carlo budget
$B$. -/
theorem uncondPower_eq_zero_of_ae_eq_one [MeasurableSpace G] [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {T : 𝒳 → ℝ} {α : ℝ} (hα : α < 1)
    (hae : ∀ᵐ x ∂P, (exceedanceProb G T x : ℝ) = 1) (B : ℕ) :
    uncondPower G P T α B = 0 := by
  rw [uncondPower_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with x hx
  exact condPower_eq_zero_of_exceedanceProb_eq_one G hx hα

end CriticalCountAndPower

/-! ### Section 5: Randomized Monte Carlo permutation $p$-value -/

section RandomizedMonteCarlo

/-- Number of ties $\sum_{i=1}^B \mathds{1}\{T(\mathcal{X}^{\pi_i}) = T(\mathcal{X})\}$ among the
$B$ sampled permutations. -/
noncomputable def mcTieCount {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin B ↦ T (π i • x) = T x).card

/-- Definitional equation for `mcTieCount`. -/
theorem mcTieCount_def {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) :
    mcTieCount T x π =
      (by classical exact (Finset.univ.filter fun i : Fin B ↦ T (π i • x) = T x).card) := rfl

/-- Randomized Monte Carlo permutation $p$-value (Section 5):
$p_B^{\mathrm{rand}}(\mathcal{X}) = p_B(\mathcal{X}) -
U \frac{1 + \sum_{i=1}^B \mathds{1}\{T(\mathcal{X}^{\pi_i}) = T(\mathcal{X})\}}{B + 1}$. -/
noncomputable def randomizedMcPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) (u : ℝ) : ℝ :=
  mcPValue T x π - u * (((1 + mcTieCount T x π : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ))

/-- Definitional equation for `randomizedMcPValue`. -/
theorem randomizedMcPValue_def {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) (u : ℝ) :
    randomizedMcPValue T x π u =
      mcPValue T x π - u * (((1 + mcTieCount T x π : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) := rfl

/-- For any auxiliary uniform draw $u \ge 0$, the randomized Monte Carlo $p$-value is no larger
than the non-randomized Monte Carlo $p$-value:
$p_B^{\mathrm{rand}}(\mathcal{X}, \pi, u) \le p_B(\mathcal{X}, \pi)$. -/
theorem randomizedMcPValue_le_mcPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (π : Fin B → G) {u : ℝ} (hu : 0 ≤ u) :
    randomizedMcPValue T x π u ≤ mcPValue T x π := by
  rw [randomizedMcPValue_def, sub_le_self_iff]
  positivity

/-- Unconditional rejection probability of the randomized Monte Carlo permutation test under
$(P \otimes \mathrm{Unif}(\mathcal{G})^{\otimes B}) \otimes \mathrm{Uniform}(0, 1)$. -/
noncomputable def randomizedUncondPower (G : Type*) [MeasurableSpace G] {𝒳 : Type*}
    [MeasurableSpace 𝒳] [SMul G 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) : ℝ :=
  ((P.prod (mcUniformMeasure G B)).prod (TauCeti.Probability.uniformMeasure 0 1)).real
    {q : (𝒳 × (Fin B → G)) × ℝ | randomizedMcPValue T q.1.1 q.1.2 q.2 ≤ α}

/-- Definitional equation for `randomizedUncondPower`. -/
theorem randomizedUncondPower_def (G : Type*) [MeasurableSpace G] {𝒳 : Type*}
    [MeasurableSpace 𝒳] [SMul G 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) (B : ℕ) :
    randomizedUncondPower G P T α B =
      ((P.prod (mcUniformMeasure G B)).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : (𝒳 × (Fin B → G)) × ℝ | randomizedMcPValue T q.1.1 q.1.2 q.2 ≤ α} := rfl

/-- **Power dominance of the randomized Monte Carlo permutation test** (Section 5): under any
data distribution $P$, the power of the randomized Monte Carlo permutation test at level $\alpha$
is at least the power $\mathrm{Pow}(B)$ of the non-randomized test. -/
theorem uncondPower_le_randomizedUncondPower (G : Type*) [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (α : ℝ) (B : ℕ) :
    uncondPower G P T α B ≤ randomizedUncondPower G P T α B := by
  have : Nonempty G := ⟨1⟩
  let μ := P.prod (mcUniformMeasure G B)
  let U := TauCeti.Probability.uniformMeasure 0 1
  let E : Set (𝒳 × (Fin B → G)) := {p | mcPValue T p.1 p.2 ≤ α}
  have hU_nonneg : U (Set.Iio 0) = 0 := by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0
    rw [cdf_eq_real, ite_eq_left le_rfl] at hcdf
    have hsub : Set.Iio (0 : ℝ) ⊆ Set.Iic 0 := Set.Iio_subset_Iic_self
    have hIic0 : U (Set.Iic 0) = 0 :=
      (measureReal_eq_zero_iff (μ := U) (s := Set.Iic 0)).1 hcdf
    exact measure_mono_null hsub hIic0
  have hU_ge0 : U.real {u : ℝ | 0 ≤ u} = 1 := by
    have hcompl : {u : ℝ | 0 ≤ u} = (Set.Iio (0 : ℝ))ᶜ := by ext u; simp
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio,
      (measureReal_eq_zero_iff (μ := U)).2 hU_nonneg, sub_zero]
  rw [uncondPower_eq_prod_real G P hT α B, randomizedUncondPower_def]
  have hprod : μ.real E = (μ.prod U).real (E ×ˢ {u : ℝ | 0 ≤ u}) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hU_ge0, mul_one]
  rw [hprod]
  refine measureReal_mono fun q hq ↦ ?_
  exact (randomizedMcPValue_le_mcPValue T q.1.1 q.1.2 hq.2).trans hq.1

/-- Measurability of the randomized Monte Carlo permutation $p$-value in $(x, \pi, u)$. -/
theorem measurable_randomizedMcPValue_uncurry {G 𝒳 : Type*} {B : ℕ} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [SMul G 𝒳]
    [MeasurableConstSMul G 𝒳] {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable fun q : (𝒳 × (Fin B → G)) × ℝ ↦ randomizedMcPValue T q.1.1 q.1.2 q.2 := by
  have hmc : Measurable fun q : (𝒳 × (Fin B → G)) × ℝ ↦ mcPValue T q.1.1 q.1.2 :=
    (ProbabilityTheory.measurable_monteCarloPValue_uncurry hT).comp measurable_fst
  have htie : Measurable fun p : 𝒳 × (Fin B → G) ↦ mcTieCount T p.1 p.2 := by
    classical
    have heq : (fun p : 𝒳 × (Fin B → G) ↦ mcTieCount T p.1 p.2) =
        fun p ↦ ∑ i : Fin B, Set.indicator {p : 𝒳 × (Fin B → G) | T (p.2 i • p.1) = T p.1}
          (fun _ ↦ (1 : ℕ)) p := by
      ext p
      rw [mcTieCount_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : T (p.2 i • p.1) = T p.1 <;> simp [Set.indicator, h]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hs : MeasurableSet {p : 𝒳 × (Fin B → G) | T (p.2 i • p.1) = T p.1} :=
      measurableSet_eq_fun
        (measurable_from_prod_countable_left fun g : Fin B → G ↦
          hT.comp (measurable_const_smul (g i)))
        (hT.comp measurable_fst)
    exact measurable_const.indicator hs
  have htieR : Measurable fun q : (𝒳 × (Fin B → G)) × ℝ ↦
      (((1 + mcTieCount T q.1.1 q.1.2 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) :=
    ((measurable_from_top (f := fun k : ℕ ↦ ((1 + k : ℕ) : ℝ))).comp
      (htie.comp measurable_fst)).div_const _
  exact hmc.sub (measurable_snd.mul htieR)

private lemma uniformMeasure_zero_one_Ici_eq_Iic (c : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | c ≤ u} =
      (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | u ≤ 1 - c} := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have hsing : U {c} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hsub : ({c} ∩ Set.Ioc (0 : ℝ) 1) ⊆ {c} := Set.inter_subset_left
    have h0 : volume ({c} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (Real.volume_singleton)
    simp [h0]
  have hIio : U.real (Set.Iio c) = U.real (Set.Iic c) := by
    have hunion : Set.Iic c = Set.Iio c ∪ {c} := Set.Iio_union_right.symm
    have hdisj : Disjoint (Set.Iio c) ({c} : Set ℝ) := by simp [Set.disjoint_singleton_right]
    rw [hunion, measureReal_union hdisj (measurableSet_singleton c),
      (measureReal_eq_zero_iff (μ := U)).2 hsing, add_zero]
  have hcompl : {u : ℝ | c ≤ u} = (Set.Iio c)ᶜ := by ext u; simp
  have h1 : U.real {u : ℝ | c ≤ u} = 1 - cdf U c := by
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio, hIio, ← cdf_eq_real]
  have h2 : U.real {u : ℝ | u ≤ 1 - c} = cdf U (1 - c) := by
    rw [cdf_eq_real]; rfl
  rw [h1, h2, TauCeti.Probability.cdf_uniformMeasure zero_lt_one c,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 - c)]
  split_ifs <;> linarith

private def mcSwapEquivLocal {G : Type*} [Group G] {B : ℕ} (b₀ : Fin B) :
    (Fin B → G) ≃ (Fin B → G) where
  toFun g b := if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  invFun g b := if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  left_inv g := by
    ext b
    by_cases hb : b = b₀ <;> simp [hb]
  right_inv g := by
    ext b
    by_cases hb : b = b₀ <;> simp [hb]

private lemma pi_uniformOn_univ_eq_local (G : Type*) [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (B : ℕ) :
    mcUniformMeasure G B = ProbabilityTheory.uniformOn (Set.univ : Set (Fin B → G)) := by
  cases nonempty_fintype G
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set G)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine Measure.ext_of_singleton fun g ↦ ?_
  have hsing : ({g} : Set (Fin B → G)) = Set.univ.pi fun b ↦ {g b} := by
    ext f; simp [funext_iff]
  rw [mcUniformMeasure_def, hsing, Measure.pi_pi, ← hsing]
  simp only [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Finset.prod_const, Fintype.card_pi, Fintype.card_fin,
    Nat.cast_pow, ENNReal.inv_pow]

private lemma measurable_mcSwapLocal {G 𝒳 : Type*} {B : ℕ} [Group G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]
    (b₀ : Fin B) :
    Measurable fun p : 𝒳 × (Fin B → G) ↦ (p.2 b₀ • p.1, mcSwapEquivLocal b₀ p.2) :=
  Measurable.prodMk
    (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g b₀))
    ((Measurable.of_discrete (f := mcSwapEquivLocal b₀)).comp measurable_snd)

private lemma mc_swap_preserving_local {G 𝒳 : Type*} {B : ℕ} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : ProbabilityTheory.IsGroupInvariantLaw G P) (b₀ : Fin B) :
    (P.prod (mcUniformMeasure G B)).map
      (fun p : 𝒳 × (Fin B → G) ↦ (p.2 b₀ • p.1, mcSwapEquivLocal b₀ p.2)) =
      P.prod (mcUniformMeasure G B) := by
  have : Nonempty G := ⟨1⟩
  have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
  have hψ := measurable_mcSwapLocal (G := G) (𝒳 := 𝒳) b₀
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs), Measure.prod_apply_symm hs]
  have hmapQ : (mcUniformMeasure G B).map (mcSwapEquivLocal b₀) = mcUniformMeasure G B := by
    rw [pi_uniformOn_univ_eq_local, (mcSwapEquivLocal b₀).map_uniformOn_univ]
  conv_rhs => rw [← hmapQ]
  rw [lintegral_map (measurable_measure_prodMk_right hs) .of_discrete]
  refine lintegral_congr fun g ↦ ?_
  change P ((fun x : 𝒳 ↦ g b₀ • x) ⁻¹' ((fun x : 𝒳 ↦ (x, mcSwapEquivLocal b₀ g)) ⁻¹' s)) = _
  rw [measure_preimage_smul]

private lemma mcTuple_counts_eq {G 𝒳 : Type*} {B : ℕ} [Group G] [MulAction G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) (i : Fin (B + 1)) :
    let v : Fin (B + 1) → ℝ := Fin.cases (T x) (fun b ↦ T (g b • x))
    let p' : 𝒳 × (Fin B → G) :=
      Fin.cases (x, g) (fun b₀ ↦ (g b₀ • x, mcSwapEquivLocal b₀ g)) i
    (1 + exceedanceCount T p'.1 p'.2 =
      (by classical exact (Finset.univ.filter fun j : Fin (B + 1) ↦ v i ≤ v j).card)) ∧
    (1 + mcTieCount T p'.1 p'.2 =
      (by classical exact (Finset.univ.filter fun j : Fin (B + 1) ↦ v j = v i).card)) := by
  classical
  dsimp only
  let v : Fin (B + 1) → ℝ := Fin.cases (T x) (fun b ↦ T (g b • x))
  have hzero : ∀ (y : 𝒳) (h : Fin B → G),
      let w : Fin (B + 1) → ℝ := Fin.cases (T y) (fun b ↦ T (h b • y))
      (1 + exceedanceCount T y h = (Finset.univ.filter fun j : Fin (B + 1) ↦ w 0 ≤ w j).card) ∧
      (1 + mcTieCount T y h = (Finset.univ.filter fun j : Fin (B + 1) ↦ w j = w 0).card) := by
    intro y h w
    constructor
    · rw [exceedanceCount_def, Fin.univ_succ, Finset.filter_cons, ite_eq_left le_rfl,
        Finset.card_cons, add_comm 1]
      congr 1
      rw [Finset.filter_map, Finset.card_map]
      rfl
    · rw [mcTieCount_def, Fin.univ_succ, Finset.filter_cons, ite_eq_left rfl,
        Finset.card_cons, add_comm 1]
      congr 1
      rw [Finset.filter_map, Finset.card_map]
      rfl
  refine Fin.cases ?_ ?_ i
  · exact hzero x g
  · intro b₀
    let x' : 𝒳 := g b₀ • x
    let g' : Fin B → G := mcSwapEquivLocal b₀ g
    let w : Fin (B + 1) → ℝ := Fin.cases (T x') (fun b ↦ T (g' b • x'))
    let τ : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 b₀.succ
    have hcomp : ∀ j : Fin (B + 1), w j = v (τ j) := by
      refine Fin.cases ?_ ?_
      · simp [w, v, τ, x']
      · intro b
        by_cases hb : b = b₀
        · subst hb
          simp [w, v, τ, x', g', mcSwapEquivLocal, inv_smul_smul]
        · have hne : b.succ ≠ b₀.succ := fun h ↦ hb (Fin.succ_inj.1 h)
          simp [w, v, τ, x', g', mcSwapEquivLocal, hb, Equiv.swap_apply_of_ne_of_ne
            (Fin.succ_ne_zero b) hne, mul_smul, inv_smul_smul]
    have h0 : v b₀.succ = w 0 := by simpa [τ] using (hcomp 0).symm
    obtain ⟨hge, heq⟩ := hzero x' g'
    constructor
    · change 1 + exceedanceCount T x' g' = _
      rw [hge]
      refine Finset.card_bij (fun j _ ↦ τ j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ τ.injective h) (fun k hk ↦ ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        change w 0 ≤ w j at hj
        change v b₀.succ ≤ v (τ j)
        rwa [h0, ← hcomp j]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        change v b₀.succ ≤ v k at hk
        change w 0 ≤ w (τ.symm k)
        rwa [hcomp (τ.symm k), τ.apply_symm_apply, ← h0]
    · change 1 + mcTieCount T x' g' = _
      rw [heq]
      refine Finset.card_bij (fun j _ ↦ τ j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ τ.injective h) (fun k hk ↦ ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        change w j = w 0 at hj
        change v (τ j) = v b₀.succ
        rwa [h0, ← hcomp j]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        change v k = v b₀.succ at hk
        change w (τ.symm k) = w 0
        rwa [hcomp (τ.symm k), τ.apply_symm_apply, ← h0]

/-- **Exact null size of the randomized Monte Carlo permutation test** (Section 5,
Hemerik & Goeman 2018, Proposition 3): under any $\mathcal{G}$-invariant null distribution $P$ and
any nominal level $\alpha \in [0, 1]$, the randomized Monte Carlo permutation test rejects with
probability exactly $\alpha$. -/
theorem randomizedUncondPower_eq_of_isGroupInvariantLaw (G : Type*) [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : ProbabilityTheory.IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (B : ℕ) :
    randomizedUncondPower G P T α B = α := by
  classical
  have : Nonempty G := ⟨1⟩
  let μ := P.prod (mcUniformMeasure G B)
  let U := TauCeti.Probability.uniformMeasure 0 1
  let R : Set ((𝒳 × (Fin B → G)) × ℝ) := {q | randomizedMcPValue T q.1.1 q.1.2 q.2 ≤ α}
  have hR : MeasurableSet R :=
    measurableSet_le (measurable_randomizedMcPValue_uncurry hT) measurable_const
  let Φ : Fin (B + 1) → 𝒳 × (Fin B → G) → 𝒳 × (Fin B → G) :=
    Fin.cases id (fun b₀ p ↦ (p.2 b₀ • p.1, mcSwapEquivLocal b₀ p.2))
  have hΦ_meas : ∀ i : Fin (B + 1), Measurable (Φ i) :=
    Fin.cases measurable_id (fun b₀ ↦ measurable_mcSwapLocal (G := G) (𝒳 := 𝒳) b₀)
  have hΦ_pres : ∀ i : Fin (B + 1), μ.map (Φ i) = μ :=
    Fin.cases Measure.map_id (fun b₀ ↦ mc_swap_preserving_local hP b₀)
  have hterm : ∀ i : Fin (B + 1), randomizedUncondPower G P T α B =
      ∫ p, U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α} ∂μ := fun i ↦ by
    have hm : Measurable (Prod.map (Φ i) (id : ℝ → ℝ)) := (hΦ_meas i).prodMap measurable_id
    have hswap : (μ.prod U).map (Prod.map (Φ i) id) = μ.prod U := by
      rw [← Measure.map_prod_map μ U (hΦ_meas i) measurable_id, hΦ_pres i, Measure.map_id]
    rw [randomizedUncondPower_def, Measure.real, ← hswap, Measure.map_apply hm hR,
      Measure.prod_apply (hR.preimage hm),
      ← integral_toReal (measurable_measure_prodMk_left (hR.preimage hm)).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top U _)]
    rfl
  have hint : ∀ i : Fin (B + 1),
      Integrable (fun p ↦ U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α}) μ :=
    fun i ↦ by
      have hm : Measurable fun p ↦
          U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α} :=
        (measurable_measure_prodMk_left
          (hR.preimage ((hΦ_meas i).prodMap measurable_id))).ennreal_toReal
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hpt : ∀ p : 𝒳 × (Fin B → G),
      ∑ i : Fin (B + 1), U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α} =
        ((B + 1 : ℕ) : ℝ) * α := by
    intro p
    let H := Multiplicative (ZMod (B + 1))
    let e : Fin (B + 1) ≃ H := Multiplicative.ofAdd
    let v : Fin (B + 1) → ℝ := Fin.cases (T p.1) (fun b ↦ T (p.2 b • p.1))
    let f : H → ℝ := fun h ↦ v (e.symm h)
    have hcardH : Fintype.card H = B + 1 := by simp [H]
    have hBpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hsumH := ProbabilityTheory.sum_uniformMeasure_randomizedPValue_smul_le H f (1 : H) hα0 hα1
    rw [hcardH, inv_mul_eq_iff_eq_mul₀ hBpos.ne'] at hsumH
    rw [← hsumH]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hΦ_eq : Φ i p =
        Fin.cases (p.1, p.2) (fun b₀ ↦ (p.2 b₀ • p.1, mcSwapEquivLocal b₀ p.2)) i :=
      Fin.cases rfl (fun _ ↦ rfl) i
    obtain ⟨hge, heq⟩ := mcTuple_counts_eq T p.1 p.2 i
    have hge' : ProbabilityTheory.orbitGeCount H f (e i • (1 : H)) =
        1 + exceedanceCount T (Φ i p).1 (Φ i p).2 := by
      rw [ProbabilityTheory.orbitGeCount_smul, hΦ_eq, hge]
      refine Finset.card_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun j hj ↦ ⟨e j, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_eq_mul, mul_one, f,
          Equiv.symm_apply_apply] at hk ⊢
        exact hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_eq_mul, mul_one, f,
          Equiv.symm_apply_apply] at hj ⊢
        exact hj
    have heq' : ProbabilityTheory.orbitEqCount H f (e i • (1 : H)) =
        1 + mcTieCount T (Φ i p).1 (Φ i p).2 := by
      rw [ProbabilityTheory.orbitEqCount_smul, hΦ_eq, heq]
      refine Finset.card_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun j hj ↦ ⟨e j, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_eq_mul, mul_one, f,
          Equiv.symm_apply_apply] at hk ⊢
        exact hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_eq_mul, mul_one, f,
          Equiv.symm_apply_apply] at hj ⊢
        exact hj
    have hgt' : ProbabilityTheory.orbitGtCount H f (e i • (1 : H)) +
        (1 + mcTieCount T (Φ i p).1 (Φ i p).2) = 1 + exceedanceCount T (Φ i p).1 (Φ i p).2 := by
      rw [← hge', ← heq', ProbabilityTheory.orbitGeCount_eq_add]
    have htie_pos : (0 : ℝ) < ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) := by positivity
    set c : ℝ := (((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) -
        α * ((B + 1 : ℕ) : ℝ)) / ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ)
    have hset1 : {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α} = {u : ℝ | c ≤ u} := by
      ext u
      simp only [Set.mem_ofPred_eq, randomizedMcPValue_def, mcPValue_eq_one_add_div, c]
      rw [div_le_iff₀ htie_pos, sub_le_iff_le_add]
      have : (((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) ≤
          α + u * (((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) ↔
          ((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) ≤
            α * ((B + 1 : ℕ) : ℝ) + u * ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hBpos, add_mul, mul_div_assoc', div_mul_cancel₀ _ hBpos.ne']
      rw [this]
      constructor <;> intro h <;> linarith
    have hset2 : {u : ℝ | ProbabilityTheory.randomizedPValue H f (e i • (1 : H)) u ≤ α} =
        {u : ℝ | u ≤ 1 - c} := by
      ext u
      simp only [Set.mem_ofPred_eq, ProbabilityTheory.randomizedPValue_def, hcardH, heq']
      have hgtR : (ProbabilityTheory.orbitGtCount H f (e i • (1 : H)) : ℝ) =
          ((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) -
            ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) := by
        have hcast : (ProbabilityTheory.orbitGtCount H f (e i • (1 : H)) : ℝ) +
            ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) =
            ((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) := by exact_mod_cast hgt'
        linarith
      have hmul : u ≤ 1 - c ↔
          u * ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) ≤
            (1 - c) * ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) :=
        (mul_le_mul_iff_left₀ htie_pos).symm
      rw [div_le_iff₀ hBpos, hmul, sub_mul, one_mul,
        show c * ((1 + mcTieCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) =
          ((1 + exceedanceCount T (Φ i p).1 (Φ i p).2 : ℕ) : ℝ) - α * ((B + 1 : ℕ) : ℝ) from
          div_mul_cancel₀ _ htie_pos.ne', hgtR]
      constructor <;> intro h <;> linarith
    rw [hset1, hset2, uniformMeasure_zero_one_Ici_eq_Iic]
  have hBpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have hsum_lhs : ((B + 1 : ℕ) : ℝ) * randomizedUncondPower G P T α B =
      ∫ p, (∑ i : Fin (B + 1),
        U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α}) ∂μ := by
    rw [show ((B + 1 : ℕ) : ℝ) * randomizedUncondPower G P T α B =
          ∑ i : Fin (B + 1),
            ∫ p, U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α} ∂μ by
          simp [← hterm],
      ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hsum_rhs : ∫ p, (∑ i : Fin (B + 1),
      U.real {u : ℝ | randomizedMcPValue T (Φ i p).1 (Φ i p).2 u ≤ α}) ∂μ =
      ((B + 1 : ℕ) : ℝ) * α := by
    simp [hpt]
  exact mul_left_cancel₀ hBpos.ne' (hsum_lhs.trans hsum_rhs)

end RandomizedMonteCarlo

end Papers.arxiv_2605_03886
