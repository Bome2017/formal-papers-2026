module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.InfinitePi
public import Papers.arxiv_2606_04416.AsymptoticPower

import Mathlib.Probability.ProductMeasure

/-!
# Stochastic Matched-Pair Realization of Multivariate Sample-Splitting Sensitivity Analysis

Concrete stochastic i.i.d. bivariate (`K = 2`) Rosenbaum matched-pair model on `Measure.infinitePi`
instantiating Assumptions `(A1)` and `(A2)`, disjoint planning/analysis sample splitting
(`planPairs`, `analysisPairs`), Corollary 2, and Theorem 2(i)–(ii) from Section 4.3 and Appendix B
of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under
standard Lean axioms.

## Main declarations

- **Stochastic i.i.d. matched-pair measure** (`matchedPairBernoulli`, `matchedPairLaw`,
  `integral_eval_matchedPairLaw`): infinite product probability measure `Measure.infinitePi` of
  non-degenerate two-point bivariate matched pairs.
- **Per-pair Rosenbaum moments and subsample splits** (`pairMag`, `pairScore`, `pairScoreArray`,
  `worstCasePairMarginal`, `pairMean`, `pairVar`, `pairMean_and_pairVar_eq_rosenbaum_worstCase`,
  `popScorePair`, `popMeanPair`, `popVarPair`, `wholePairs`, `planPairs`, `analysisPairs`,
  `disjoint_planPairs_analysisPairs`): matched-pair score and exact Rosenbaum worst-case moments on
  `sensitivityPolyhedron` together with disjoint even/odd planning and analysis splits.
- **Instantiation of `(A1)`, `(A2)`, and Theorem 2 / Corollary 2**
  (`designSensitivityRegularity_matchedPair`, `sampleSensitivityRegularity_matchedPair`,
  `maxDesignSensitivity_matchedPair_eq`, `optimalDirections_matchedPair_eq`,
  `asymptoticPower_matchedPair_witness`): verifies $\widetilde{\Gamma}(w) = 3 w_0 + 6 w_1$,
  $\Gamma^\star = 6 \in (1, 8)$, $\mathcal{M} = \{\mathbf{e}_1\}$, planning maximizer consistency,
  and sharp $1$-vs-$0$ asymptotic power transitions for both whole-sample and split-sample tests.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (lines 476--503)
  and Appendix B (lines 1670--1970).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### 1. Non-Degenerate i.i.d. Matched-Pair Product Law and Rosenbaum Pair Moments -/

section MatchedPairModel

/-- Non-degenerate Bernoulli pair-type law `(1/4) δ_false + (3/4) δ_true` on `Bool`. -/
noncomputable def matchedPairBernoulli : Measure Bool :=
  ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac false +
    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac true

/-- `matchedPairBernoulli` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_matchedPairBernoulli :
    IsProbabilityMeasure matchedPairBernoulli where
  measure_univ := by
    simp only [matchedPairBernoulli, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Infinite i.i.d. product probability law `Measure.infinitePi` over countable matched pairs. -/
noncomputable def matchedPairLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ matchedPairBernoulli

/-- `matchedPairLaw` is a probability measure on `ℕ → Bool`. -/
instance isProbabilityMeasure_matchedPairLaw : IsProbabilityMeasure matchedPairLaw := by
  unfold matchedPairLaw
  infer_instance

private lemma integrable_matchedPairBernoulli (f : Bool → ℝ) :
    Integrable f matchedPairBernoulli :=
  ((integrable_dirac (a := false) (f := f) (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := true) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_matchedPairBernoulli (f : Bool → ℝ) :
    (∫ z, f z ∂matchedPairBernoulli) = (1 / 4 : ℝ) * f false + (3 / 4 : ℝ) * f true := by
  unfold matchedPairBernoulli
  rw [integral_add_measure
      ((integrable_dirac (a := false) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (a := true) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]

/-- Coordinate expectation formula under `matchedPairLaw`. -/
theorem integral_eval_matchedPairLaw (i : ℕ) (f : Bool → ℝ) :
    (∫ ω, f (ω i) ∂matchedPairLaw) = (1 / 4 : ℝ) * f false + (3 / 4 : ℝ) * f true := by
  have hmap : matchedPairLaw.map (fun ω : ℕ → Bool ↦ ω i) = matchedPairBernoulli :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ matchedPairBernoulli) i
  have hf_aem : AEStronglyMeasurable f matchedPairBernoulli :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← hmap] at hf_aem
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf_aem, hmap,
    integral_matchedPairBernoulli]

private lemma integrable_eval_matchedPairLaw (i : ℕ) (f : Bool → ℝ) :
    Integrable (fun ω : ℕ → Bool ↦ f (ω i)) matchedPairLaw := by
  have hmap : matchedPairLaw.map (fun ω : ℕ → Bool ↦ ω i) = matchedPairBernoulli :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ matchedPairBernoulli) i
  have hint : Integrable f (matchedPairLaw.map (fun ω : ℕ → Bool ↦ ω i)) :=
    hmap.symm ▸ integrable_matchedPairBernoulli f
  exact hint.comp_measurable (measurable_pi_apply i)

/-- Bivariate pair-difference magnitude vector $A(z) \in \mathbb{R}_+^2$: $(2, 4)$ when `z = true`
and $(2, 2)$ when `z = false`. -/
noncomputable def pairMag (z : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if z then WithLp.toLp 2 ![2, 4] else WithLp.toLp 2 ![2, 2]

/-- Realized pair score vector $T(z) \in \mathbb{R}_+^2$: $(2, 4)$ when the treated subject wins
(`z = true`) and $(0, 0)$ when the control subject wins (`z = false`). -/
noncomputable def pairScore (z : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if z then WithLp.toLp 2 ![2, 4] else 0

/-- Single-pair ($I = 1, n_0 = 2$) score array assigning `pairMag z` to the positive-outcome unit
`j = 0` and `0` to `j = 1`. -/
noncomputable def pairScoreArray (z : Bool) : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ j k ↦ if j = 0 then pairMag z k else 0

/-- Worst-case Rosenbaum assignment probabilities
$(\frac{\Gamma}{1 + \Gamma}, \frac{1}{1 + \Gamma})$ for a single matched pair ($I = 1, n_0 = 2$). -/
noncomputable def worstCasePairMarginal (Γ : ℝ) : Fin 1 → Fin 2 → ℝ :=
  fun _ j ↦ if j = 0 then Γ / (1 + Γ) else 1 / (1 + Γ)

/-- Per-pair Rosenbaum worst-case null mean $\frac{\Gamma}{1 + \Gamma} \langle w, A(z) \rangle$. -/
noncomputable def pairMean (w : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) (z : Bool) : ℝ :=
  (Γ / (1 + Γ)) * ⟪w, pairMag z⟫_ℝ

/-- Per-pair Rosenbaum worst-case null variance $\frac{\Gamma}{(1 + \Gamma)^2} \langle w, A(z)
\rangle^2$. -/
noncomputable def pairVar (w : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) (z : Bool) : ℝ :=
  (Γ / (1 + Γ) ^ 2) * ⟪w, pairMag z⟫_ℝ ^ 2

/-- Limiting population score $\theta(w) = \frac{3}{2} w_0 + 3 w_1$. -/
noncomputable def popScorePair (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 : ℝ) * w 0 + 3 * w 1

/-- Limiting population worst-case mean $\mu_\Gamma(w) = \frac{\Gamma}{1 + \Gamma}
(2 w_0 + \frac{7}{2} w_1)$. -/
noncomputable def popMeanPair (w : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) : ℝ :=
  (Γ / (1 + Γ)) * (2 * w 0 + (7 / 2 : ℝ) * w 1)

/-- Limiting population worst-case variance $\nu_\Gamma^2(w)$. -/
noncomputable def popVarPair (w : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) : ℝ :=
  (Γ / (1 + Γ) ^ 2) * ((1 / 4 : ℝ) * (2 * w 0 + 2 * w 1) ^ 2 +
    (3 / 4 : ℝ) * (2 * w 0 + 4 * w 1) ^ 2)

/-- Whole-sample finite index sets `{0, 1, ..., 2n + 1}`. -/
def wholePairs (n : ℕ) : Finset ℕ := Finset.range (2 * (n + 1))

/-- Planning subsample finite index sets `{0, 2, ..., 2n}` (even pairs). -/
def planPairs (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).map ⟨fun m ↦ 2 * m, fun a b h ↦ by dsimp at h; omega⟩

/-- Analysis subsample finite index sets `{1, 3, ..., 2n + 1}` (odd pairs). -/
def analysisPairs (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).map ⟨fun m ↦ 2 * m + 1, fun a b h ↦ by dsimp at h; omega⟩

/-- Planning and analysis pair index sets are disjoint for every `n`. -/
theorem disjoint_planPairs_analysisPairs (n : ℕ) :
    Disjoint (planPairs n) (analysisPairs n) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rcases Finset.mem_map.mp hk1 with ⟨a, _, ha⟩
  rcases Finset.mem_map.mp hk2 with ⟨b, _, hb⟩
  change 2 * a = k at ha
  change 2 * b + 1 = k at hb
  omega

private lemma inner_pairMag_false (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, pairMag false⟫_ℝ = 2 * w 0 + 2 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pairMag]

private lemma inner_pairMag_true (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, pairMag true⟫_ℝ = 2 * w 0 + 4 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pairMag]

private lemma inner_pairScore_false (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, pairScore false⟫_ℝ = 0 := by simp [pairScore]

private lemma inner_pairScore_true (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, pairScore true⟫_ℝ = 2 * w 0 + 4 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pairScore]

private lemma inner_pairMag_bounds {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ probSimplex 2)
    (z : Bool) : 2 ≤ ⟪w, pairMag z⟫_ℝ ∧ ⟪w, pairMag z⟫_ℝ ≤ 4 := by
  have hsum := (mem_probSimplex_iff.mp hw).2
  rw [Fin.sum_univ_two] at hsum
  have h0 := (mem_probSimplex_iff.mp hw).1 0
  have h1 := (mem_probSimplex_iff.mp hw).1 1
  cases z
  · rw [inner_pairMag_false]; exact ⟨by linarith, by linarith⟩
  · rw [inner_pairMag_true]; exact ⟨by linarith, by linarith⟩

private lemma norm_pairMag_le (z : Bool) : ‖pairMag z‖ ≤ 6 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  cases z
  · have hle : ‖pairMag false 0‖ ^ 2 + ‖pairMag false 1‖ ^ 2 ≤ 36 := by
      simp [pairMag]; norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle.trans (by norm_num)⟩
  · have hle : ‖pairMag true 0‖ ^ 2 + ‖pairMag true 1‖ ^ 2 ≤ 36 := by
      simp [pairMag]; norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle.trans (by norm_num)⟩

private lemma norm_pairScore_le (z : Bool) : ‖pairScore z‖ ≤ 6 := by
  cases z
  · simp [pairScore]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hle : ‖pairScore true 0‖ ^ 2 + ‖pairScore true 1‖ ^ 2 ≤ 36 := by
      simp [pairScore]; norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle.trans (by norm_num)⟩

/-- Exact identification of `pairMean` and `pairVar` with the Gastwirth–Krieger–Rosenbaum worst-case
null expectation and variance of `pairScoreArray z` over `sensitivityPolyhedron 1 (fun _ ↦ 2) Γ`:
for `1 ≤ Γ` and `w ∈ probSimplex 2`, `worstCasePairMarginal Γ` belongs to
`sensitivityPolyhedron 1 (fun _ ↦ 2) Γ`, attains the supremum of
`⟪w, nullMean (pairScoreArray z) ϱ⟫_ℝ` with value `pairMean w Γ z`, and has covariance quadratic
form `quadFormCov (pairScoreArray z) (worstCasePairMarginal Γ) w = pairVar w Γ z`. -/
theorem pairMean_and_pairVar_eq_rosenbaum_worstCase {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ probSimplex 2) {Γ : ℝ} (hΓ : 1 ≤ Γ) (z : Bool) :
    worstCasePairMarginal Γ ∈ sensitivityPolyhedron 1 (fun _ ↦ 2) Γ ∧
      ⟪w, nullMean (pairScoreArray z) (worstCasePairMarginal Γ)⟫_ℝ = pairMean w Γ z ∧
      sSup ((fun ϱ ↦ ⟪w, nullMean (pairScoreArray z) ϱ⟫_ℝ) ''
        sensitivityPolyhedron 1 (fun _ ↦ 2) Γ) = pairMean w Γ z ∧
      quadFormCov (pairScoreArray z) (worstCasePairMarginal Γ) w = pairVar w Γ z := by
  have hden : 0 < 1 + Γ := by linarith
  have hΓ_pos : 0 < Γ := by linarith
  have hmem : worstCasePairMarginal Γ ∈ sensitivityPolyhedron 1 (fun _ ↦ 2) Γ := by
    rw [mem_sensitivityPolyhedron_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      fun _ ↦ Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
    · rw [Fin.sum_univ_two]
      simp only [worstCasePairMarginal, ↓reduceIte, Fin.isValue, one_ne_zero]
      field_simp [hden.ne']
      ring
    · simp only [worstCasePairMarginal, ↓reduceIte]
      exact div_nonneg hΓ_pos.le hden.le
    · simp only [worstCasePairMarginal, one_ne_zero, ↓reduceIte]
      exact div_nonneg zero_le_one hden.le
    · simp only [worstCasePairMarginal, ↓reduceIte]
      exact le_mul_of_one_le_left (div_nonneg hΓ_pos.le hden.le) hΓ
    · simp only [worstCasePairMarginal, ↓reduceIte, one_ne_zero]
      rw [mul_one_div]
    · simp only [worstCasePairMarginal, ↓reduceIte, one_ne_zero]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hden.le
    · simp only [worstCasePairMarginal, one_ne_zero, ↓reduceIte]
      exact le_mul_of_one_le_left (div_nonneg zero_le_one hden.le) hΓ
  have hinner_mean : ∀ ϱ : Fin 1 → Fin 2 → ℝ,
      ⟪w, nullMean (pairScoreArray z) ϱ⟫_ℝ = ϱ 0 0 * ⟪w, pairMag z⟫_ℝ := fun ϱ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      nullMean_apply, nullMean_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [pairScoreArray, ↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, add_zero,
      star_trivial]
    ring
  have hval_star :
      ⟪w, nullMean (pairScoreArray z) (worstCasePairMarginal Γ)⟫_ℝ = pairMean w Γ z := by
    rw [hinner_mean, pairMean]
    simp [worstCasePairMarginal]
  have hsup : sSup ((fun ϱ ↦ ⟪w, nullMean (pairScoreArray z) ϱ⟫_ℝ) ''
      sensitivityPolyhedron 1 (fun _ ↦ 2) Γ) = pairMean w Γ z := by
    have hupper : ∀ y ∈ (fun ϱ ↦ ⟪w, nullMean (pairScoreArray z) ϱ⟫_ℝ) ''
        sensitivityPolyhedron 1 (fun _ ↦ 2) Γ, y ≤ pairMean w Γ z := by
      rintro _ ⟨ϱ, hϱ, rfl⟩
      dsimp only
      rw [hinner_mean, pairMean]
      have hsum0 : ϱ 0 0 + ϱ 0 1 = 1 := by
        have hs := hϱ.1 0; rw [Fin.sum_univ_two] at hs; exact hs
      have hrat : ϱ 0 0 ≤ Γ * ϱ 0 1 := hϱ.2.2 0 0 1
      have hϱ01 : ϱ 0 1 = 1 - ϱ 0 0 := by linarith
      rw [hϱ01] at hrat
      have hϱ0_le : ϱ 0 0 ≤ Γ / (1 + Γ) := by
        rw [le_div_iff₀ hden]
        calc ϱ 0 0 * (1 + Γ) = ϱ 0 0 + Γ * ϱ 0 0 := by ring
          _ ≤ Γ * (1 - ϱ 0 0) + Γ * ϱ 0 0 := by linarith
          _ = Γ := by ring
      have hmag_nn : 0 ≤ ⟪w, pairMag z⟫_ℝ := by linarith [(inner_pairMag_bounds hw z).1]
      exact mul_le_mul_of_nonneg_right hϱ0_le hmag_nn
    exact le_antisymm (csSup_le ⟨_, ⟨worstCasePairMarginal Γ, hmem, rfl⟩⟩ hupper)
      (hval_star ▸ le_csSup ⟨pairMean w Γ z, hupper⟩ ⟨worstCasePairMarginal Γ, hmem, rfl⟩)
  have hvar_star : quadFormCov (pairScoreArray z) (worstCasePairMarginal Γ) w = pairVar w Γ z := by
    rw [quadFormCov_eq_sum_variance, Fin.sum_univ_one, pairVar,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, worstCasePairMarginal, pairScoreArray, ↓reduceIte, Fin.isValue,
      one_ne_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), star_trivial]
    field_simp [hden.ne']
    ring
  exact ⟨hmem, hval_star, hsup, hvar_star⟩

/-- Verification of `DesignSensitivityRegularity` on `matchedPairLaw` for any nonempty diverging
subsample sequence `S : ℕ → Finset ℕ`. -/
theorem designSensitivityRegularity_matchedPair
    {S : ℕ → Finset ℕ} (hS_ne : ∀ n, (S n).Nonempty)
    (hS_card : Tendsto (fun n ↦ (S n).card) atTop atTop) :
    DesignSensitivityRegularity matchedPairLaw S 1 8
      (fun i ω ↦ pairScore (ω i))
      (fun i w Γ ω ↦ pairMean w Γ (ω i))
      (fun i w Γ ω ↦ pairVar w Γ (ω i))
      popScorePair popMeanPair popVarPair := by
  refine
    { hK := by decide
      hΓ_one := le_rfl
      hΓ_lt := by norm_num
      hS_ne := hS_ne
      hS_card := hS_card
      hθ_pt := fun w _ ↦ ?_
      hμ_pt := fun w _ Γ _ ↦ ?_
      hν_pt := fun w _ Γ _ ↦ ?_
      hgap_cont := ?_
      hgap_anti := fun w hw Γ₁ hΓ₁ Γ₂ hΓ₂ hlt ↦ ?_
      hgap_L := fun w hw ↦ ?_
      hgap_U := fun w hw ↦ ?_ }
  · have heq : ∀ n, detScoreAvg matchedPairLaw S (fun i ω ↦ pairScore (ω i)) n w =
        popScorePair w := fun n ↦ by
      rw [detScoreAvg_apply]
      have hterm : ∀ i ∈ S n, (∫ ω, ⟪w, pairScore (ω i)⟫_ℝ ∂matchedPairLaw) = popScorePair w := by
        intro i _
        rw [integral_eval_matchedPairLaw i (fun z ↦ ⟪w, pairScore z⟫_ℝ),
          inner_pairScore_false, inner_pairScore_true, popScorePair]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr (hS_ne n).card_pos).ne']
    simp_rw [heq]; exact tendsto_const_nhds
  · have heq : ∀ n, detWorstMean matchedPairLaw S (fun i u r ω ↦ pairMean u r (ω i)) n w Γ =
        popMeanPair w Γ := fun n ↦ by
      rw [detWorstMean_apply]
      have hterm : ∀ i ∈ S n, (∫ ω, pairMean w Γ (ω i) ∂matchedPairLaw) = popMeanPair w Γ := by
        intro i _
        rw [integral_eval_matchedPairLaw i (pairMean w Γ)]
        simp only [pairMean, inner_pairMag_false, inner_pairMag_true, popMeanPair]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr (hS_ne n).card_pos).ne']
    simp_rw [heq]; exact tendsto_const_nhds
  · have heq : ∀ n, detWorstVar matchedPairLaw S (fun i u r ω ↦ pairVar u r (ω i)) n w Γ =
        popVarPair w Γ := fun n ↦ by
      rw [detWorstVar_apply]
      have hterm : ∀ i ∈ S n, (∫ ω, pairVar w Γ (ω i) ∂matchedPairLaw) = popVarPair w Γ := by
        intro i _
        rw [integral_eval_matchedPairLaw i (pairVar w Γ)]
        simp only [pairVar, inner_pairMag_false, inner_pairMag_true, popVarPair]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr (hS_ne n).card_pos).ne']
    simp_rw [heq]; exact tendsto_const_nhds
  · have hw0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (EuclideanSpace.proj 0).continuous.comp continuous_fst
    have hw1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj 1).continuous.comp continuous_fst
    have hnum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 / (1 + p.2))
        (probSimplex 2 ×ˢ Set.Icc 1 8) :=
      continuousOn_snd.div ((continuousOn_const (c := (1 : ℝ))).add continuousOn_snd)
        fun p hp ↦ by dsimp; linarith [hp.2.1]
    exact (((continuous_const.mul hw0).add (continuous_const.mul hw1)).continuousOn.sub
      (hnum.mul (((continuous_const.mul hw0).add (continuous_const.mul hw1)).continuousOn)))
  · have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    have hpos_m : 0 < 2 * w 0 + (7 / 2 : ℝ) * w 1 := by
      linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]
    have hd1 : 0 < 1 + Γ₁ := by linarith [hΓ₁.1]
    have hd2 : 0 < 1 + Γ₂ := by linarith [hΓ₂.1]
    have hfrac : Γ₁ / (1 + Γ₁) < Γ₂ / (1 + Γ₂) := by
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    rw [popGap_apply, popGap_apply]
    dsimp [popScorePair, popMeanPair]
    nlinarith
  · have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    rw [popGap_apply]
    dsimp [popScorePair, popMeanPair]
    linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]
  · have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    rw [popGap_apply]
    dsimp [popScorePair, popMeanPair]
    linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]

private lemma strictAntiOn_sampleCriterion_matchedPair
    {S : ℕ → Finset ℕ} (hS_ne : ∀ n, (S n).Nonempty) (c_crit : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    ∀ w ∈ probSimplex 2, StrictAntiOn
      (sampleCriterion S 1 8 c_crit (fun i ω' ↦ pairScore (ω' i))
        (fun i u r ω' ↦ pairMean u r (ω' i)) (fun i u r ω' ↦ pairVar u r (ω' i)) n ω w)
      (Set.Icc 1 8) := by
  have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
  have hω_pos : ω ∈ posVarEvent S 1 8 (fun i u r ω' ↦ pairVar u r (ω' i)) n := by
    have hDne : (probSimplex 2 ×ˢ Set.Icc (1 : ℝ) 8).Nonempty :=
      (probSimplex_nonempty (by decide)).prod ⟨1, by norm_num⟩
    refine lt_of_lt_of_le (show (0 : ℝ) < 4 / 81 by norm_num) (le_csInf (hDne.image _) ?_)
    rintro _ ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
    dsimp only
    rw [sampleWorstVar_apply]
    have hlow : ∀ i ∈ S n, (4 / 81 : ℝ) ≤ pairVar u r (ω i) := fun i _ ↦ by
      have hb := (inner_pairMag_bounds hu (ω i)).1
      have hsq : (4 : ℝ) ≤ ⟪u, pairMag (ω i)⟫_ℝ ^ 2 := by nlinarith
      have h1r_sq : 0 < (1 + r) ^ 2 := sq_pos_of_pos (by linarith [hr.1])
      have hr_ge : (1 / 81 : ℝ) ≤ r / (1 + r) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) h1r_sq]
        nlinarith [hr.1, hr.2]
      dsimp [pairVar]
      nlinarith
    calc (4 / 81 : ℝ)
        = ((S n).card : ℝ)⁻¹ * ∑ _i ∈ S n, (4 / 81 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
      _ ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, pairVar u r (ω i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlow) (inv_nonneg.mpr hcard_pos.le)
  intro w hw r₁ hr₁ r₂ hr₂ hlt
  rw [sampleCriterion_of_mem_posVarEvent _ _ _ _ _ _ _ hω_pos,
    sampleCriterion_of_mem_posVarEvent _ _ _ _ _ _ _ hω_pos,
    sampleScoreAvg_apply]
  set T : ℝ := ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, pairScore (ω i)⟫_ℝ
  set A : ℝ := ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, pairMag (ω i)⟫_ℝ
  set Q : ℝ := ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, pairMag (ω i)⟫_ℝ ^ 2
  have hT_nonneg : 0 ≤ T := by
    refine mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    cases ω i
    · rw [inner_pairScore_false]
    · rw [inner_pairScore_true]
      linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]
  have hTA_nonneg : 0 ≤ A - T := by
    dsimp only [A, T]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    cases ω i
    · rw [inner_pairScore_false, sub_zero]
      linarith [(inner_pairMag_bounds hw false).1]
    · rw [inner_pairMag_true, inner_pairScore_true, sub_self]
  have hA_pos : 0 < A := by
    have hge : ∀ i ∈ S n, (2 : ℝ) ≤ ⟪w, pairMag (ω i)⟫_ℝ :=
      fun i _ ↦ (inner_pairMag_bounds hw (ω i)).1
    calc (0 : ℝ) < 2 := by norm_num
      _ = ((S n).card : ℝ)⁻¹ * ∑ _i ∈ S n, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
      _ ≤ A := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hge) (inv_nonneg.mpr hcard_pos.le)
  have hQ_pos : 0 < Q := by
    have hge : ∀ i ∈ S n, (4 : ℝ) ≤ ⟪w, pairMag (ω i)⟫_ℝ ^ 2 := fun i _ ↦ by
      have hb := (inner_pairMag_bounds hw (ω i)).1; nlinarith
    calc (0 : ℝ) < 4 := by norm_num
      _ = ((S n).card : ℝ)⁻¹ * ∑ _i ∈ S n, (4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
      _ ≤ Q := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hge) (inv_nonneg.mpr hcard_pos.le)
  have hmean_eq : ∀ r : ℝ,
      sampleWorstMean S (fun i u r' ω' ↦ pairMean u r' (ω' i)) n w r ω = (r / (1 + r)) * A := by
    intro r; simp only [sampleWorstMean_apply, pairMean, ← Finset.mul_sum, A]; ring
  have hvar_eq : ∀ r : ℝ,
      sampleWorstVar S (fun i u r' ω' ↦ pairVar u r' (ω' i)) n w r ω =
        (r / (1 + r) ^ 2) * Q := by
    intro r; simp only [sampleWorstVar_apply, pairVar, ← Finset.mul_sum, Q]; ring
  have hform : ∀ r ∈ Set.Icc (1 : ℝ) 8,
      (T - sampleWorstMean S (fun i u r' ω' ↦ pairMean u r' (ω' i)) n w r ω) /
        √(sampleWorstVar S (fun i u r' ω' ↦ pairVar u r' (ω' i)) n w r ω) =
      (T / √r - (A - T) * √r) / √Q := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have h1r_pos : 0 < 1 + r := by linarith [hr.1]
    have hsr : 0 < √r := Real.sqrt_pos.mpr hr_pos
    have hsQ : 0 < √Q := Real.sqrt_pos.mpr hQ_pos
    rw [hmean_eq r, hvar_eq r, Real.sqrt_mul (div_nonneg hr_pos.le (sq_nonneg _)),
      Real.sqrt_div hr_pos.le, Real.sqrt_sq h1r_pos.le]
    field_simp [h1r_pos.ne', hsr.ne', hsQ.ne']
    rw [Real.sq_sqrt hr_pos.le]
    ring
  rw [hform r₁ hr₁, hform r₂ hr₂]
  have hsr₁ : 0 < √r₁ := Real.sqrt_pos.mpr (by linarith [hr₁.1])
  have hs_lt : √r₁ < √r₂ := Real.sqrt_lt_sqrt (by linarith [hr₁.1]) hlt
  have hnum_lt : T / √r₂ - (A - T) * √r₂ < T / √r₁ - (A - T) * √r₁ := by
    rcases eq_or_lt_of_le hT_nonneg with hT0 | hT_pos
    · have hAT_pos : 0 < A - T := by linarith
      have h1 : T / √r₂ = 0 := by rw [← hT0, zero_div]
      have h2 : T / √r₁ = 0 := by rw [← hT0, zero_div]
      have hmul : (A - T) * √r₁ < (A - T) * √r₂ := mul_lt_mul_of_pos_left hs_lt hAT_pos
      linarith
    · have hdiv_lt : T / √r₂ < T / √r₁ := div_lt_div_of_pos_left hT_pos hsr₁ hs_lt
      have hmul_le : (A - T) * √r₁ ≤ (A - T) * √r₂ :=
        mul_le_mul_of_nonneg_left hs_lt.le hTA_nonneg
      linarith
  exact sub_lt_sub_right (div_lt_div_of_pos_right hnum_lt (Real.sqrt_pos.mpr hQ_pos)) _

/-- Verification of `SampleSensitivityRegularity` on `matchedPairLaw` for any nonempty subsample
sequence `S : ℕ → Finset ℕ` and critical value `c_crit`. -/
noncomputable def sampleSensitivityRegularity_matchedPair
    {S : ℕ → Finset ℕ} (hS_ne : ∀ n, (S n).Nonempty) (c_crit : ℝ) :
    SampleSensitivityRegularity matchedPairLaw S 1 8 c_crit
      (fun i (ω : ℕ → Bool) ↦ ω i)
      (fun _ ↦ pairScore) (fun _ ↦ pairMean) (fun _ ↦ pairVar) popVarPair := by
  have hden1 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      p ∈ probSimplex 2 ×ˢ Set.Icc (1 : ℝ) 8 → 1 + p.2 ≠ 0 :=
    fun p hp ↦ by linarith [hp.2.1]
  refine
    { hξ_meas := fun i ↦ measurable_pi_apply i
      hξ_indep := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ matchedPairBernoulli)
      hscore_meas := fun _ ↦ Measurable.of_discrete
      hmean_meas := fun _ _ _ ↦ Measurable.of_discrete
      hvar_meas := fun _ _ _ ↦ Measurable.of_discrete
      hmean_cont := fun _ z ↦
        (continuousOn_snd.div ((continuousOn_const (c := (1 : ℝ))).add continuousOn_snd)
          hden1).mul (continuous_fst.inner continuous_const).continuousOn
      hvar_cont := fun _ z ↦
        (continuousOn_snd.div (((continuousOn_const (c := (1 : ℝ))).add continuousOn_snd).pow 2)
          fun p hp ↦ pow_ne_zero 2 (hden1 p hp)).mul
          ((continuous_fst.inner continuous_const).pow 2).continuousOn
      δ := 1
      hδ_pos := zero_lt_one
      hδ_le_one := le_rfl
      hν_cont := ?_
      hν_pos := fun w hw Γ hΓ ↦ ?_
      hΨ_anti_prob := ?_
      M_μ := fun _ _ ↦ 4
      M_ν := fun _ _ ↦ 16
      L_μ := fun _ _ ↦ 6
      L_ν := fun _ _ ↦ 48
      hMμ_nonneg := fun _ _ ↦ by norm_num
      hMν_nonneg := fun _ _ ↦ by norm_num
      hLμ_nonneg := fun _ _ ↦ by norm_num
      hLν_nonneg := fun _ _ ↦ by norm_num
      hMμ_int := fun _ ↦ integrable_const _
      hMν_int := fun _ ↦ integrable_const _
      hLμ_int := fun _ ↦ integrable_const _
      hLν_int := fun _ ↦ integrable_const _
      hμ_bound := fun i ↦ ae_of_all _ fun ω w hw Γ hΓ ↦ ?_
      hν_bound := fun i ↦ ae_of_all _ fun ω w hw Γ hΓ ↦ ?_
      hμ_lip := fun i ↦ ae_of_all _ fun ω w hw Γ hΓ w' hw' Γ' hΓ' ↦ ?_
      hν_lip := fun i ↦ ae_of_all _ fun ω w hw Γ hΓ w' hw' Γ' hΓ' ↦ ?_
      hMμ_mom := ⟨(4 : ℝ) ^ (1 + (1 : ℝ)), fun n ↦ ?_⟩
      hMν_mom := ⟨(16 : ℝ) ^ (1 + (1 : ℝ)), fun n ↦ ?_⟩
      hLμ_mom := ⟨(6 : ℝ) ^ (1 + (1 : ℝ)), fun n ↦ ?_⟩
      hLν_mom := ⟨(48 : ℝ) ^ (1 + (1 : ℝ)), fun n ↦ ?_⟩
      hT_int := fun i ↦ integrable_eval_matchedPairLaw i fun z ↦ ‖pairScore z‖ ^ (1 + (1 : ℝ))
      hT_mom := ⟨36, fun n ↦ ?_⟩ }
  · have hw0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (EuclideanSpace.proj 0).continuous.comp continuous_fst
    have hw1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj 1).continuous.comp continuous_fst
    have hq_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (1 / 4 : ℝ) * (2 * p.1 0 + 2 * p.1 1) ^ 2 +
          (3 / 4 : ℝ) * (2 * p.1 0 + 4 * p.1 1) ^ 2 :=
      (continuous_const.mul (((continuous_const.mul hw0).add (continuous_const.mul hw1)).pow 2)).add
        (continuous_const.mul (((continuous_const.mul hw0).add (continuous_const.mul hw1)).pow 2))
    exact (continuousOn_snd.div (((continuousOn_const (c := (1 : ℝ))).add continuousOn_snd).pow 2)
      fun p hp ↦ pow_ne_zero 2 (hden1 p hp)).mul hq_cont.continuousOn
  · have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    have h0 := (mem_probSimplex_iff.mp hw).1 0; have h1 := (mem_probSimplex_iff.mp hw).1 1
    have hq_pos : 0 < (1 / 4 : ℝ) * (2 * w 0 + 2 * w 1) ^ 2 +
        (3 / 4 : ℝ) * (2 * w 0 + 4 * w 1) ^ 2 := by nlinarith
    have hr_pos : 0 < Γ / (1 + Γ) ^ 2 :=
      div_pos (by linarith [hΓ.1]) (sq_pos_of_pos (by linarith [hΓ.1]))
    exact mul_pos hr_pos hq_pos
  · have huniv_ev : ∀ n, {ω : ℕ → Bool | ∀ w ∈ probSimplex 2,
        StrictAntiOn (sampleCriterion S 1 8 c_crit
          (fun i ω' ↦ pairScore (ω' i))
          (fun i u r ω' ↦ pairMean u r (ω' i))
          (fun i u r ω' ↦ pairVar u r (ω' i)) n ω w) (Set.Icc 1 8)} = Set.univ :=
      fun n ↦ Set.eq_univ_of_forall (strictAntiOn_sampleCriterion_matchedPair hS_ne c_crit n)
    have h1 : ∀ n, matchedPairLaw.real {ω : ℕ → Bool | ∀ w ∈ probSimplex 2,
        StrictAntiOn (sampleCriterion S 1 8 c_crit
          (fun i ω' ↦ pairScore (ω' i))
          (fun i u r ω' ↦ pairMean u r (ω' i))
          (fun i u r ω' ↦ pairVar u r (ω' i)) n ω w) (Set.Icc 1 8)} = 1 :=
      fun n ↦ by rw [huniv_ev n, probReal_univ]
    simp_rw [h1]; exact tendsto_const_nhds
  · obtain ⟨hb0, hb1⟩ := inner_pairMag_bounds hw (ω i)
    have hr_le : Γ / (1 + Γ) ≤ 1 := (div_le_one (by linarith [hΓ.1])).mpr (by linarith)
    have hr_nn : 0 ≤ Γ / (1 + Γ) := div_nonneg (by linarith [hΓ.1]) (by linarith [hΓ.1])
    dsimp [pairMean]
    rw [abs_of_nonneg (mul_nonneg hr_nn (by linarith))]
    nlinarith
  · obtain ⟨hb0, hb1⟩ := inner_pairMag_bounds hw (ω i)
    have h1Γ_sq : 0 < (1 + Γ) ^ 2 := sq_pos_of_pos (by linarith [hΓ.1])
    have hr_le : Γ / (1 + Γ) ^ 2 ≤ 1 := (div_le_one h1Γ_sq).mpr (by nlinarith [hΓ.1])
    have hr_nn : 0 ≤ Γ / (1 + Γ) ^ 2 := div_nonneg (by linarith [hΓ.1]) h1Γ_sq.le
    dsimp [pairVar]
    rw [abs_of_nonneg (mul_nonneg hr_nn (sq_nonneg _))]
    nlinarith
  · obtain ⟨hb0', hb1⟩ := inner_pairMag_bounds hw' (ω i)
    have hr_le : |Γ / (1 + Γ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hΓ.1]) (by linarith [hΓ.1]))]
      exact (div_le_one (by linarith [hΓ.1])).mpr (by linarith)
    have hs_diff : |⟪w, pairMag (ω i)⟫_ℝ - ⟪w', pairMag (ω i)⟫_ℝ| ≤ 6 * ‖w - w'‖ := by
      rw [← inner_sub_left]
      calc |⟪w - w', pairMag (ω i)⟫_ℝ|
          ≤ ‖w - w'‖ * ‖pairMag (ω i)‖ := abs_real_inner_le_norm (w - w') (pairMag (ω i))
        _ ≤ ‖w - w'‖ * 6 := mul_le_mul_of_nonneg_left (norm_pairMag_le (ω i)) (norm_nonneg _)
        _ = 6 * ‖w - w'‖ := mul_comm _ _
    have hr_diff : |Γ / (1 + Γ) - Γ' / (1 + Γ')| ≤ |Γ - Γ'| := by
      have hd1 : 0 < 1 + Γ := by linarith [hΓ.1]
      have hd2 : 0 < 1 + Γ' := by linarith [hΓ'.1]
      have heq : Γ / (1 + Γ) - Γ' / (1 + Γ') = (Γ - Γ') / ((1 + Γ) * (1 + Γ')) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hd1 hd2)]
      exact div_le_self (abs_nonneg _) (by nlinarith [hΓ.1, hΓ'.1])
    have hsplit : pairMean w Γ (ω i) - pairMean w' Γ' (ω i) =
        (Γ / (1 + Γ)) * (⟪w, pairMag (ω i)⟫_ℝ - ⟪w', pairMag (ω i)⟫_ℝ) +
          ⟪w', pairMag (ω i)⟫_ℝ * (Γ / (1 + Γ) - Γ' / (1 + Γ')) := by
      dsimp [pairMean]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hmag_abs : |⟪w', pairMag (ω i)⟫_ℝ| = ⟪w', pairMag (ω i)⟫_ℝ :=
      abs_of_nonneg (by linarith)
    rw [abs_mul, abs_mul, hmag_abs]
    have h1 : |Γ / (1 + Γ)| * |⟪w, pairMag (ω i)⟫_ℝ - ⟪w', pairMag (ω i)⟫_ℝ| ≤ 6 * ‖w - w'‖ :=
      (mul_le_mul hr_le hs_diff (abs_nonneg _) zero_le_one).trans (by linarith)
    have h2 : ⟪w', pairMag (ω i)⟫_ℝ * |Γ / (1 + Γ) - Γ' / (1 + Γ')| ≤ 4 * |Γ - Γ'| :=
      mul_le_mul hb1 hr_diff (abs_nonneg _) (by linarith)
    linarith [norm_nonneg (w - w'), abs_nonneg (Γ - Γ')]
  · obtain ⟨hs0, hs1⟩ := inner_pairMag_bounds hw (ω i)
    obtain ⟨hs0', hs1'⟩ := inner_pairMag_bounds hw' (ω i)
    have h1Γ_sq : 0 < (1 + Γ) ^ 2 := sq_pos_of_pos (by linarith [hΓ.1])
    have hr_le : |Γ / (1 + Γ) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hΓ.1]) h1Γ_sq.le)]
      exact (div_le_one h1Γ_sq).mpr (by nlinarith [hΓ.1])
    have hsq_diff : |⟪w, pairMag (ω i)⟫_ℝ ^ 2 - ⟪w', pairMag (ω i)⟫_ℝ ^ 2| ≤ 48 * ‖w - w'‖ := by
      have hfac : ⟪w, pairMag (ω i)⟫_ℝ ^ 2 - ⟪w', pairMag (ω i)⟫_ℝ ^ 2 =
          (⟪w, pairMag (ω i)⟫_ℝ + ⟪w', pairMag (ω i)⟫_ℝ) * ⟪w - w', pairMag (ω i)⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hsum_abs : |⟪w, pairMag (ω i)⟫_ℝ + ⟪w', pairMag (ω i)⟫_ℝ| =
          ⟪w, pairMag (ω i)⟫_ℝ + ⟪w', pairMag (ω i)⟫_ℝ := abs_of_nonneg (by linarith)
      rw [hfac, abs_mul, hsum_abs]
      have hsum_le : ⟪w, pairMag (ω i)⟫_ℝ + ⟪w', pairMag (ω i)⟫_ℝ ≤ 8 := by linarith
      have hin_le : |⟪w - w', pairMag (ω i)⟫_ℝ| ≤ 6 * ‖w - w'‖ := by
        calc |⟪w - w', pairMag (ω i)⟫_ℝ|
            ≤ ‖w - w'‖ * ‖pairMag (ω i)‖ := abs_real_inner_le_norm (w - w') (pairMag (ω i))
          _ ≤ ‖w - w'‖ * 6 := mul_le_mul_of_nonneg_left (norm_pairMag_le (ω i)) (norm_nonneg _)
          _ = 6 * ‖w - w'‖ := mul_comm _ _
      calc (⟪w, pairMag (ω i)⟫_ℝ + ⟪w', pairMag (ω i)⟫_ℝ) * |⟪w - w', pairMag (ω i)⟫_ℝ|
          ≤ 8 * (6 * ‖w - w'‖) := mul_le_mul hsum_le hin_le (abs_nonneg _) (by norm_num)
        _ = 48 * ‖w - w'‖ := by ring
    have hr_diff : |Γ / (1 + Γ) ^ 2 - Γ' / (1 + Γ') ^ 2| ≤ |Γ - Γ'| := by
      have h1Γ : 0 < 1 + Γ := by linarith [hΓ.1]
      have h1Γ' : 0 < 1 + Γ' := by linarith [hΓ'.1]
      have hd1 : 0 < (1 + Γ) ^ 2 := sq_pos_of_pos h1Γ
      have hd2 : 0 < (1 + Γ') ^ 2 := sq_pos_of_pos h1Γ'
      have heq : Γ / (1 + Γ) ^ 2 - Γ' / (1 + Γ') ^ 2 =
          (Γ - Γ') * (1 - Γ * Γ') / ((1 + Γ) ^ 2 * (1 + Γ') ^ 2) := by
        field_simp [h1Γ.ne', h1Γ'.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hd1 hd2)]
      have hnum_le : |1 - Γ * Γ'| ≤ (1 + Γ) ^ 2 * (1 + Γ') ^ 2 := by
        rw [abs_of_nonpos (by nlinarith [hΓ.1, hΓ'.1])]
        have hprod1 : Γ * Γ' - 1 ≤ (1 + Γ) * (1 + Γ') := by nlinarith [hΓ.1, hΓ'.1]
        have hprod2 : 1 ≤ (1 + Γ) * (1 + Γ') := by nlinarith [hΓ.1, hΓ'.1]
        have hsq_ge : (1 + Γ) * (1 + Γ') ≤ ((1 + Γ) * (1 + Γ')) ^ 2 := by nlinarith
        calc -(1 - Γ * Γ') = Γ * Γ' - 1 := by ring
          _ ≤ ((1 + Γ) * (1 + Γ')) ^ 2 := hprod1.trans hsq_ge
          _ = (1 + Γ) ^ 2 * (1 + Γ') ^ 2 := by ring
      calc |Γ - Γ'| * |1 - Γ * Γ'| / ((1 + Γ) ^ 2 * (1 + Γ') ^ 2)
          ≤ |Γ - Γ'| * ((1 + Γ) ^ 2 * (1 + Γ') ^ 2) / ((1 + Γ) ^ 2 * (1 + Γ') ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)) (mul_pos hd1 hd2).le
        _ = |Γ - Γ'| := mul_div_cancel_right₀ _ (mul_pos hd1 hd2).ne'
    have hsplit : pairVar w Γ (ω i) - pairVar w' Γ' (ω i) =
        (Γ / (1 + Γ) ^ 2) * (⟪w, pairMag (ω i)⟫_ℝ ^ 2 - ⟪w', pairMag (ω i)⟫_ℝ ^ 2) +
          ⟪w', pairMag (ω i)⟫_ℝ ^ 2 * (Γ / (1 + Γ) ^ 2 - Γ' / (1 + Γ') ^ 2) := by
      dsimp [pairVar]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hsq_abs : |⟪w', pairMag (ω i)⟫_ℝ ^ 2| = ⟪w', pairMag (ω i)⟫_ℝ ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, abs_mul, hsq_abs]
    have h1 : |Γ / (1 + Γ) ^ 2| * |⟪w, pairMag (ω i)⟫_ℝ ^ 2 - ⟪w', pairMag (ω i)⟫_ℝ ^ 2| ≤
        48 * ‖w - w'‖ :=
      (mul_le_mul hr_le hsq_diff (abs_nonneg _) zero_le_one).trans (by linarith)
    have h2 : ⟪w', pairMag (ω i)⟫_ℝ ^ 2 * |Γ / (1 + Γ) ^ 2 - Γ' / (1 + Γ') ^ 2| ≤
        16 * |Γ - Γ'| :=
      mul_le_mul (by nlinarith) hr_diff (abs_nonneg _) (by norm_num)
    linarith [norm_nonneg (w - w'), abs_nonneg (Γ - Γ')]
  · have hne : ((S n).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hS_ne n).card_pos).ne'
    simp [integral_const, probReal_univ, inv_mul_cancel_left₀ hne]
  · have hne : ((S n).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hS_ne n).card_pos).ne'
    simp [integral_const, probReal_univ, inv_mul_cancel_left₀ hne]
  · have hne : ((S n).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hS_ne n).card_pos).ne'
    simp [integral_const, probReal_univ, inv_mul_cancel_left₀ hne]
  · have hne : ((S n).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hS_ne n).card_pos).ne'
    simp [integral_const, probReal_univ, inv_mul_cancel_left₀ hne]
  · have hcard : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
    have hterm : ∀ i ∈ S n, (∫ ω, ‖pairScore (ω i)‖ ^ (1 + (1 : ℝ)) ∂matchedPairLaw) ≤ 36 := by
      intro i _
      rw [integral_eval_matchedPairLaw i fun z ↦ ‖pairScore z‖ ^ (1 + (1 : ℝ))]
      have hf : ‖pairScore false‖ ^ (1 + (1 : ℝ)) ≤ 36 := by
        norm_num [pairScore]
      have ht : ‖pairScore true‖ ^ (1 + (1 : ℝ)) ≤ 36 := by
        rw [(by norm_num : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ)), Real.rpow_natCast]
        have hn := norm_pairScore_le true
        have hnn := norm_nonneg (pairScore true)
        nlinarith
      calc (1 / 4 : ℝ) * ‖pairScore false‖ ^ (1 + (1 : ℝ)) +
            (3 / 4 : ℝ) * ‖pairScore true‖ ^ (1 + (1 : ℝ))
          ≤ (1 / 4 : ℝ) * 36 + (3 / 4 : ℝ) * 36 :=
            add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
              (mul_le_mul_of_nonneg_left ht (by norm_num))
        _ = 36 := by norm_num
    calc ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖pairScore (ω i)‖ ^ (1 + (1 : ℝ)) ∂matchedPairLaw
        ≤ ((S n).card : ℝ)⁻¹ * ∑ _i ∈ S n, (36 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hcard.le)
      _ = 36 := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

private lemma tendsto_wholePairs_card :
    Tendsto (fun n ↦ (wholePairs n).card) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  exact (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left 2 hab)
    fun b ↦ ⟨b, by omega⟩).comp h1 |>.congr fun n ↦ by simp [wholePairs]

/-- Closed-form population design sensitivity $\widetilde{\Gamma}(w) = 3 w_0 + 6 w_1$ on
`probSimplex 2` for the stochastic matched-pair model. -/
theorem popDesignSensitivity_matchedPair_eq {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ probSimplex 2) :
    popDesignSensitivity popScorePair popMeanPair 1 8 w = 3 * w 0 + 6 * w 1 := by
  have hA1 := designSensitivityRegularity_matchedPair (S := wholePairs)
    (fun n ↦ ⟨0, Finset.mem_range.mpr (by omega)⟩) tendsto_wholePairs_card
  have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
  have h0 := (mem_probSimplex_iff.mp hw).1 0; have h1 := (mem_probSimplex_iff.mp hw).1 1
  refine popDesignSensitivity_eq_of_eq_zero (hA1.hgap_anti w hw) ⟨by linarith, by linarith⟩ ?_
  rw [popGap_apply]
  dsimp [popScorePair, popMeanPair]
  have hd : 1 + (3 * w 0 + 6 * w 1) ≠ 0 := by linarith
  have hnum : ((3 / 2 : ℝ) * w 0 + 3 * w 1) * (1 + (3 * w 0 + 6 * w 1)) -
      (3 * w 0 + 6 * w 1) * (2 * w 0 + (7 / 2 : ℝ) * w 1) = 0 := by
    calc ((3 / 2 : ℝ) * w 0 + 3 * w 1) * (1 + (3 * w 0 + 6 * w 1)) -
        (3 * w 0 + 6 * w 1) * (2 * w 0 + (7 / 2 : ℝ) * w 1)
        = ((3 / 2 : ℝ) * w 0 + 3 * w 1) * (w 0 + w 1 + (3 * w 0 + 6 * w 1)) -
            (3 * w 0 + 6 * w 1) * (2 * w 0 + (7 / 2 : ℝ) * w 1) := by rw [hsum]
      _ = 0 := by ring
  rw [div_mul_eq_mul_div (3 * w 0 + 6 * w 1), sub_eq_zero, eq_comm, div_eq_iff hd]
  linarith [hnum]

/-- Optimal population design sensitivity $\Gamma^\star = 6$ for the matched-pair model. -/
theorem maxDesignSensitivity_matchedPair_eq :
    maxDesignSensitivity popScorePair popMeanPair 1 8 = 6 := by
  have hA1 := designSensitivityRegularity_matchedPair (S := wholePairs)
    (fun n ↦ ⟨0, Finset.mem_range.mpr (by omega)⟩) tendsto_wholePairs_card
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : e1 ∈ probSimplex 2 := by
    rw [mem_probSimplex_iff]; exact ⟨fun k ↦ by fin_cases k <;> simp [e1], by simp [e1]⟩
  refine le_antisymm (csSup_le ((probSimplex_nonempty (by decide)).image _) ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [popDesignSensitivity_matchedPair_eq hw]
    have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]
  · have h6 : popDesignSensitivity popScorePair popMeanPair 1 8 e1 = 6 := by
      rw [popDesignSensitivity_matchedPair_eq he1]; simp [e1]
    exact h6 ▸ popDesignSensitivity_le_maxDesignSensitivity hA1.hΓ_lt hA1.hgap_cont
      hA1.hgap_anti hA1.hgap_L hA1.hgap_U he1

/-- Unique optimal direction $\mathcal{M} = \{\mathbf{e}_1\}$ for the matched-pair model. -/
theorem optimalDirections_matchedPair_eq :
    optimalDirections popScorePair popMeanPair 1 8 = {EuclideanSpace.single 1 1} := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : e1 ∈ probSimplex 2 := by
    rw [mem_probSimplex_iff]; exact ⟨fun k ↦ by fin_cases k <;> simp [e1], by simp [e1]⟩
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · rw [mem_optimalDirections_iff, maxDesignSensitivity_matchedPair_eq,
      popDesignSensitivity_matchedPair_eq hw.1] at hw
    have hsum := (mem_probSimplex_iff.mp hw.1).2; rw [Fin.sum_univ_two] at hsum
    have hw1 : w 1 = 1 := by linarith
    have hw0 : w 0 = 0 := by linarith
    rw [Set.mem_singleton_iff]
    ext k; fin_cases k <;> simp [hw0, hw1]
  · rw [mem_optimalDirections_iff, maxDesignSensitivity_matchedPair_eq,
      popDesignSensitivity_matchedPair_eq he1]
    exact ⟨he1, by simp [e1]⟩

/-- Joint stochastic non-vacuity witness on the non-degenerate i.i.d. matched-pair probability
space `(ℕ → Bool, matchedPairLaw)` with disjoint even/odd planning and analysis splits `planPairs`
and `analysisPairs`: `DesignSensitivityRegularity` and `SampleSensitivityRegularity` hold
simultaneously across all three subsamples, $\Gamma^\star = 6 \in (1, 8)$ with unique optimizer
$\mathbf{e}_1$, the measurable planning maximizer satisfies
$\mathrm{dist}(\widehat{\lambda}_p, \{\mathbf{e}_1\}) \xrightarrow{p} 0$, and both whole-sample and
split-sample tests achieve rejection probability $\to 1$ on $[1, 6)$ and $\to 0$ on $(6, 8]$. -/
theorem asymptoticPower_matchedPair_witness (c_whole c_plan c_analysis : ℝ) :
    let wHat_plan := lexSampleMaximizer planPairs 1 8 c_plan
      (fun i (ω : ℕ → Bool) ↦ pairScore (ω i))
      (fun i w Γ (ω : ℕ → Bool) ↦ pairMean w Γ (ω i))
      (fun i w Γ (ω : ℕ → Bool) ↦ pairVar w Γ (ω i))
    (∀ n, Disjoint (planPairs n) (analysisPairs n)) ∧
      maxDesignSensitivity popScorePair popMeanPair 1 8 = 6 ∧
      optimalDirections popScorePair popMeanPair 1 8 = {EuclideanSpace.single 1 1} ∧
      TendstoInMeasure matchedPairLaw
        (fun n ω ↦ Metric.infDist (wHat_plan n ω) {EuclideanSpace.single 1 1})
        atTop (fun _ ↦ 0) ∧
      (∀ Γ ∈ Set.Ico (1 : ℝ) 6,
        Tendsto (fun n ↦ matchedPairLaw.real {ω | ∃ w ∈ probSimplex 2,
          0 < sampleCriterion wholePairs 1 8 c_whole
            (fun i ω' ↦ pairScore (ω' i))
            (fun i w' Γ' ω' ↦ pairMean w' Γ' (ω' i))
            (fun i w' Γ' ω' ↦ pairVar w' Γ' (ω' i)) n ω w Γ}) atTop (nhds 1) ∧
        Tendsto (fun n ↦ matchedPairLaw.real {ω | 0 < sampleCriterion analysisPairs 1 8 c_analysis
          (fun i ω' ↦ pairScore (ω' i))
          (fun i w' Γ' ω' ↦ pairMean w' Γ' (ω' i))
          (fun i w' Γ' ω' ↦ pairVar w' Γ' (ω' i)) n ω (wHat_plan n ω) Γ}) atTop (nhds 1)) ∧
      (∀ Γ ∈ Set.Ioc (6 : ℝ) 8,
        Tendsto (fun n ↦ matchedPairLaw.real {ω | ∃ w ∈ probSimplex 2,
          0 < sampleCriterion wholePairs 1 8 c_whole
            (fun i ω' ↦ pairScore (ω' i))
            (fun i w' Γ' ω' ↦ pairMean w' Γ' (ω' i))
            (fun i w' Γ' ω' ↦ pairVar w' Γ' (ω' i)) n ω w Γ}) atTop (nhds 0) ∧
        Tendsto (fun n ↦ matchedPairLaw.real {ω | 0 < sampleCriterion analysisPairs 1 8 c_analysis
          (fun i ω' ↦ pairScore (ω' i))
          (fun i w' Γ' ω' ↦ pairMean w' Γ' (ω' i))
          (fun i w' Γ' ω' ↦ pairVar w' Γ' (ω' i)) n ω (wHat_plan n ω) Γ}) atTop (nhds 0)) := by
  intro wHat_plan
  have hS_w_ne : ∀ n, (wholePairs n).Nonempty := fun n ↦ ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hS_p_ne : ∀ n, (planPairs n).Nonempty := fun n ↦
    ⟨0, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
  have hS_a_ne : ∀ n, (analysisPairs n).Nonempty := fun n ↦
    ⟨1, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
  have hcard_succ : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  have hS_p_card : Tendsto (fun n ↦ (planPairs n).card) atTop atTop :=
    hcard_succ.congr fun n ↦ by simp [planPairs]
  have hS_a_card : Tendsto (fun n ↦ (analysisPairs n).card) atTop atTop :=
    hcard_succ.congr fun n ↦ by simp [analysisPairs]
  have hA1_w := designSensitivityRegularity_matchedPair hS_w_ne tendsto_wholePairs_card
  have hA1_p := designSensitivityRegularity_matchedPair hS_p_ne hS_p_card
  have hA1_a := designSensitivityRegularity_matchedPair hS_a_ne hS_a_card
  have hA2_w := sampleSensitivityRegularity_matchedPair hS_w_ne c_whole
  have hA2_p := sampleSensitivityRegularity_matchedPair hS_p_ne c_plan
  have hA2_a := sampleSensitivityRegularity_matchedPair hS_a_ne c_analysis
  have hdist := tendstoInMeasure_infDist_lexSampleMaximizer_optimalDirections matchedPairLaw
    hA1_p hA2_p
  rw [optimalDirections_matchedPair_eq] at hdist
  have hpow := wholeAndSplit_equal_designSensitivity_lex matchedPairLaw hA1_w hA2_w hA1_p hA2_p
    hA1_a hA2_a
  rw [maxDesignSensitivity_matchedPair_eq] at hpow
  exact ⟨disjoint_planPairs_analysisPairs, maxDesignSensitivity_matchedPair_eq,
    optimalDirections_matchedPair_eq, hdist, hpow.1, hpow.2⟩

end MatchedPairModel

end

end Papers.arxiv_2606_04416
