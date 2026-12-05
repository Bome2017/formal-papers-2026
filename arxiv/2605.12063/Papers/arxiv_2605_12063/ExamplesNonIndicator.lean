module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.LikelihoodRatios

/-!
# Examples Part 1: 3-Letter Non-Indicator Model (`γ = 4` and `C = 3 < 4`)

This module formalizes the first half of the 3-letter example from Section VI-A and Appendix
B-A/B-B of Managoli and Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms,
establishing $\gamma(\mathcal{P}_0, \mathcal{P}_1) = 4$ and
$C(\mathcal{P}_0, \mathcal{P}_1) = 3 < 4 = \gamma(\mathcal{P}_0, \mathcal{P}_1)$.
(Optimizer scaling uniqueness, exact maximizer characterization, indicator suboptimality, and the
5-letter weak-vs-strong LFD separation example are formalized in
`Papers.arxiv_2605_12063.Examples`.)

## Main declarations
* `nonIndicatorP0Dist`, `nonIndicatorP0`, `nonIndicatorQ`, `nonIndicatorP1`,
  `nonIndicatorOptFPlus`, `nonIndicatorOptFPlusProb`, `nonIndicatorOptCFPlus`,
  `nonIndicatorOptFMinus`, `nonIndicatorP0_eq_image_Icc`, `nonIndicatorP0_eq_convexHull`,
  `isHypothesisSet_nonIndicatorP0`, `isHypothesisSet_nonIndicatorP1`: the 3-letter hypothesis sets
  and optimal weight pairs for $\gamma$ and $C$.
* `gammaRatio_nonIndicatorOpt`, `gammaObj_nonIndicatorOpt`,
  `gammaObj_nonIndicator_eq_min_endpoints`, `gammaHC_nonIndicatorP0Dist_third`,
  `gammaObj_nonIndicator_le_four`, `advGamma_nonIndicator_eq_four`: proof that
  $\gamma(\mathcal{P}_0, \mathcal{P}_1) = 4$.
* `cObj_nonIndicatorOpt`, `cObj_nonIndicator_le_three`, `nonIndicatorOptC_mem_validWeightPairs`,
  `cObj_nonIndicatorOptC`, `advC_nonIndicator_eq_three`, `advC_nonIndicator_lt_advGamma`:
  proof that $C(\mathcal{P}_0, \mathcal{P}_1) = 3 < 4 = \gamma(\mathcal{P}_0, \mathcal{P}_1)$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section VI-A (`\label{sec:example_nonindicator}`, lines 601–611), Appendix B-A
    (`\label{sec:example_nonindicator_extra}`, lines 950–986), and Appendix B-B
    (`\label{sec:example_C_less_than_gamma_extra}`, lines 1014–1056).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: 3-Letter Example Where Optimal `f_+` Is Not an Indicator -/

/-- The parameterized null distribution `p_λ = (λ / 2, (1 - λ) / 4, (3 - λ) / 4)` on `Fin 3`. -/
noncomputable def nonIndicatorP0Dist (lam : ℝ) : Fin 3 → ℝ :=
  ![lam / 2, (1 - lam) / 4, (3 - lam) / 4]

theorem nonIndicatorP0Dist_def (lam : ℝ) :
    nonIndicatorP0Dist lam = ![lam / 2, (1 - lam) / 4, (3 - lam) / 4] := by rfl

/-- The null hypothesis set `P₀ = {p ∈ Δ(Fin 3) | p(0) + 2 p(1) = 1 / 2}`. -/
def nonIndicatorP0 : Set (Fin 3 → ℝ) := {p ∈ probSimplex (Fin 3) | p 0 + 2 * p 1 = 1 / 2}

theorem nonIndicatorP0_def :
    nonIndicatorP0 = {p ∈ probSimplex (Fin 3) | p 0 + 2 * p 1 = 1 / 2} := by rfl

@[simp]
theorem mem_nonIndicatorP0_iff {p : Fin 3 → ℝ} :
    p ∈ nonIndicatorP0 ↔ IsProbDist p ∧ p 0 + 2 * p 1 = 1 / 2 := by rfl

/-- The uniform alternative distribution `q = (1 / 3, 1 / 3, 1 / 3)` on `Fin 3`. -/
noncomputable def nonIndicatorQ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

theorem nonIndicatorQ_def : nonIndicatorQ = ![1 / 3, 1 / 3, 1 / 3] := by rfl

@[simp]
theorem nonIndicatorQ_apply (x : Fin 3) : nonIndicatorQ x = 1 / 3 := by fin_cases x <;> rfl

/-- The singleton alternative hypothesis set `P₁ = {(1 / 3, 1 / 3, 1 / 3)}`. -/
noncomputable def nonIndicatorP1 : Set (Fin 3 → ℝ) := {nonIndicatorQ}

theorem nonIndicatorP1_def : nonIndicatorP1 = {nonIndicatorQ} := by rfl

@[simp]
theorem mem_nonIndicatorP1_iff {q : Fin 3 → ℝ} :
    q ∈ nonIndicatorP1 ↔ q = nonIndicatorQ := by rfl

/-- The optimal rightward transition weight function `f_+ = (1 / 3, 1, 0)` on `Fin 3`. -/
noncomputable def nonIndicatorOptFPlus : Fin 3 → ℝ := ![1 / 3, 1, 0]

theorem nonIndicatorOptFPlus_def : nonIndicatorOptFPlus = ![1 / 3, 1, 0] := by rfl

/-- The probability-normalized optimal rightward weight `f_+* = (1 / 4, 3 / 4, 0)` for `γ`. -/
noncomputable def nonIndicatorOptFPlusProb : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]

theorem nonIndicatorOptFPlusProb_def : nonIndicatorOptFPlusProb = ![1 / 4, 3 / 4, 0] := by rfl

/-- The probability-normalized optimal rightward weight `f_+^C = (1 / 3, 2 / 3, 0)` for `C`. -/
noncomputable def nonIndicatorOptCFPlus : Fin 3 → ℝ := ![1 / 3, 2 / 3, 0]

theorem nonIndicatorOptCFPlus_def : nonIndicatorOptCFPlus = ![1 / 3, 2 / 3, 0] := by rfl

/-- The optimal leftward transition weight function `f_- = (0, 0, 1)` on `Fin 3`. -/
noncomputable def nonIndicatorOptFMinus : Fin 3 → ℝ := ![0, 0, 1]

theorem nonIndicatorOptFMinus_def : nonIndicatorOptFMinus = ![0, 0, 1] := by rfl

private theorem sum_fin_three (f : Fin 3 → ℝ) : (∑ x : Fin 3, f x) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem gammaObj_le_of_mem {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {fPlus fMinus p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) :
    gammaObj P0 P1 fPlus fMinus ≤ gammaRatio fPlus fMinus p q := by
  rw [gammaObj_def]; exact (biInf_le _ hp).trans (biInf_le _ hq)

private theorem cObj_le_of_mem {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {fPlus fMinus p p' q q' : X → ℝ} (hp : p ∈ P0) (hp' : p' ∈ P0) (hq : q ∈ P1) (hq' : q' ∈ P1) :
    cObj P0 P1 fPlus fMinus ≤ cRatio fPlus fMinus p p' q q' := by
  rw [cObj_def]
  exact (((biInf_le _ hp).trans (biInf_le _ hp')).trans (biInf_le _ hq)).trans (biInf_le _ hq')

private theorem ennreal_div_le_of_le_mul {a b c : ℝ≥0∞} (h : a ≤ c * b) : a / b ≤ c := by
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero, nonpos_iff_eq_zero] at h; simp [h]
  · by_cases hbt : b = ⊤
    · subst hbt; simp
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr h

private theorem cRatio_le_of_mul_le {X : Type*} [Fintype X] {fPlus fMinus p p' q q' : X → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hqP : 0 ≤ distExpect q fPlus) (hq'M : 0 ≤ distExpect q' fMinus)
    (h : distExpect q fPlus * distExpect p fMinus ≤
      c * (distExpect q' fMinus * distExpect p' fPlus)) :
    cRatio fPlus fMinus p p' q q' ≤ ENNReal.ofReal c := by
  rw [cRatio_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def,
    ← ENNReal.ofReal_mul hqP, ← ENNReal.ofReal_mul hq'M]
  exact ennreal_div_le_of_le_mul (ENNReal.ofReal_mul hc ▸ ENNReal.ofReal_le_ofReal h)

private theorem iSup_extLikelihoodRatio_eq {X : Type*} {p q : X → ℝ} {r : ℝ}
    (hp : ∀ x, 0 < p x) (x₀ : X) (hle : ∀ x, q x / p x ≤ r) (heq : q x₀ / p x₀ = r) :
    (⨆ x : X, extLikelihoodRatio p q x) = ENNReal.ofReal r := by
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [extLikelihoodRatio_eq_ofReal_div (hp x)]; exact ENNReal.ofReal_le_ofReal (hle x)
  · rw [← heq, ← extLikelihoodRatio_eq_ofReal_div (hp x₀)]; exact le_iSup _ x₀

/-- For `λ ∈ [0, 1]`, `nonIndicatorP0Dist λ` is a probability distribution on `Fin 3`. -/
theorem isProbDist_nonIndicatorP0Dist {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (nonIndicatorP0Dist lam) := by
  rcases hlam with ⟨h0, h1⟩
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, by rw [sum_fin_three]; dsimp [nonIndicatorP0Dist]; ring⟩
  fin_cases x <;> dsimp [nonIndicatorP0Dist] <;> linarith

/-- For `λ ∈ (0, 1)`, `nonIndicatorP0Dist λ` is strictly positive at every symbol of `Fin 3`. -/
theorem nonIndicatorP0Dist_pos {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 3) :
    0 < nonIndicatorP0Dist lam x := by
  rcases hlam with ⟨h0, h1⟩; fin_cases x <;> dsimp [nonIndicatorP0Dist] <;> linarith

/-- Affine combination property of `nonIndicatorP0Dist` when `a + b = 1`. -/
theorem nonIndicatorP0Dist_affine {lam₁ lam₂ a b : ℝ} (hab : a + b = 1) :
    nonIndicatorP0Dist (a * lam₁ + b * lam₂) =
      a • nonIndicatorP0Dist lam₁ + b • nonIndicatorP0Dist lam₂ := by
  ext x
  fin_cases x <;> simp only [nonIndicatorP0Dist, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    dsimp <;> nlinarith [hab]

/-- The null hypothesis set `nonIndicatorP0` coincides with `{nonIndicatorP0Dist λ | λ ∈ [0, 1]}`.
-/
theorem nonIndicatorP0_eq_image_Icc :
    nonIndicatorP0 = nonIndicatorP0Dist '' Set.Icc (0 : ℝ) 1 := by
  ext p
  simp only [mem_nonIndicatorP0_iff, isProbDist_iff, Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨⟨hp_nonneg, hp_sum⟩, hp_eq⟩ ↦ ?_, ?_⟩
  · rw [sum_fin_three] at hp_sum
    have h0 := hp_nonneg 0; have h1 := hp_nonneg 1
    refine ⟨2 * p 0, ⟨by linarith, by linarith⟩, ?_⟩
    ext x; fin_cases x <;> dsimp [nonIndicatorP0Dist] <;> linarith
  · rintro ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact ⟨isProbDist_iff.mp (isProbDist_nonIndicatorP0Dist ⟨h0, h1⟩),
      by dsimp [nonIndicatorP0Dist]; ring⟩

/-- For any `λ ∈ [0, 1]`, `nonIndicatorP0Dist λ ∈ nonIndicatorP0`. -/
theorem nonIndicatorP0Dist_mem {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    nonIndicatorP0Dist lam ∈ nonIndicatorP0 := by
  rw [nonIndicatorP0_eq_image_Icc]; exact ⟨lam, hlam, rfl⟩

/-- The set `nonIndicatorP0` is a valid non-empty, closed, convex hypothesis set in `Δ(Fin 3)`. -/
theorem isHypothesisSet_nonIndicatorP0 : IsHypothesisSet nonIndicatorP0 := by
  rw [isHypothesisSet_iff]
  refine ⟨⟨nonIndicatorP0Dist 0, nonIndicatorP0Dist_mem ⟨le_rfl, zero_le_one⟩⟩,
    (isClosed_probSimplex (Fin 3)).inter
      (isClosed_eq ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))
        continuous_const),
    fun p hp q hq a b ha hb hab ↦ ⟨convex_probSimplex (Fin 3) hp.1 hq.1 ha hb hab, ?_⟩,
    fun _ hp ↦ hp.1⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination a * hp.2 + b * hq.2 + (1 / 2 : ℝ) * hab

/-- The null hypothesis set `nonIndicatorP0` is the convex hull of `p₀` and `p₁`. -/
theorem nonIndicatorP0_eq_convexHull :
    nonIndicatorP0 = convexHull ℝ {nonIndicatorP0Dist 0, nonIndicatorP0Dist 1} := by
  refine le_antisymm ?_ (convexHull_min ?_ isHypothesisSet_nonIndicatorP0.convex)
  · rw [nonIndicatorP0_eq_image_Icc]
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    have h_eq : nonIndicatorP0Dist lam =
        (1 - lam) • nonIndicatorP0Dist 0 + lam • nonIndicatorP0Dist 1 := by
      simpa using nonIndicatorP0Dist_affine (lam₁ := 0) (lam₂ := 1) (a := 1 - lam) (b := lam)
        (by ring)
    rw [h_eq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by linarith) h0 (by ring)
  · rintro p (rfl | rfl)
    exacts [nonIndicatorP0Dist_mem ⟨le_rfl, zero_le_one⟩,
      nonIndicatorP0Dist_mem ⟨zero_le_one, le_rfl⟩]

/-- The uniform distribution `nonIndicatorQ` is a probability distribution on `Fin 3`. -/
theorem isProbDist_nonIndicatorQ : IsProbDist nonIndicatorQ :=
  isProbDist_iff.mpr ⟨fun _ ↦ by simp, by rw [sum_fin_three]; simp; norm_num⟩

/-- Every coordinate of `nonIndicatorQ` is strictly positive. -/
theorem nonIndicatorQ_pos (x : Fin 3) : 0 < nonIndicatorQ x := by simp

/-- The singleton `nonIndicatorP1 = {nonIndicatorQ}` is a valid hypothesis set in `Δ(Fin 3)`. -/
theorem isHypothesisSet_nonIndicatorP1 : IsHypothesisSet nonIndicatorP1 :=
  isHypothesisSet_singleton isProbDist_nonIndicatorQ

/-- The optimal weight pair `(nonIndicatorOptFPlus, nonIndicatorOptFMinus)` is a valid weight pair
on `Fin 3`. -/
theorem nonIndicatorOpt_mem_validWeightPairs :
    (nonIndicatorOptFPlus, nonIndicatorOptFMinus) ∈ validWeightPairs (Fin 3) := by
  rw [mem_validWeightPairs_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    · fin_cases x <;> dsimp [nonIndicatorOptFPlus, nonIndicatorOptFMinus] <;> norm_num

private theorem distExpect_nonIndicatorQ (f : Fin 3 → ℝ) :
    distExpect nonIndicatorQ f = (f 0 + f 1 + f 2) / 3 := by
  rw [distExpect_def, sum_fin_three]; simp; ring

private theorem distExpect_nonIndicatorP0Dist (lam : ℝ) (f : Fin 3 → ℝ) :
    distExpect (nonIndicatorP0Dist lam) f =
      lam * (f 0 + f 2) / 2 + (1 - lam) * (f 1 + 3 * f 2) / 4 := by
  rw [distExpect_def, sum_fin_three]; dsimp [nonIndicatorP0Dist]; ring

/-- For every `p ∈ nonIndicatorP0`, `gammaRatio` at the optimal weight pair equals `4`. -/
theorem gammaRatio_nonIndicatorOpt {p : Fin 3 → ℝ} (hp : p ∈ nonIndicatorP0) :
    gammaRatio nonIndicatorOptFPlus nonIndicatorOptFMinus p nonIndicatorQ = 4 := by
  rcases mem_nonIndicatorP0_iff.mp hp with ⟨hp_prob, hp_eq⟩
  have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [sum_fin_three] using hp_prob.sum_eq_one
  have hp1_nn := hp_prob.nonneg 1
  have hqP : distExpect nonIndicatorQ nonIndicatorOptFPlus = 4 / 9 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptFPlus]; norm_num
  have hqM : distExpect nonIndicatorQ nonIndicatorOptFMinus = 1 / 3 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptFMinus]; norm_num
  have hpP : distExpect p nonIndicatorOptFPlus = (1 + 2 * p 1) / 6 := by
    rw [distExpect_def, sum_fin_three]; dsimp [nonIndicatorOptFPlus]; linarith
  have hpM : distExpect p nonIndicatorOptFMinus = (1 + 2 * p 1) / 2 := by
    rw [distExpect_def, sum_fin_three]; dsimp [nonIndicatorOptFMinus]; linarith
  rw [gammaRatio_eq_ofReal (by linarith) (by linarith) (by linarith),
    hqP, hpM, hqM, hpP]
  have h_ne : 1 + 2 * p 1 ≠ 0 := by linarith
  have h_real : ((4 / 9 : ℝ) * ((1 + 2 * p 1) / 2)) / ((1 / 3) * ((1 + 2 * p 1) / 6)) = 4 := by
    field_simp; ring
  rw [h_real]; norm_num

/-- The objective `gammaObj` at `(nonIndicatorOptFPlus, nonIndicatorOptFMinus)` equals `4`. -/
theorem gammaObj_nonIndicatorOpt :
    gammaObj nonIndicatorP0 nonIndicatorP1 nonIndicatorOptFPlus nonIndicatorOptFMinus = 4 := by
  have hp0 := nonIndicatorP0Dist_mem ⟨le_rfl, zero_le_one⟩
  refine le_antisymm ((gammaObj_le_of_mem hp0 rfl).trans (gammaRatio_nonIndicatorOpt hp0).le) ?_
  rw [gammaObj_def]
  exact le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ by
    rw [mem_nonIndicatorP1_iff.mp hq, gammaRatio_nonIndicatorOpt hp]

private theorem div_min_le_div_comb {a₀ a₁ b₀ b₁ w₀ w₁ : ℝ≥0∞} (hw : w₀ + w₁ = 1)
    (ha₀ : a₀ ≠ ⊤) (ha₁ : a₁ ≠ ⊤) (hb₀ : b₀ ≠ ⊤) (hb₁ : b₁ ≠ ⊤) :
    min (a₀ / b₀) (a₁ / b₁) ≤ (w₀ * a₀ + w₁ * a₁) / (w₀ * b₀ + w₁ * b₁) := by
  by_cases hw₀ : w₀ = 0
  · simp [hw₀, show w₁ = 1 by simpa [hw₀] using hw]
  · by_cases hw₁ : w₁ = 0
    · simp [hw₁, show w₀ = 1 by simpa [hw₁] using hw]
    · have hw₀_top : w₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_self_add)
      have hw₁_top : w₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_add_self)
      set m : ℝ≥0∞ := min (a₀ / b₀) (a₁ / b₁)
      by_cases hm0 : m = 0
      · simp [hm0]
      · have ha₀_pos : a₀ ≠ 0 := fun h ↦ hm0 (nonpos_iff_eq_zero.mp
          ((min_le_left _ _).trans (by simp [h])))
        have hnum_pos : w₀ * a₀ + w₁ * a₁ ≠ 0 := add_ne_zero.mpr (Or.inl (mul_ne_zero hw₀ ha₀_pos))
        by_cases hm_top : m = ⊤
        · have hb₀_z : b₀ = 0 := by
            by_contra h; exact ENNReal.div_ne_top ha₀ h (top_unique (hm_top ▸ min_le_left _ _))
          have hb₁_z : b₁ = 0 := by
            by_contra h; exact ENNReal.div_ne_top ha₁ h (top_unique (hm_top ▸ min_le_right _ _))
          simp [hb₀_z, hb₁_z, ENNReal.div_zero hnum_pos]
        · have hm₀ : m * b₀ ≤ a₀ := if hb : b₀ = 0 then by simp [hb] else
            (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hb₀)).mp (min_le_left _ _)
          have hm₁ : m * b₁ ≤ a₁ := if hb : b₁ = 0 then by simp [hb] else
            (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hb₁)).mp (min_le_right _ _)
          set D : ℝ≥0∞ := w₀ * b₀ + w₁ * b₁
          have hD_top : D ≠ ⊤ := ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top hw₀_top hb₀, ENNReal.mul_ne_top hw₁_top hb₁⟩
          by_cases hD0 : D = 0
          · simp [hD0, ENNReal.div_zero hnum_pos]
          · refine (ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hD_top)).mpr ?_
            rw [mul_add, mul_left_comm m w₀ b₀, mul_left_comm m w₁ b₁]
            exact add_le_add (mul_le_mul' le_rfl hm₀) (mul_le_mul' le_rfl hm₁)

/-- For any non-negative weights `f_+, f_-`, `gammaObj` on `(nonIndicatorP0, nonIndicatorP1)`
equals the minimum of `gammaRatio` at `p₀` and `p₁`. -/
theorem gammaObj_nonIndicator_eq_min_endpoints {fPlus fMinus : Fin 3 → ℝ}
    (hfP : ∀ x, 0 ≤ fPlus x) (hfM : ∀ x, 0 ≤ fMinus x) :
    gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus =
      min (gammaRatio fPlus fMinus (nonIndicatorP0Dist 0) nonIndicatorQ)
        (gammaRatio fPlus fMinus (nonIndicatorP0Dist 1) nonIndicatorQ) := by
  refine le_antisymm
    (le_min (gammaObj_le_of_mem (nonIndicatorP0Dist_mem ⟨le_rfl, zero_le_one⟩) rfl)
      (gammaObj_le_of_mem (nonIndicatorP0Dist_mem ⟨zero_le_one, le_rfl⟩) rfl)) ?_
  rw [gammaObj_def]
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
  rw [mem_nonIndicatorP1_iff.mp hq]
  rcases nonIndicatorP0_eq_image_Icc ▸ hp with ⟨lam, ⟨h0, h1⟩, rfl⟩
  have hw : ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]
  have h_aff : ∀ g : Fin 3 → ℝ, (∀ x, 0 ≤ g x) →
      ennrealExpect (nonIndicatorP0Dist lam) g =
        ENNReal.ofReal (1 - lam) * ennrealExpect (nonIndicatorP0Dist 0) g +
          ENNReal.ofReal lam * ennrealExpect (nonIndicatorP0Dist 1) g := fun g hg ↦ by
    have hp0_nn := (isProbDist_nonIndicatorP0Dist ⟨le_rfl, zero_le_one⟩).nonneg
    have hp1_nn := (isProbDist_nonIndicatorP0Dist ⟨zero_le_one, le_rfl⟩).nonneg
    have h_lin : distExpect (nonIndicatorP0Dist lam) g =
        (1 - lam) * distExpect (nonIndicatorP0Dist 0) g +
          lam * distExpect (nonIndicatorP0Dist 1) g := by
      rw [distExpect_nonIndicatorP0Dist, distExpect_nonIndicatorP0Dist,
        distExpect_nonIndicatorP0Dist]; ring
    rw [ennrealExpect_def, h_lin,
      ENNReal.ofReal_add (mul_nonneg (by linarith) (distExpect_nonneg hp0_nn hg))
        (mul_nonneg h0 (distExpect_nonneg hp1_nn hg)),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul h0,
      ← ennrealExpect_def, ← ennrealExpect_def]
  rw [gammaRatio_def, gammaRatio_def, gammaRatio_def, h_aff fMinus hfM, h_aff fPlus hfP,
    mul_add, mul_left_comm (ennrealExpect nonIndicatorQ fPlus),
    mul_left_comm (ennrealExpect nonIndicatorQ fPlus),
    mul_add, mul_left_comm (ennrealExpect nonIndicatorQ fMinus),
    mul_left_comm (ennrealExpect nonIndicatorQ fMinus)]
  exact div_min_le_div_comb hw
    (ENNReal.mul_ne_top (ennrealExpect_ne_top _ _) (ennrealExpect_ne_top _ _))
    (ENNReal.mul_ne_top (ennrealExpect_ne_top _ _) (ennrealExpect_ne_top _ _))
    (ENNReal.mul_ne_top (ennrealExpect_ne_top _ _) (ennrealExpect_ne_top _ _))
    (ENNReal.mul_ne_top (ennrealExpect_ne_top _ _) (ennrealExpect_ne_top _ _))

/-- At `p* = nonIndicatorP0Dist (1 / 3) = (1 / 6, 1 / 6, 2 / 3)`, `γ_HC(p*, q) = 4`. -/
theorem gammaHC_nonIndicatorP0Dist_third :
    gammaHC (nonIndicatorP0Dist (1 / 3)) nonIndicatorQ = 4 := by
  have hp_pos := nonIndicatorP0Dist_pos (lam := 1 / 3) ⟨by norm_num, by norm_num⟩
  have hSup1 := iSup_extLikelihoodRatio_eq (q := nonIndicatorQ) (r := 2) hp_pos 0
    (fun x ↦ by fin_cases x <;> dsimp [nonIndicatorQ, nonIndicatorP0Dist] <;> norm_num)
    (by dsimp [nonIndicatorQ, nonIndicatorP0Dist]; norm_num)
  have hSup2 := iSup_extLikelihoodRatio_eq (q := nonIndicatorP0Dist (1 / 3)) (r := 2)
    nonIndicatorQ_pos 2
    (fun x ↦ by fin_cases x <;> dsimp [nonIndicatorQ, nonIndicatorP0Dist] <;> norm_num)
    (by dsimp [nonIndicatorQ, nonIndicatorP0Dist]; norm_num)
  rw [gammaHC_def, hSup1, hSup2]; norm_num

/-- For any valid weight pair `(f_+, f_-)`, `gammaObj nonIndicatorP0 nonIndicatorP1 f_+ f_- ≤ 4`. -/
theorem gammaObj_nonIndicator_le_four {fPlus fMinus : Fin 3 → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs (Fin 3)) :
    gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus ≤ 4 := by
  have h_third_icc : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (gammaObj_le_of_mem (nonIndicatorP0Dist_mem h_third_icc) rfl).trans
    ((gammaRatio_le_gammaHC (isProbDist_nonIndicatorP0Dist h_third_icc).nonneg
      isProbDist_nonIndicatorQ.nonneg hfg).trans gammaHC_nonIndicatorP0Dist_third.le)

/-- For the 3-letter example, `advGamma nonIndicatorP0 nonIndicatorP1 = 4`. -/
theorem advGamma_nonIndicator_eq_four :
    advGamma nonIndicatorP0 nonIndicatorP1 = 4 := by
  rw [advGamma_def]
  refine le_antisymm (iSup₂_le fun fg hfg ↦ gammaObj_nonIndicator_le_four hfg) ?_
  rw [← gammaObj_nonIndicatorOpt]
  exact le_biSup (fun fg : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
    gammaObj nonIndicatorP0 nonIndicatorP1 fg.1 fg.2) nonIndicatorOpt_mem_validWeightPairs

/-- The decoupled objective `cObj` at `(nonIndicatorOptFPlus, nonIndicatorOptFMinus)` equals
`8 / 3` in `ℝ≥0∞`. -/
theorem cObj_nonIndicatorOpt :
    cObj nonIndicatorP0 nonIndicatorP1 nonIndicatorOptFPlus nonIndicatorOptFMinus = 8 / 3 := by
  have hqP : distExpect nonIndicatorQ nonIndicatorOptFPlus = 4 / 9 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptFPlus]; norm_num
  have hqM : distExpect nonIndicatorQ nonIndicatorOptFMinus = 1 / 3 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptFMinus]; norm_num
  have hp_f : ∀ p ∈ nonIndicatorP0,
      distExpect p nonIndicatorOptFPlus = (1 + 2 * p 1) / 6 ∧
      distExpect p nonIndicatorOptFMinus = (1 + 2 * p 1) / 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 / 4 := by
    intro p hp
    rcases mem_nonIndicatorP0_iff.mp hp with ⟨hp_prob, hp_eq⟩
    have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [sum_fin_three] using hp_prob.sum_eq_one
    have h0 := hp_prob.nonneg 0; have h1 := hp_prob.nonneg 1
    refine ⟨?_, ?_, h1, by linarith⟩ <;>
      · rw [distExpect_def, sum_fin_three]
        dsimp [nonIndicatorOptFPlus, nonIndicatorOptFMinus]; linarith
  have hp1_mem := nonIndicatorP0Dist_mem ⟨zero_le_one, le_rfl⟩
  have hp0_mem := nonIndicatorP0Dist_mem ⟨le_rfl, zero_le_one⟩
  have h83 : ENNReal.ofReal (8 / 3 : ℝ) = 8 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  refine le_antisymm ?_ ?_
  · refine (cObj_le_of_mem hp1_mem hp0_mem rfl rfl).trans ?_
    obtain ⟨_, hp1M, hp1_ge, _⟩ := hp_f _ hp1_mem
    obtain ⟨hp0P, _, hp0_ge, _⟩ := hp_f _ hp0_mem
    rw [cRatio_eq_ofReal (by linarith) (by linarith) (by linarith),
      hqP, hp1M, hqM, hp0P]
    dsimp [nonIndicatorP0Dist]; norm_num [h83]
  · rw [cObj_def]
    refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
    rw [mem_nonIndicatorP1_iff.mp hq, mem_nonIndicatorP1_iff.mp hq']
    obtain ⟨_, hpM, hp1_ge, _⟩ := hp_f p hp
    obtain ⟨hp'P, _, hp'1_ge, hp'1_le⟩ := hp_f p' hp'
    rw [cRatio_eq_ofReal (by linarith) (by linarith) (by linarith),
      hqP, hpM, hqM, hp'P, ← h83]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith)).mpr (by linarith))

/-- For every valid weight pair `(f_+, f_-)`, `cObj nonIndicatorP0 nonIndicatorP1 f_+ f_- ≤ 3`. -/
theorem cObj_nonIndicator_le_three {fPlus fMinus : Fin 3 → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs (Fin 3)) :
    cObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus ≤ 3 := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, _⟩
  dsimp at hfP hfM
  have hp1_mem := nonIndicatorP0Dist_mem ⟨zero_le_one, le_rfl⟩
  have hp3_mem := nonIndicatorP0Dist_mem (lam := 1 / 3) ⟨by norm_num, by norm_num⟩
  refine (cObj_le_of_mem hp1_mem hp3_mem rfl rfl).trans ?_
  refine (cRatio_le_of_mul_le (c := 3) (by norm_num)
    (distExpect_nonneg isProbDist_nonIndicatorQ.nonneg hfP)
    (distExpect_nonneg isProbDist_nonIndicatorQ.nonneg hfM) ?_).trans (by norm_num)
  rw [distExpect_nonIndicatorQ, distExpect_nonIndicatorQ,
    distExpect_nonIndicatorP0Dist, distExpect_nonIndicatorP0Dist]
  have h0 := hfP 0; have h1 := hfP 1; have h2 := hfP 2
  have m0 := hfM 0; have m1 := hfM 1; have m2 := hfM 2
  nlinarith only [h0, h1, h2, m0, m1, m2]

/-- The probability-normalized `C`-optimal weight pair `(nonIndicatorOptCFPlus,
nonIndicatorOptFMinus)` is a valid weight pair on `Fin 3`. -/
theorem nonIndicatorOptC_mem_validWeightPairs :
    (nonIndicatorOptCFPlus, nonIndicatorOptFMinus) ∈ validWeightPairs (Fin 3) := by
  rw [mem_validWeightPairs_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    · fin_cases x <;> dsimp [nonIndicatorOptCFPlus, nonIndicatorOptFMinus] <;> norm_num

/-- The decoupled objective `cObj` at `(nonIndicatorOptCFPlus, nonIndicatorOptFMinus)` equals `3`
in `ℝ≥0∞`. -/
theorem cObj_nonIndicatorOptC :
    cObj nonIndicatorP0 nonIndicatorP1 nonIndicatorOptCFPlus nonIndicatorOptFMinus = 3 := by
  refine le_antisymm (cObj_nonIndicator_le_three nonIndicatorOptC_mem_validWeightPairs) ?_
  rw [cObj_def]
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
  rw [mem_nonIndicatorP1_iff.mp hq, mem_nonIndicatorP1_iff.mp hq']
  rcases mem_nonIndicatorP0_iff.mp hp with ⟨hp_prob, hp_eq⟩
  rcases mem_nonIndicatorP0_iff.mp hp' with ⟨_, hp'_eq⟩
  have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [sum_fin_three] using hp_prob.sum_eq_one
  have hp1_nn := hp_prob.nonneg 1
  have hqP : distExpect nonIndicatorQ nonIndicatorOptCFPlus = 1 / 3 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptCFPlus]; norm_num
  have hqM : distExpect nonIndicatorQ nonIndicatorOptFMinus = 1 / 3 := by
    rw [distExpect_nonIndicatorQ]; dsimp [nonIndicatorOptFMinus]; norm_num
  have hpM : distExpect p nonIndicatorOptFMinus = 1 / 2 + p 1 := by
    rw [distExpect_def, sum_fin_three]; dsimp [nonIndicatorOptFMinus]; linarith
  have hp'P : distExpect p' nonIndicatorOptCFPlus = 1 / 6 := by
    rw [distExpect_def, sum_fin_three]; dsimp [nonIndicatorOptCFPlus]; linarith
  rw [cRatio_eq_ofReal (by linarith) (by linarith) (by linarith),
    hqP, hpM, hqM, hp'P]
  have h_ge : (3 : ℝ) ≤ (1 / 3 * (1 / 2 + p 1)) / (1 / 3 * (1 / 6)) :=
    (le_div_iff₀ (by norm_num)).mpr (by linarith)
  exact le_trans (by norm_num) (ENNReal.ofReal_le_ofReal h_ge)

/-- For the 3-letter example, `advC nonIndicatorP0 nonIndicatorP1 = 3`, attained at
`f_+ = (1 / 3, 2 / 3, 0)` and `f_- = (0, 0, 1)`. -/
theorem advC_nonIndicator_eq_three :
    advC nonIndicatorP0 nonIndicatorP1 = 3 := by
  rw [advC_def]
  refine le_antisymm (iSup₂_le fun fg hfg ↦ cObj_nonIndicator_le_three hfg) ?_
  rw [← cObj_nonIndicatorOptC]
  exact le_biSup (fun fg : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
    cObj nonIndicatorP0 nonIndicatorP1 fg.1 fg.2) nonIndicatorOptC_mem_validWeightPairs

/-- Strict gap `advC nonIndicatorP0 nonIndicatorP1 < advGamma nonIndicatorP0 nonIndicatorP1`. -/
theorem advC_nonIndicator_lt_advGamma :
    advC nonIndicatorP0 nonIndicatorP1 < advGamma nonIndicatorP0 nonIndicatorP1 := by
  rw [advC_nonIndicator_eq_three, advGamma_nonIndicator_eq_four]; norm_num

end Papers.arxiv_2605_12063

end
