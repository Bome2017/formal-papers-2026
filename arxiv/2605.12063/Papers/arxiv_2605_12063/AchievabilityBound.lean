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

public import Papers.arxiv_2605_12063.AchievabilityOccupancy
import Papers.arxiv_2605_12063.HellmanCoverConverse

/-!
# Achievability Perturbation, Fixed-Weight, and Main Minimax Upper Bounds

This module completes the achievability proof of Managoli and Prabhakaran (`arXiv:2605.12063v2`)
on top of `AchievabilityOccupancy` under standard Lean axioms: $\eta$-perturbed transition weight
pairs and $\lim_{\eta \to 0^+} \gamma_\eta = \gamma$, fixed-weight achievability for arbitrary
valid weight pairs, the boundary $S = 2$ detector risk bound, and the main $S \ge 3$ minimax risk
upper bound.

## Main declarations
* `validWeightPairsEta`, `advGammaEta`, `perturbWeight`, `ofReal_le_gammaObj_perturbWeight`,
  `ofReal_le_cObj_perturbWeight`, `tendsto_advGammaEta`, `minimaxRisk_le_fixedWeights`:
  $\eta$-lower-bounded weight pairs, $\lim_{\eta \to 0^+} \gamma_\eta = \gamma$, and fixed-weight
  achievability for arbitrary valid weight pairs.
* `achievabilityDetectorTwo`, `minimaxRisk_two_le_advC`, `minimaxRisk_two_le_advC_real`,
  `minimaxRisk_upper_bound`, `minimaxRisk_upper_bound_real`: two-state ($S = 2$) boundary detector
  risk bound and main minimax risk upper bound for $S \ge 3$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section III (`\label{sec:results}`, Theorem 1 `\label{thm:error_characterisation}`, lines
    240–248): `minimaxRisk_upper_bound`,
    `minimaxRisk_upper_bound_real`, and `minimaxRisk_two_le_advC` ($S = 2$ boundary counterpart).
  - Section IV (`\label{sec:achievability}`, lines 366–384, 444–454):
    `minimaxRisk_le_fixedWeights`, `validWeightPairsEta`, `advGammaEta`,
    `perturbWeight`, `tendsto_advGammaEta`, and `minimaxRisk_two_le_advC`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

private theorem tendsto_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-! ### Section 1: `η`-Perturbed Weight Pairs, `γ_η → γ`, and Fixed-Weight Achievability -/

/-- Set of valid transition-weight pairs `(f_+, f_-)` bounded below pointwise by `η`. -/
def validWeightPairsEta (X : Type*) (η : ℝ) : Set ((X → ℝ) × (X → ℝ)) :=
  {fg ∈ validWeightPairs X | (∀ x, η ≤ fg.1 x) ∧ (∀ x, η ≤ fg.2 x)}

theorem validWeightPairsEta_def (X : Type*) (η : ℝ) :
    validWeightPairsEta X η =
      {fg ∈ validWeightPairs X | (∀ x, η ≤ fg.1 x) ∧ (∀ x, η ≤ fg.2 x)} := by rfl

@[simp]
theorem mem_validWeightPairsEta_iff {X : Type*} {η : ℝ} {fg : (X → ℝ) × (X → ℝ)} :
    fg ∈ validWeightPairsEta X η ↔
      fg ∈ validWeightPairs X ∧ (∀ x, η ≤ fg.1 x) ∧ (∀ x, η ≤ fg.2 x) := by rfl

/-- The `η`-lower-bounded generalized adversarial ratio
`γ_η = sup_{(f_+, f_-) ∈ validWeightPairsEta X η} gammaObj P0 P1 f_+ f_-`. -/
noncomputable def advGammaEta {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (η : ℝ) : ℝ≥0∞ :=
  ⨆ fg ∈ validWeightPairsEta X η, gammaObj P0 P1 fg.1 fg.2

theorem advGammaEta_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (η : ℝ) :
    advGammaEta P0 P1 η = ⨆ fg ∈ validWeightPairsEta X η, gammaObj P0 P1 fg.1 fg.2 := by rfl

/-- Affine `η`-perturbation `(1 - 2 * η) * f x + η` mapping valid weights into `[η, 1 - η]`. -/
def perturbWeight {X : Type*} (η : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 - 2 * η) * f x + η

theorem perturbWeight_def {X : Type*} (η : ℝ) (f : X → ℝ) :
    perturbWeight η f = fun x ↦ (1 - 2 * η) * f x + η := by rfl

@[simp]
theorem perturbWeight_apply {X : Type*} (η : ℝ) (f : X → ℝ) (x : X) :
    perturbWeight η f x = (1 - 2 * η) * f x + η := by rfl

/-- For `(f_+, f_-) ∈ validWeightPairs X` and `0 ≤ η ≤ 1 / 2`, the perturbed pair
`(perturbWeight η f_+, perturbWeight η f_-)` lies in `validWeightPairsEta X η`. -/
theorem perturbWeight_mem_validWeightPairsEta {X : Type*} {fPlus fMinus : X → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) {η : ℝ} (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    (perturbWeight η fPlus, perturbWeight η fMinus) ∈ validWeightPairsEta X η := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, hsum⟩
  have h1 : 0 ≤ 1 - 2 * η := by linarith
  refine mem_validWeightPairsEta_iff.mpr ⟨mem_validWeightPairs_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [perturbWeight_apply]; nlinarith [hfP x]
  · simp only [perturbWeight_apply]; nlinarith [hfM x]
  · simp only [perturbWeight_apply]; nlinarith [hsum x]
  · simp only [perturbWeight_apply]; nlinarith [hfP x]
  · simp only [perturbWeight_apply]; nlinarith [hfM x]

/-- Expectation identity `𝔼_r[perturbWeight η f] = (1 - 2 * η) * 𝔼_r[f] + η` for `r ∈ Δ(X)`. -/
theorem distExpect_perturbWeight {X : Type*} [Fintype X] {r : X → ℝ} (hr : IsProbDist r)
    (η : ℝ) (f : X → ℝ) :
    distExpect r (perturbWeight η f) = (1 - 2 * η) * distExpect r f + η := by
  have h_eq : perturbWeight η f = (1 - 2 * η) • f + fun _ ↦ η := by
    ext x; simp [perturbWeight_apply]
  rw [h_eq, distExpect_add, distExpect_smul, distExpect_const hr]

/-- For `(f_+, f_-) ∈ validWeightPairs X`, `η ≤ 1 / 2`, and `r ∈ Δ(X)`, both perturbed
expectations lie in `[η, 1 - η]`. -/
theorem distExpect_perturbWeight_mem_Icc {X : Type*} [Fintype X] {r : X → ℝ} (hr : IsProbDist r)
    {fPlus fMinus : X → ℝ} (hfg : (fPlus, fMinus) ∈ validWeightPairs X)
    {η : ℝ} (hη_half : η ≤ 1 / 2) :
    (η ≤ distExpect r (perturbWeight η fPlus) ∧
      distExpect r (perturbWeight η fPlus) ≤ 1 - η) ∧
    (η ≤ distExpect r (perturbWeight η fMinus) ∧
      distExpect r (perturbWeight η fMinus) ≤ 1 - η) := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, hsum⟩
  have h1 : 0 ≤ 1 - 2 * η := by linarith
  have hP0 : 0 ≤ distExpect r fPlus := distExpect_nonneg hr.nonneg hfP
  have hP1 : distExpect r fPlus ≤ 1 :=
    distExpect_le_of_le_const hr fun x ↦ by linarith [hfM x, hsum x]
  have hM0 : 0 ≤ distExpect r fMinus := distExpect_nonneg hr.nonneg hfM
  have hM1 : distExpect r fMinus ≤ 1 :=
    distExpect_le_of_le_const hr fun x ↦ by linarith [hfP x, hsum x]
  rw [distExpect_perturbWeight hr, distExpect_perturbWeight hr]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private theorem gap_pos_of_ofReal_lt_cRatio {X : Type*} [Fintype X] {fPlus fMinus p p' q q' : X → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q) (hq' : IsProbDist q')
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) {R : ℝ} (hR : 0 < R)
    (hlt : ENNReal.ofReal R < cRatio fPlus fMinus p p' q q') :
    0 < distExpect q fPlus * distExpect p fMinus -
      R * (distExpect q' fMinus * distExpect p' fPlus) := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, _⟩
  let a := distExpect q fPlus
  let b := distExpect p fMinus
  let c := distExpect q' fMinus
  let d := distExpect p' fPlus
  have ha : 0 ≤ a := distExpect_nonneg hq.nonneg hfP
  have hb : 0 ≤ b := distExpect_nonneg hp.nonneg hfM
  have hc : 0 ≤ c := distExpect_nonneg hq'.nonneg hfM
  have hd : 0 ≤ d := distExpect_nonneg hp'.nonneg hfP
  rw [cRatio_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc] at hlt
  change ENNReal.ofReal R < ENNReal.ofReal (a * b) / ENNReal.ofReal (c * d) at hlt
  by_cases hcd : c * d ≤ 0
  · have hcd0 : c * d = 0 := le_antisymm hcd (mul_nonneg hc hd)
    rw [hcd0, ENNReal.ofReal_zero] at hlt
    have hab_pos : 0 < a * b := by
      by_contra hab0
      have hab_eq : a * b = 0 := le_antisymm (not_lt.mp hab0) (mul_nonneg ha hb)
      rw [hab_eq, ENNReal.ofReal_zero, ENNReal.zero_div] at hlt
      exact not_lt_zero hlt
    change 0 < a * b - R * (c * d)
    rw [hcd0, mul_zero, sub_zero]
    exact hab_pos
  · push Not at hcd
    rw [← ENNReal.ofReal_div_of_pos hcd, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le,
      lt_div_iff₀ hcd] at hlt
    change 0 < a * b - R * (c * d)
    linarith

private theorem ofReal_le_cRatio_perturbWeight_of_gap {X : Type*} [Fintype X]
    {fPlus fMinus p p' q q' : X → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q) (hq' : IsProbDist q')
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) {R μ η : ℝ}
    (hR : 0 < R) (hμ : 0 < μ)
    (hgap : μ ≤ distExpect q fPlus * distExpect p fMinus -
      R * (distExpect q' fMinus * distExpect p' fPlus))
    (hη_pos : 0 < η) (hη_le : η ≤ min (1 / 4) (μ / (12 * R + 1))) :
    ENNReal.ofReal R ≤
      cRatio (perturbWeight η fPlus) (perturbWeight η fMinus) p p' q q' := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, hsum⟩
  have hη_qtr : η ≤ 1 / 4 := (le_min_iff.mp hη_le).1
  have hη_mu : η ≤ μ / (12 * R + 1) := (le_min_iff.mp hη_le).2
  let a := distExpect q fPlus
  let b := distExpect p fMinus
  let c := distExpect q' fMinus
  let d := distExpect p' fPlus
  have ha0 : 0 ≤ a := distExpect_nonneg hq.nonneg hfP
  have hb0 : 0 ≤ b := distExpect_nonneg hp.nonneg hfM
  have hc0 : 0 ≤ c := distExpect_nonneg hq'.nonneg hfM
  have hc1 : c ≤ 1 := distExpect_le_of_le_const hq' fun x ↦ by linarith [hfP x, hsum x]
  have hd0 : 0 ≤ d := distExpect_nonneg hp'.nonneg hfP
  have hd1 : d ≤ 1 := distExpect_le_of_le_const hp' fun x ↦ by linarith [hfM x, hsum x]
  let fP' := perturbWeight η fPlus
  let fM' := perturbWeight η fMinus
  have hqP' : 0 < distExpect q fP' := by
    rw [distExpect_perturbWeight hq]; change 0 < (1 - 2 * η) * a + η; nlinarith
  have hq'M' : 0 < distExpect q' fM' := by
    rw [distExpect_perturbWeight hq']; change 0 < (1 - 2 * η) * c + η; nlinarith
  have hp'P' : 0 < distExpect p' fP' := by
    rw [distExpect_perturbWeight hp']; change 0 < (1 - 2 * η) * d + η; nlinarith
  rw [cRatio_eq_ofReal hqP'.le hq'M' hp'P']
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (mul_pos hq'M' hp'P')).mpr ?_)
  rw [distExpect_perturbWeight hq, distExpect_perturbWeight hp,
    distExpect_perturbWeight hq', distExpect_perturbWeight hp']
  change R * (((1 - 2 * η) * c + η) * ((1 - 2 * η) * d + η)) ≤
    ((1 - 2 * η) * a + η) * ((1 - 2 * η) * b + η)
  have h12R_pos : 0 < 12 * R + 1 := by linarith
  have h12R_eta : (12 * R + 1) * η ≤ μ := by
    have hmul := mul_le_mul_of_nonneg_left hη_mu h12R_pos.le
    rwa [mul_div_cancel₀ _ h12R_pos.ne'] at hmul
  have h_num : (1 - 2 * η) ^ 2 * (a * b) ≤ ((1 - 2 * η) * a + η) * ((1 - 2 * η) * b + η) := by
    have h_diff : ((1 - 2 * η) * a + η) * ((1 - 2 * η) * b + η) - (1 - 2 * η) ^ 2 * (a * b) =
        (1 - 2 * η) * η * (a + b) + η ^ 2 := by ring
    have h_nn : 0 ≤ (1 - 2 * η) * η * (a + b) + η ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith) hη_pos.le) (by linarith)) (sq_nonneg η)
    linarith
  have h_den : ((1 - 2 * η) * c + η) * ((1 - 2 * η) * d + η) ≤
      (1 - 2 * η) ^ 2 * (c * d) + 3 * η := by
    have h_diff : ((1 - 2 * η) * c + η) * ((1 - 2 * η) * d + η) - (1 - 2 * η) ^ 2 * (c * d) =
        (1 - 2 * η) * η * (c + d) + η ^ 2 := by ring
    have h1 : (1 - 2 * η) * (c + d) ≤ 2 := by nlinarith
    have h2 : (1 - 2 * η) * η * (c + d) ≤ 2 * η := by
      calc
        (1 - 2 * η) * η * (c + d) = ((1 - 2 * η) * (c + d)) * η := by ring
        _ ≤ 2 * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
    have h3 : η ^ 2 ≤ η := by nlinarith
    linarith
  have h_sq_ge : (1 / 4 : ℝ) ≤ (1 - 2 * η) ^ 2 := by nlinarith
  have h_gap' : μ ≤ a * b - R * (c * d) := hgap
  calc
    R * (((1 - 2 * η) * c + η) * ((1 - 2 * η) * d + η))
      ≤ R * ((1 - 2 * η) ^ 2 * (c * d) + 3 * η) := mul_le_mul_of_nonneg_left h_den hR.le
    _ = (1 - 2 * η) ^ 2 * (a * b) -
          ((1 - 2 * η) ^ 2 * (a * b - R * (c * d)) - 3 * R * η) := by ring
    _ ≤ (1 - 2 * η) ^ 2 * (a * b) := by
        have h_prod : (1 / 4 : ℝ) * μ ≤ (1 - 2 * η) ^ 2 * (a * b - R * (c * d)) :=
          mul_le_mul h_sq_ge h_gap' hμ.le (sq_nonneg _)
        linarith
    _ ≤ ((1 - 2 * η) * a + η) * ((1 - 2 * η) * b + η) := h_num

/-- Quantitative lower-semicontinuity of `gammaObj` under `perturbWeight`: if `0 < R` and
`ENNReal.ofReal R < gammaObj P0 P1 fPlus fMinus`, then there exists `μ > 0` (the minimum of
`𝔼_q[f_+] 𝔼_p[f_-] - R 𝔼_q[f_-] 𝔼_p[f_+]` on `P₀ × P₁`) such that for all
`0 < η ≤ min (1 / 4) (μ / (12 * R + 1))`,
`ENNReal.ofReal R ≤ gammaObj P0 P1 (perturbWeight η fPlus) (perturbWeight η fMinus)`. -/
theorem ofReal_le_gammaObj_perturbWeight {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {fPlus fMinus : X → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) {R : ℝ} (hR : 0 < R)
    (hlt : ENNReal.ofReal R < gammaObj P0 P1 fPlus fMinus) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ η : ℝ, 0 < η → η ≤ min (1 / 4) (μ / (12 * R + 1)) →
      ENNReal.ofReal R ≤ gammaObj P0 P1 (perturbWeight η fPlus) (perturbWeight η fMinus) := by
  let Φ : (X → ℝ) × (X → ℝ) → ℝ := fun pq ↦
    distExpect pq.2 fPlus * distExpect pq.1 fMinus -
      R * (distExpect pq.2 fMinus * distExpect pq.1 fPlus)
  have hcont : Continuous Φ :=
    (((continuous_distExpect_left fPlus).comp continuous_snd).mul
      ((continuous_distExpect_left fMinus).comp continuous_fst)).sub
      (continuous_const.mul
        (((continuous_distExpect_left fMinus).comp continuous_snd).mul
          ((continuous_distExpect_left fPlus).comp continuous_fst)))
  obtain ⟨⟨p₀, q₀⟩, hpq₀_mem, hpq₀_min⟩ := (hP0.isCompact.prod hP1.isCompact).exists_isMinOn
    (hP0.nonempty.prod hP1.nonempty) hcont.continuousOn
  rcases Set.mem_prod.mp hpq₀_mem with ⟨hp₀, hq₀⟩
  have hlt₀ : ENNReal.ofReal R < cRatio fPlus fMinus p₀ p₀ q₀ q₀ := by
    rw [gammaObj_def] at hlt
    rw [cRatio_diag]
    exact hlt.trans_le ((biInf_le _ hp₀).trans (biInf_le _ hq₀))
  have hμ_pos : 0 < Φ (p₀, q₀) :=
    gap_pos_of_ofReal_lt_cRatio (hP0.isProbDist hp₀) (hP0.isProbDist hp₀)
      (hP1.isProbDist hq₀) (hP1.isProbDist hq₀) hfg hR hlt₀
  refine ⟨Φ (p₀, q₀), hμ_pos, fun η hη_pos hη_le ↦ ?_⟩
  rw [gammaObj_def]
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
  rw [← cRatio_diag]
  have hpq_mem : (p, q) ∈ P0 ×ˢ P1 := Set.mem_prod.mpr ⟨hp, hq⟩
  have hgap : Φ (p₀, q₀) ≤ distExpect q fPlus * distExpect p fMinus -
      R * (distExpect q fMinus * distExpect p fPlus) :=
    hpq₀_min hpq_mem
  exact ofReal_le_cRatio_perturbWeight_of_gap (hP0.isProbDist hp) (hP0.isProbDist hp)
    (hP1.isProbDist hq) (hP1.isProbDist hq) hfg hR hμ_pos hgap hη_pos hη_le

/-- Quantitative lower-semicontinuity of `cObj` under `perturbWeight`: if `0 < R` and
`ENNReal.ofReal R < cObj P0 P1 fPlus fMinus`, then there exists `μ > 0` such that for all
`0 < η ≤ min (1 / 4) (μ / (12 * R + 1))`,
`ENNReal.ofReal R ≤ cObj P0 P1 (perturbWeight η fPlus) (perturbWeight η fMinus)`. -/
theorem ofReal_le_cObj_perturbWeight {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {fPlus fMinus : X → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) {R : ℝ} (hR : 0 < R)
    (hlt : ENNReal.ofReal R < cObj P0 P1 fPlus fMinus) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ η : ℝ, 0 < η → η ≤ min (1 / 4) (μ / (12 * R + 1)) →
      ENNReal.ofReal R ≤ cObj P0 P1 (perturbWeight η fPlus) (perturbWeight η fMinus) := by
  let Ψ : ((X → ℝ) × (X → ℝ)) × ((X → ℝ) × (X → ℝ)) → ℝ := fun z ↦
    distExpect z.2.1 fPlus * distExpect z.1.1 fMinus -
      R * (distExpect z.2.2 fMinus * distExpect z.1.2 fPlus)
  have hcont : Continuous Ψ :=
    (((continuous_distExpect_left fPlus).comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_distExpect_left fMinus).comp (continuous_fst.comp continuous_fst))).sub
      (continuous_const.mul
        (((continuous_distExpect_left fMinus).comp (continuous_snd.comp continuous_snd)).mul
          ((continuous_distExpect_left fPlus).comp (continuous_snd.comp continuous_fst))))
  let K := (P0 ×ˢ P0) ×ˢ (P1 ×ˢ P1)
  have hK_comp : IsCompact K :=
    (hP0.isCompact.prod hP0.isCompact).prod (hP1.isCompact.prod hP1.isCompact)
  have hK_ne : K.Nonempty :=
    (hP0.nonempty.prod hP0.nonempty).prod (hP1.nonempty.prod hP1.nonempty)
  obtain ⟨⟨⟨p₀, p₀'⟩, ⟨q₀, q₀'⟩⟩, hz₀_mem, hz₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  rcases Set.mem_prod.mp hz₀_mem with ⟨hpp₀, hqq₀⟩
  rcases Set.mem_prod.mp hpp₀ with ⟨hp₀, hp₀'⟩
  rcases Set.mem_prod.mp hqq₀ with ⟨hq₀, hq₀'⟩
  have hlt₀ : ENNReal.ofReal R < cRatio fPlus fMinus p₀ p₀' q₀ q₀' := by
    rw [cObj_def] at hlt
    exact hlt.trans_le ((((biInf_le _ hp₀).trans (biInf_le _ hp₀')).trans (biInf_le _ hq₀)).trans
      (biInf_le _ hq₀'))
  have hμ_pos : 0 < Ψ ((p₀, p₀'), (q₀, q₀')) :=
    gap_pos_of_ofReal_lt_cRatio (hP0.isProbDist hp₀) (hP0.isProbDist hp₀')
      (hP1.isProbDist hq₀) (hP1.isProbDist hq₀') hfg hR hlt₀
  refine ⟨Ψ ((p₀, p₀'), (q₀, q₀')), hμ_pos, fun η hη_pos hη_le ↦ ?_⟩
  rw [cObj_def]
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
  have hz_mem : ((p, p'), (q, q')) ∈ K :=
    Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨hp, hp'⟩, Set.mem_prod.mpr ⟨hq, hq'⟩⟩
  have hgap : Ψ ((p₀, p₀'), (q₀, q₀')) ≤ distExpect q fPlus * distExpect p fMinus -
      R * (distExpect q' fMinus * distExpect p' fPlus) :=
    hz₀_min hz_mem
  exact ofReal_le_cRatio_perturbWeight_of_gap (hP0.isProbDist hp) (hP0.isProbDist hp')
    (hP1.isProbDist hq) (hP1.isProbDist hq') hfg hR hμ_pos hgap hη_pos hη_le

/-- Right-continuity at `0` of the `η`-lower-bounded adversarial ratio:
`lim_{η → 0⁺} advGammaEta P0 P1 η = advGamma P0 P1`. -/
theorem tendsto_advGammaEta {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    Tendsto (fun η : ℝ ↦ advGammaEta P0 P1 η) (𝓝[>] 0) (𝓝 (advGamma P0 P1)) := by
  have h_le : ∀ η : ℝ, advGammaEta P0 P1 η ≤ advGamma P0 P1 := fun η ↦ by
    rw [advGamma_def]
    exact iSup₂_le fun fg hfg ↦
      le_biSup (fun fg : (X → ℝ) × (X → ℝ) ↦ gammaObj P0 P1 fg.1 fg.2)
        (mem_validWeightPairsEta_iff.mp hfg).1
  have h_ge1 : ∀ η : ℝ, η ≤ 1 / 2 → 1 ≤ advGammaEta P0 P1 η := fun η hη ↦ by
    have hmem : ((fun _ : X ↦ (1 / 2 : ℝ)), (fun _ : X ↦ (1 / 2 : ℝ))) ∈
        validWeightPairsEta X η :=
      mem_validWeightPairsEta_iff.mpr ⟨half_pair_mem_validWeightPairs X,
        fun _ ↦ hη, fun _ ↦ hη⟩
    refine le_trans ?_
      (le_biSup (fun fg : (X → ℝ) × (X → ℝ) ↦ gammaObj P0 P1 fg.1 fg.2) hmem)
    rw [gammaObj_def]
    refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
    have hc_pos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2)) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    rw [gammaRatio_def, ennrealExpect_const (hP1.isProbDist hq),
      ennrealExpect_const (hP0.isProbDist hp),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (ENNReal.div_self hc_pos.ne' ENNReal.ofReal_ne_top).ge
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦
    Filter.Eventually.of_forall fun η ↦ (h_le η).trans_lt hb⟩
  by_cases hb1 : b < 1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    exact hb1.trans_le (h_ge1 η hη.2.le)
  · push Not at hb1
    have hb_ne_top : b ≠ ⊤ := (hb.trans_le le_top).ne_top
    have hb_toReal_ge1 : 1 ≤ b.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hb_ne_top hb1
    obtain ⟨R, hR_pos, hbR, hR_lt⟩ :
        ∃ R : ℝ, 0 < R ∧ b < ENNReal.ofReal R ∧ ENNReal.ofReal R < advGamma P0 P1 := by
      by_cases htop : advGamma P0 P1 = ⊤
      · have hpos : 0 < b.toReal + 1 := by linarith
        have h1 : b.toReal < b.toReal + 1 := by linarith
        refine ⟨b.toReal + 1, hpos, ?_, htop ▸ ENNReal.ofReal_lt_top⟩
        conv_lhs => rw [← ENNReal.ofReal_toReal hb_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr h1
      · have hlt_real : b.toReal < (advGamma P0 P1).toReal :=
          (ENNReal.toReal_lt_toReal hb_ne_top htop).mpr hb
        have hpos_mid : 0 < (b.toReal + (advGamma P0 P1).toReal) / 2 := by linarith
        have hpos_top : 0 < (advGamma P0 P1).toReal := by linarith
        have h1 : b.toReal < (b.toReal + (advGamma P0 P1).toReal) / 2 := by linarith
        have h2 : (b.toReal + (advGamma P0 P1).toReal) / 2 < (advGamma P0 P1).toReal := by linarith
        refine ⟨(b.toReal + (advGamma P0 P1).toReal) / 2, hpos_mid, ?_, ?_⟩
        · conv_lhs => rw [← ENNReal.ofReal_toReal hb_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_mid).mpr h1
        · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_top).mpr h2
    rw [advGamma_def, lt_iSup_iff] at hR_lt
    rcases hR_lt with ⟨fg, hR_lt⟩
    rw [lt_iSup_iff] at hR_lt
    rcases hR_lt with ⟨hfg, hR_lt⟩
    obtain ⟨μ, hμ_pos, hμ⟩ := ofReal_le_gammaObj_perturbWeight hP0 hP1 hfg hR_pos hR_lt
    let η₀ : ℝ := min (1 / 4) (μ / (12 * R + 1))
    have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (div_pos hμ_pos (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η hη
    have hη_le_half : η ≤ 1 / 2 := hη.2.le.trans ((min_le_left _ _).trans (by norm_num))
    have hmem := perturbWeight_mem_validWeightPairsEta hfg hη.1.le hη_le_half
    exact hbR.trans_le ((hμ η hη.1 hη.2.le).trans
      (le_biSup (fun fg' : (X → ℝ) × (X → ℝ) ↦ gammaObj P0 P1 fg'.1 fg'.2) hmem))

private theorem minimaxRisk_le_of_lt_cObj_gammaObj {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {S : ℕ} (hS : 3 ≤ S) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {RC RG : ℝ} (hRC : 0 < RC) (hRG : 0 < RG)
    (hltC : ENNReal.ofReal RC < cObj P0 P1 fPlusC fMinusC)
    (hltG : ENNReal.ofReal RG < gammaObj P0 P1 fPlusG fMinusG) :
    minimaxRisk P0 P1 S ≤ 1 / (1 + Real.sqrt (RC * RG ^ (S - 2))) := by
  obtain ⟨μC, hμC_pos, hμC⟩ := ofReal_le_cObj_perturbWeight hP0 hP1 hC hRC hltC
  obtain ⟨μG, hμG_pos, hμG⟩ := ofReal_le_gammaObj_perturbWeight hP0 hP1 hG hRG hltG
  let ηC : ℝ := min (1 / 4) (μC / (12 * RC + 1))
  let ηG : ℝ := min (1 / 4) (μG / (12 * RG + 1))
  let η : ℝ := min ηC ηG
  have hη_pos : 0 < η := lt_min
    (lt_min (by norm_num) (div_pos hμC_pos (by linarith)))
    (lt_min (by norm_num) (div_pos hμG_pos (by linarith)))
  have hη_qtr : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_half : η ≤ 1 / 2 := hη_qtr.trans (by norm_num)
  let fPC' := perturbWeight η fPlusC
  let fMC' := perturbWeight η fMinusC
  let fPG' := perturbWeight η fPlusG
  let fMG' := perturbWeight η fMinusG
  have hC'_eta := perturbWeight_mem_validWeightPairsEta hC hη_pos.le hη_half
  have hG'_eta := perturbWeight_mem_validWeightPairsEta hG hη_pos.le hη_half
  rcases mem_validWeightPairsEta_iff.mp hC'_eta with ⟨hC', hfPC', hfMC'⟩
  rcases mem_validWeightPairsEta_iff.mp hG'_eta with ⟨hG', hfPG', hfMG'⟩
  have hC0_pos : 0 < paramC0 P0 fPC' fMC' :=
    lt_of_lt_of_le hη_pos (exists_mem_eq_paramC0 hP0 hC' hη_pos hfPC' hfMC').1
  have hC1_pos : 0 < paramC1 P1 fPC' fMC' := by
    rw [paramC1_eq_paramC0_swap]
    exact lt_of_lt_of_le hη_pos
      (exists_mem_eq_paramC0 hP1 (validWeightPairs_swap hC') hη_pos hfMC' hfPC').1
  have hγ0_pos : 0 < paramGamma0 P0 fPG' fMG' :=
    lt_of_lt_of_le hη_pos (exists_mem_eq_paramGamma0 hP0 hG' hη_pos hfPG' hfMG').1
  have hγ1_pos : 0 < paramGamma1 P1 fPG' fMG' := by
    rw [paramGamma1_eq_paramGamma0_swap]
    exact lt_of_lt_of_le hη_pos
      (exists_mem_eq_paramGamma0 hP1 (validWeightPairs_swap hG') hη_pos hfMG' hfPG').1
  have hρ0_pos : 0 < rho0Plus P0 fPC' :=
    lt_of_lt_of_le hη_pos (eta_le_rho0Plus hP0 hC' hfPC').1
  have hρ1_pos : 0 < rho1Minus P1 fMC' := by
    rw [rho1Minus_eq_rho0Plus_swap]
    exact lt_of_lt_of_le hη_pos (eta_le_rho0Plus hP1 (validWeightPairs_swap hC') hfMC').1
  have h_base := minimaxRisk_le_of_pos_params hS hP0 hP1 hC' hG' hη_pos hη_half hfPG' hfMG'
    hC0_pos hC1_pos hγ0_pos hγ1_pos hρ0_pos hρ1_pos
  have hRC_le : RC ≤ paramC1 P1 fPC' fMC' * paramC0 P0 fPC' fMC' := by
    have h1 := hμC η hη_pos (min_le_left _ _)
    rw [← ofReal_paramC1_mul_paramC0_eq_cObj hP0 hP1 hC' hη_pos hfPC' hfMC'] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hC1_pos hC0_pos).le).mp h1
  have hRG_le : RG ≤ paramGamma1 P1 fPG' fMG' * paramGamma0 P0 fPG' fMG' := by
    have h1 := hμG η hη_pos (min_le_right _ _)
    rw [← ofReal_paramGamma1_mul_paramGamma0_eq_gammaObj hP0 hP1 hG' hη_pos hfPG' hfMG'] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hγ1_pos hγ0_pos).le).mp h1
  have h_prod_le : RC * RG ^ (S - 2) ≤
      paramC1 P1 fPC' fMC' * paramC0 P0 fPC' fMC' *
        (paramGamma1 P1 fPG' fMG' * paramGamma0 P0 fPG' fMG') ^ (S - 2) :=
    mul_le_mul hRC_le (pow_le_pow_left₀ hRG.le hRG_le _) (pow_nonneg hRG.le _)
      (mul_pos hC1_pos hC0_pos).le
  have h_sqrt_le := Real.sqrt_le_sqrt h_prod_le
  exact h_base.trans (one_div_le_one_div_of_le
    (by linarith [Real.sqrt_nonneg (RC * RG ^ (S - 2))]) (by linarith))

private theorem le_zero_of_forall_pos_le_inv_one_add_sqrt {x : ℝ}
    (hx : ∀ M : ℝ, 0 < M → x ≤ 1 / (1 + Real.sqrt M)) : x ≤ 0 := by
  by_contra h_pos
  push Not at h_pos
  let M : ℝ := (1 / x) ^ 2 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hsqrt_gt : 1 / x < Real.sqrt M := by
    rw [← Real.sqrt_sq (one_div_pos.mpr h_pos).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [M]; linarith)
  have h_le := hx M hM_pos
  have h_den : 1 < x * (1 + Real.sqrt M) := by
    have := mul_lt_mul_of_pos_left hsqrt_gt h_pos
    rw [mul_one_div_cancel h_pos.ne'] at this
    linarith
  have h_mul := (le_div_iff₀ (by linarith [Real.sqrt_nonneg M])).mp h_le
  linarith

private theorem le_inv_one_add_sqrt_of_lt_family {x c₀ g₀ : ℝ} {k : ℕ}
    (h_lt : ∀ t : ℝ, 0 < t → t < 1 → x ≤ 1 / (1 + Real.sqrt ((t * c₀) * (t * g₀) ^ k))) :
    x ≤ 1 / (1 + Real.sqrt (c₀ * g₀ ^ k)) := by
  let f : ℝ → ℝ := fun t ↦ 1 / (1 + Real.sqrt ((t * c₀) * (t * g₀) ^ k))
  have hcont : ContinuousAt f 1 := by
    refine continuousAt_const.div
      (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp ?_))
      (by linarith [Real.sqrt_nonneg ((1 * c₀) * (1 * g₀) ^ k)])
    exact (continuousAt_id.mul continuousAt_const).mul
      ((continuousAt_id.mul continuousAt_const).pow k)
  by_contra h_gt
  push Not at h_gt
  have hf1 : f 1 = 1 / (1 + Real.sqrt (c₀ * g₀ ^ k)) := by dsimp [f]; simp
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (x - f 1)
    (by rw [hf1]; linarith)
  let t : ℝ := 1 - min (1 / 2) (δ / 2)
  have ht0 : 0 < t := by dsimp [t]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have ht1 : t < 1 := by
    dsimp [t]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)]
  have hdist : dist t 1 < δ := by
    dsimp [t]; rw [Real.dist_eq]
    have h_abs : |1 - min (1 / 2) (δ / 2) - 1| = min (1 / 2) (δ / 2) := by
      rw [sub_sub_cancel_left, abs_neg,
        abs_of_pos (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos))]
    rw [h_abs]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
  have hf_dist := hδ_ball hdist
  rw [Real.dist_eq] at hf_dist
  have hft_lt : f t < x := by linarith [(abs_lt.mp hf_dist).2]
  exact not_le_of_gt hft_lt (h_lt t ht0 ht1)

private theorem exists_pos_ofReal_lt {z : ℝ≥0∞} (hz : 0 < z) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < z := by
  by_cases htop : z = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hpos : 0 < z.toReal := ENNReal.toReal_pos hz.ne' htop
    have hlt : z.toReal / 2 < z.toReal := by linarith
    refine ⟨z.toReal / 2, by linarith, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt

/-- Fixed-weight achievability bound for `3 ≤ S` and any valid weight pairs
`(fPlusC, fMinusC), (fPlusG, fMinusG) ∈ validWeightPairs X`. -/
theorem minimaxRisk_le_fixedWeights {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {S : ℕ} (hS : 3 ≤ S)
    {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) :
    minimaxRisk P0 P1 S ≤
      ((1 + (cObj P0 P1 fPlusC fMinusC *
        (gammaObj P0 P1 fPlusG fMinusG) ^ (S - 2)) ^ (1 / 2 : ℝ))⁻¹).toReal := by
  let c := cObj P0 P1 fPlusC fMinusC
  let g := gammaObj P0 P1 fPlusG fMinusG
  let w := c * g ^ (S - 2)
  change minimaxRisk P0 P1 S ≤ ((1 + w ^ (1 / 2 : ℝ))⁻¹).toReal
  by_cases hw0 : w = 0
  · rw [hw0, ENNReal.zero_rpow_of_pos (by norm_num), add_zero, inv_one, ENNReal.toReal_one]
    exact minimaxRisk_le_one hP0.nonempty hP1.nonempty hP0.subset_probSimplex
      hP1.subset_probSimplex (by omega)
  · have hc_ne0 : c ≠ 0 := fun hc0 ↦ hw0 (by dsimp [w]; rw [hc0, zero_mul])
    have hg_pow_ne0 : g ^ (S - 2) ≠ 0 := fun hg0 ↦ hw0 (by dsimp [w]; rw [hg0, mul_zero])
    have hg_ne0 : g ≠ 0 := fun hg0 ↦ hg_pow_ne0 (by rw [hg0, zero_pow (by omega)])
    by_cases hw_top : w = ⊤
    · rw [hw_top, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.inv_top,
        ENNReal.toReal_zero]
      refine le_zero_of_forall_pos_le_inv_one_add_sqrt fun M hM ↦ ?_
      by_cases hc_top : c = ⊤
      · obtain ⟨RG, hRG_pos, hRG_lt⟩ := exists_pos_ofReal_lt (pos_iff_ne_zero.mpr hg_ne0)
        let RC : ℝ := M / RG ^ (S - 2)
        have hRC_pos : 0 < RC := div_pos hM (pow_pos hRG_pos _)
        have hltC : ENNReal.ofReal RC < c := hc_top ▸ ENNReal.ofReal_lt_top
        have h := minimaxRisk_le_of_lt_cObj_gammaObj hP0 hP1 hS hC hG hRC_pos hRG_pos hltC hRG_lt
        have h_eq : RC * RG ^ (S - 2) = M := div_mul_cancel₀ M (pow_pos hRG_pos _).ne'
        rwa [h_eq] at h
      · have hg_top : g = ⊤ := by
          by_contra hg_ntop
          exact absurd hw_top (ENNReal.mul_ne_top hc_top (ENNReal.pow_ne_top hg_ntop))
        obtain ⟨RC, hRC_pos, hRC_lt⟩ := exists_pos_ofReal_lt (pos_iff_ne_zero.mpr hc_ne0)
        let RG : ℝ := M / RC + 1
        have hRG_gt1 : 1 < RG := by dsimp [RG]; linarith [div_pos hM hRC_pos]
        have hRG_pos : 0 < RG := by linarith
        have hltG : ENNReal.ofReal RG < g := hg_top ▸ ENNReal.ofReal_lt_top
        have h := minimaxRisk_le_of_lt_cObj_gammaObj hP0 hP1 hS hC hG hRC_pos hRG_pos hRC_lt hltG
        have hpow_ge : RG ≤ RG ^ (S - 2) := by
          simpa using pow_le_pow_right₀ hRG_gt1.le (show 1 ≤ S - 2 by omega)
        have hM_le : M ≤ RC * RG ^ (S - 2) := by
          calc
            M ≤ RC * RG := by
              dsimp [RG]; rw [mul_add, mul_div_cancel₀ M hRC_pos.ne']; linarith
            _ ≤ RC * RG ^ (S - 2) := mul_le_mul_of_nonneg_left hpow_ge hRC_pos.le
        exact h.trans (one_div_le_one_div_of_le (by linarith [Real.sqrt_nonneg M])
          (by linarith [Real.sqrt_le_sqrt hM_le]))
    · have hc_ntop : c ≠ ⊤ := fun htop ↦
        hw_top (by dsimp [w]; rw [htop, ENNReal.top_mul hg_pow_ne0])
      have hg_ntop : g ≠ ⊤ := fun htop ↦ hw_top (by
        dsimp [w]; rw [htop, ENNReal.top_pow (by omega), ENNReal.mul_top hc_ne0])
      rw [inv_one_add_rpow_toReal_eq_rpow hw_top (by norm_num), ← Real.sqrt_eq_rpow]
      have hw_toReal : w.toReal = c.toReal * g.toReal ^ (S - 2) := by
        dsimp [w]; rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
      rw [hw_toReal]
      have hc₀_pos : 0 < c.toReal := ENNReal.toReal_pos hc_ne0 hc_ntop
      have hg₀_pos : 0 < g.toReal := ENNReal.toReal_pos hg_ne0 hg_ntop
      refine le_inv_one_add_sqrt_of_lt_family fun t ht0 ht1 ↦ ?_
      have hltC_real : t * c.toReal < c.toReal := by nlinarith
      have hltC : ENNReal.ofReal (t * c.toReal) < c := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hc_ntop]
        exact (ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr hltC_real
      have hltG_real : t * g.toReal < g.toReal := by nlinarith
      have hltG : ENNReal.ofReal (t * g.toReal) < g := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hg_ntop]
        exact (ENNReal.ofReal_lt_ofReal_iff hg₀_pos).mpr hltG_real
      exact minimaxRisk_le_of_lt_cObj_gammaObj hP0 hP1 hS hC hG
        (mul_pos ht0 hc₀_pos) (mul_pos ht0 hg₀_pos) hltC hltG

/-! ### Section 2: Two-State (`S = 2`) Detector Bound and Main Achievability Upper Bound -/

/-- The `2`-state randomized FSM detector on `Fin 2` parameterized by boundary weights
`(f_+^C, f_-^C)` and `(δ, κ)`, with decision rule `Ĥ(1) = 1` and `Ĥ(0) = 0`. -/
def achievabilityDetectorTwo {X : Type*} (fPlusC fMinusC : X → ℝ)
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) (init : Fin 2) : Detector 2 X where
  trans := achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ
  trans_nonneg := achievabilityTrans_nonneg 2 hC
    (mem_validWeightPairs_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩)
    hδ_nonneg hδ_le hκ_nonneg hκδ_le
  trans_sum_eq_one s x := by
    fin_cases s <;> simp [Fin.sum_univ_two, achievabilityTrans_def]
  decide s := if s.val = 1 then 1 else 0
  init := init

@[simp]
theorem achievabilityDetectorTwo_trans {X : Type*} (fPlusC fMinusC : X → ℝ)
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) (init : Fin 2) :
    (achievabilityDetectorTwo fPlusC fMinusC hC δ κ hδ_nonneg hδ_le hκ_nonneg hκδ_le init).trans =
      achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ := by rfl

@[simp]
theorem achievabilityDetectorTwo_decide {X : Type*} (fPlusC fMinusC : X → ℝ)
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) (init s : Fin 2) :
    (achievabilityDetectorTwo fPlusC fMinusC hC δ κ hδ_nonneg hδ_le hκ_nonneg hκδ_le init).decide
      s = if s.val = 1 then 1 else 0 := by rfl

@[simp]
theorem achievabilityDetectorTwo_init {X : Type*} (fPlusC fMinusC : X → ℝ)
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) (init : Fin 2) :
    (achievabilityDetectorTwo fPlusC fMinusC hC δ κ hδ_nonneg hδ_le hκ_nonneg hκδ_le init).init =
      init := by rfl

private noncomputable def potentialVTwo (δ κ C0 ρ0Plus : ℝ) (s : Fin 2) : ℝ :=
  if s.val = 0 then 1 else 1 / (δ * ρ0Plus) - κ * C0

private noncomputable def tildeMTermTwo (κ C0 : ℝ) (t : Fin 2) : ℝ :=
  if t.val = 0 then 1 else -(κ * C0)

private noncomputable def processMTwo {X : Type*} (δ κ C0 ρ0Plus : ℝ) (n : ℕ)
    (h : History 2 X n) : ℝ :=
  cumulativeStateSum (tildeMTermTwo κ C0) n h - potentialVTwo δ κ C0 ρ0Plus (h.2 (Fin.last n))

private theorem branchAsymptoticError_achievabilityDetectorTwo_zero_le {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin 2) (A0 : AdvStrategy 2 X P0) :
    branchAsymptoticError
      (achievabilityDetectorTwo fPlusC fMinusC hC δ κ hδ_pos.le hδ_le hκ_nonneg hκδ_le init)
      A0 0 ≤ 1 / (1 + κ * paramC0 P0 fPlusC fMinusC) := by
  let D := achievabilityDetectorTwo fPlusC fMinusC hC δ κ hδ_pos.le hδ_le hκ_nonneg hκδ_le init
  let C0 := paramC0 P0 fPlusC fMinusC
  let ρ0Plus := rho0Plus P0 fPlusC
  have hC0_nn : 0 ≤ C0 := paramC0_nonneg hP0.subset_probSimplex hC
  have h1R_pos : 0 < 1 + κ * C0 := by positivity
  have h_drift : ∀ n (h₀ : History 2 X n),
      0 ≤ ∑ x : X, ∑ t : Fin 2,
        A0.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (processMTwo δ κ C0 ρ0Plus (n + 1) (historySnoc h₀ x t) -
            processMTwo δ κ C0 ρ0Plus n h₀) := by
    intro n h₀
    let s := h₀.2 (Fin.last n)
    let p := A0.chooseDist n h₀
    have hp_mem : p ∈ P0 := A0.chooseDist_mem n h₀
    have hp_prob : IsProbDist p := hP0.isProbDist hp_mem
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hρ0_ne : ρ0Plus ≠ 0 := hρ0_pos.ne'
    have h_step : ∀ x (t : Fin 2),
        processMTwo δ κ C0 ρ0Plus (n + 1) (historySnoc h₀ x t) -
          processMTwo δ κ C0 ρ0Plus n h₀ =
        tildeMTermTwo κ C0 t - potentialVTwo δ κ C0 ρ0Plus t + potentialVTwo δ κ C0 ρ0Plus s :=
      fun x t ↦ by
        unfold processMTwo; rw [cumulativeStateSum_historySnoc, historySnoc_snd_last]; ring
    simp_rw [h_step, Fin.sum_univ_two]
    dsimp [D]; rw [achievabilityDetectorTwo_trans]
    change 0 ≤ ∑ x : X,
      (p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ s x 0 *
          (tildeMTermTwo κ C0 0 - potentialVTwo δ κ C0 ρ0Plus 0 +
            potentialVTwo δ κ C0 ρ0Plus s) +
        p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ s x 1 *
          (tildeMTermTwo κ C0 1 - potentialVTwo δ κ C0 ρ0Plus 1 +
            potentialVTwo δ κ C0 ρ0Plus s))
    have hs_cases : s = 0 ∨ s = 1 := by
      rcases Nat.eq_zero_or_pos s.val with hs0 | _
      · exact Or.inl (Fin.ext hs0)
      · exact Or.inr (Fin.ext (by have := s.isLt; omega))
    rcases hs_cases with hs | hs <;> rw [hs]
    · have h_inner :
          (∑ x : X,
            (p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ 0 x 0 *
                (tildeMTermTwo κ C0 0 - potentialVTwo δ κ C0 ρ0Plus 0 +
                  potentialVTwo δ κ C0 ρ0Plus 0) +
              p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ 0 x 1 *
                (tildeMTermTwo κ C0 1 - potentialVTwo δ κ C0 ρ0Plus 1 +
                  potentialVTwo δ κ C0 ρ0Plus 0))) =
          (ρ0Plus - distExpect p fPlusC) / ρ0Plus := by
        simp only [achievabilityTrans_def, tildeMTermTwo, potentialVTwo, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        calc
          (∑ x : X, (p x * (1 - δ * fPlusC x) * (1 - 1 + 1) +
              p x * (δ * fPlusC x) * (-(κ * C0) - (1 / (δ * ρ0Plus) - κ * C0) + 1)))
            = ∑ x : X, (p x - (1 / ρ0Plus) * (p x * fPlusC x)) :=
              sum_congr rfl fun _ _ ↦ by field_simp; ring
          _ = 1 - (1 / ρ0Plus) * distExpect p fPlusC := by
              rw [sum_sub_distrib, hp_prob.sum_eq_one, ← mul_sum, ← distExpect_def]
          _ = (ρ0Plus - distExpect p fPlusC) / ρ0Plus := by field_simp
      rw [h_inner]
      exact div_nonneg (sub_nonneg.mpr (distExpect_le_rho0Plus hP0.subset_probSimplex hC hp_mem))
        hρ0_pos.le
    · have h_inner :
          (∑ x : X,
            (p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ 1 x 0 *
                (tildeMTermTwo κ C0 0 - potentialVTwo δ κ C0 ρ0Plus 0 +
                  potentialVTwo δ κ C0 ρ0Plus 1) +
              p x * achievabilityTrans 2 fPlusC fMinusC 0 0 δ κ 1 x 1 *
                (tildeMTermTwo κ C0 1 - potentialVTwo δ κ C0 ρ0Plus 1 +
                  potentialVTwo δ κ C0 ρ0Plus 1))) =
          (κ / ρ0Plus) * (distExpect p fMinusC - C0 * ρ0Plus) := by
        simp only [achievabilityTrans_def, tildeMTermTwo, potentialVTwo, Fin.val_zero, Fin.val_one,
          one_ne_zero, show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, ↓reduceIte]
        calc
          (∑ x : X, (p x * (κ * δ * fMinusC x) * (1 - 1 + (1 / (δ * ρ0Plus) - κ * C0)) +
              p x * (1 - κ * δ * fMinusC x) *
                (-(κ * C0) - (1 / (δ * ρ0Plus) - κ * C0) + (1 / (δ * ρ0Plus) - κ * C0))))
            = ∑ x : X, ((κ / ρ0Plus) * (p x * fMinusC x) - (κ * C0) * p x) :=
              sum_congr rfl fun _ _ ↦ by field_simp; ring
          _ = (κ / ρ0Plus) * distExpect p fMinusC - (κ * C0) * 1 := by
              rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← distExpect_def, hp_prob.sum_eq_one]
          _ = (κ / ρ0Plus) * (distExpect p fMinusC - C0 * ρ0Plus) := by field_simp
      rw [h_inner]
      exact mul_nonneg (div_nonneg hκ_nonneg hρ0_pos.le)
        (sub_nonneg.mpr (paramC0_mul_rho0Plus_le hP0 hC hp_mem))
  let V := potentialVTwo δ κ C0 ρ0Plus
  let KV : ℝ := 2 * ∑ s : Fin 2, |V s|
  have h_tend : Tendsto (fun n : ℕ ↦ 1 / (1 + κ * C0) + (KV / (1 + κ * C0)) / (n : ℝ)) atTop
      (𝓝 (1 / (1 + κ * C0))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast (KV / (1 + κ * C0)))
  refine branchAsymptoticError_le_of_tendsto D hP0.subset_probSimplex A0 0 h_tend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_global := sum_trajectoryProb_zero_le_of_drift_nonneg D hP0.subset_probSimplex A0
    (processMTwo δ κ C0 ρ0Plus) h_drift n
  have h0 : processMTwo δ κ C0 ρ0Plus 0 ((Fin.elim0, fun _ ↦ D.init) : History 2 X 0) = -V init :=
    by unfold processMTwo; simp [D, V]
  have hn_exp :
      (∑ h : History 2 X n, trajectoryProb D A0 n h * processMTwo δ κ C0 ρ0Plus n h) =
      (∑ h : History 2 X n,
        trajectoryProb D A0 n h * cumulativeStateSum (tildeMTermTwo κ C0) n h) -
        ∑ s : Fin 2, stateProb D A0 n s * V s := by
    unfold processMTwo; dsimp only [V]
    simp_rw [mul_sub, sum_sub_distrib, sum_trajectoryProb_state_fun]
  rw [h0, hn_exp] at h_global
  have h_div :
      0 ≤ (1 / (n : ℝ)) * (∑ h : History 2 X n,
            trajectoryProb D A0 n h * cumulativeStateSum (tildeMTermTwo κ C0) n h) +
          (V init - ∑ s : Fin 2, stateProb D A0 n s * V s) / (n : ℝ) := by
    have h1 := mul_nonneg (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity) (sub_nonneg.mpr h_global)
    have h2 : (1 / (n : ℝ)) *
        (((∑ h : History 2 X n,
            trajectoryProb D A0 n h * cumulativeStateSum (tildeMTermTwo κ C0) n h) -
          ∑ s : Fin 2, stateProb D A0 n s * V s) - -V init) =
        (1 / (n : ℝ)) * (∑ h : History 2 X n,
          trajectoryProb D A0 n h * cumulativeStateSum (tildeMTermTwo κ C0) n h) +
          (V init - ∑ s : Fin 2, stateProb D A0 n s * V s) / (n : ℝ) := by ring
    rwa [h2] at h1
  rw [cesaro_expect_cumulativeStateSum D hP0.subset_probSimplex A0 (tildeMTermTwo κ C0) n,
    Fin.sum_univ_two] at h_div
  simp only [tildeMTermTwo, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, mul_one] at h_div
  have h_pot : (V init - ∑ s : Fin 2, stateProb D A0 n s * V s) / (n : ℝ) ≤ KV / (n : ℝ) :=
    div_le_div_of_nonneg_right
      ((le_abs_self _).trans
        (potential_diff_le_two_sum_abs D hP0.subset_probSimplex A0 V init n))
      (Nat.cast_nonneg n)
  have h_sum1 : cesaroStateProb D A0 n 0 + cesaroStateProb D A0 n 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_cesaroStateProb_eq_one D hP0.subset_probSimplex A0 hn
  have h_err_eq : cesaroErrorProb D A0 0 n = cesaroStateProb D A0 n 1 := by
    rw [cesaroErrorProb_eq_sum_cesaroStateProb, Fin.sum_univ_two]
    simp [D]
  have h_mul_le : (1 + κ * C0) * cesaroStateProb D A0 n 1 ≤ 1 + KV / (n : ℝ) := by linarith
  rw [← h_err_eq] at h_mul_le
  rw [← le_div_iff₀' h1R_pos] at h_mul_le
  have h_rhs : (1 + KV / (n : ℝ)) / (1 + κ * C0) =
      1 / (1 + κ * C0) + (KV / (1 + κ * C0)) / (n : ℝ) := by ring
  rwa [h_rhs] at h_mul_le

/-- Two-state (`S = 2`) boundary detector risk bound:
`minimaxRisk P0 P1 2 ≤ ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal`. -/
theorem minimaxRisk_two_le_advC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    minimaxRisk P0 P1 2 ≤ ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal := by
  have h_lt : ∀ RC : ℝ, 0 < RC → ENNReal.ofReal RC < advC P0 P1 →
      minimaxRisk P0 P1 2 ≤ 1 / (1 + Real.sqrt RC) := by
    intro RC hRC hlt
    rw [advC_def, lt_iSup_iff] at hlt
    rcases hlt with ⟨fg, hlt⟩
    rw [lt_iSup_iff] at hlt
    rcases hlt with ⟨hfg, hlt⟩
    obtain ⟨μ, hμ_pos, hμ⟩ := ofReal_le_cObj_perturbWeight hP0 hP1 hfg hRC hlt
    let η : ℝ := min (1 / 4) (μ / (12 * RC + 1))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hμ_pos (by linarith))
    have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
    let fPC' := perturbWeight η fg.1
    let fMC' := perturbWeight η fg.2
    have hC'_eta := perturbWeight_mem_validWeightPairsEta hfg hη_pos.le hη_half
    rcases mem_validWeightPairsEta_iff.mp hC'_eta with ⟨hC', hfPC', hfMC'⟩
    let C0 := paramC0 P0 fPC' fMC'
    let C1 := paramC1 P1 fPC' fMC'
    have hC0_pos : 0 < C0 :=
      lt_of_lt_of_le hη_pos (exists_mem_eq_paramC0 hP0 hC' hη_pos hfPC' hfMC').1
    have hC1_pos : 0 < C1 := by
      dsimp [C1]; rw [paramC1_eq_paramC0_swap]
      exact lt_of_lt_of_le hη_pos
        (exists_mem_eq_paramC0 hP1 (validWeightPairs_swap hC') hη_pos hfMC' hfPC').1
    have hρ0_pos : 0 < rho0Plus P0 fPC' :=
      lt_of_lt_of_le hη_pos (eta_le_rho0Plus hP0 hC' hfPC').1
    have hρ1_pos : 0 < rho1Minus P1 fMC' := by
      rw [rho1Minus_eq_rho0Plus_swap]
      exact lt_of_lt_of_le hη_pos (eta_le_rho0Plus hP1 (validWeightPairs_swap hC') hfMC').1
    let κ : ℝ := Real.sqrt (C1 / C0)
    have hκ_pos : 0 < κ := Real.sqrt_pos_of_pos (div_pos hC1_pos hC0_pos)
    let δ : ℝ := min 1 (1 / κ)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one hκ_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hκδ_le1 : κ * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ_pos.le).trans_eq
        (mul_one_div_cancel hκ_pos.ne')
    have hκ'δ'_le1 : κ⁻¹ * (κ * δ) ≤ 1 := by
      rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]; exact hδ_le1
    let D := achievabilityDetectorTwo fPC' fMC' hC' δ κ hδ_pos.le hδ_le1 hκ_pos.le hκδ_le1 0
    let R : ℝ := Real.sqrt (C1 * C0)
    have hR0_eq : κ * C0 = R := by
      dsimp [κ, R]
      conv_lhs => rhs; rw [← Real.sqrt_sq hC0_pos.le]
      rw [← Real.sqrt_mul (div_nonneg hC1_pos.le hC0_pos.le)]
      congr 1; field_simp
    have hR1_eq : κ⁻¹ * C1 = R := by
      have hmul : κ * R = C1 := by
        dsimp [κ, R]
        rw [← Real.sqrt_mul (div_nonneg hC1_pos.le hC0_pos.le),
          show C1 / C0 * (C1 * C0) = C1 ^ 2 by field_simp, Real.sqrt_sq hC1_pos.le]
      calc
        κ⁻¹ * C1 = κ⁻¹ * (κ * R) := by rw [hmul]
        _ = R := inv_mul_cancel_left₀ hκ_pos.ne' R
    have h_risk : minimaxRisk P0 P1 2 ≤ 1 / (1 + R) := by
      refine (minimaxRisk_le hP0.nonempty hP1.nonempty hP0.subset_probSimplex
        hP1.subset_probSimplex D).trans
        (detectorRisk_le D hP0.nonempty hP1.nonempty fun A0 A1 ↦ ?_)
      rw [asymptoticErrorProb_def]
      refine max_le ?_ ?_
      · have hb0 := branchAsymptoticError_achievabilityDetectorTwo_zero_le hP0 hC' hδ_pos hδ_le1
          hκ_pos.le hκδ_le1 hρ0_pos 0 A0
        dsimp [D, C0] at hb0 ⊢
        rwa [hR0_eq] at hb0
      · let D' := achievabilityDetectorTwo fMC' fPC' (validWeightPairs_swap hC') (κ * δ) κ⁻¹
          (mul_pos hκ_pos hδ_pos).le hκδ_le1 (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le1 (Fin.rev 0)
        have hρ_dual : 0 < rho0Plus P1 fMC' := by rwa [← rho1Minus_eq_rho0Plus_swap]
        have hb1_dual := branchAsymptoticError_achievabilityDetectorTwo_zero_le hP1
          (validWeightPairs_swap hC') (mul_pos hκ_pos hδ_pos) hκδ_le1 (inv_nonneg.mpr hκ_pos.le)
          hκ'δ'_le1 hρ_dual (Fin.rev 0) (revAdvStrategy A1)
        have h_ces_eq : cesaroErrorProb D A1 1 = cesaroErrorProb D' (revAdvStrategy A1) 0 := by
          ext n
          rw [cesaroErrorProb_eq_sum_cesaroStateProb, cesaroErrorProb_eq_sum_cesaroStateProb,
            Fin.sum_univ_two, Fin.sum_univ_two]
          have hd0 : D.decide 0 ≠ 1 := by dsimp [D]; rw [achievabilityDetectorTwo_decide]; decide
          have hd1 : D.decide 1 = 1 := by dsimp [D]; rw [achievabilityDetectorTwo_decide]; decide
          have hd'0 : D'.decide 0 = 0 := by dsimp [D']; rw [achievabilityDetectorTwo_decide]; decide
          have hd'1 : D'.decide 1 ≠ 0 := by dsimp [D']; rw [achievabilityDetectorTwo_decide]; decide
          simp only [hd0, ne_eq, not_false_eq_true, ↓reduceIte, hd1, not_true_eq_false, add_zero,
            hd'0, hd'1, zero_add]
          have hrev1 : Fin.rev (1 : Fin 2) = 0 := by decide
          calc
            cesaroStateProb D A1 n 0 = cesaroStateProb D A1 n (Fin.rev 1) := by rw [hrev1]
            _ = cesaroStateProb D' (revAdvStrategy A1) n 1 :=
              cesaroStateProb_rev
                (fun s x t ↦ achievabilityTrans_rev (le_refl 2) fPC' fMC' 0 0 δ hκ_pos.ne' s x t)
                rfl A1 n 1
        rw [branchAsymptoticError_def, h_ces_eq, ← branchAsymptoticError_def]
        rw [← paramC1_eq_paramC0_swap] at hb1_dual
        dsimp [C1] at hb1_dual ⊢
        rwa [hR1_eq] at hb1_dual
    have hRC_le : RC ≤ C1 * C0 := by
      have h1 := hμ η hη_pos le_rfl
      rw [← ofReal_paramC1_mul_paramC0_eq_cObj hP0 hP1 hC' hη_pos hfPC' hfMC'] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hC1_pos hC0_pos).le).mp h1
    exact h_risk.trans (one_div_le_one_div_of_le (by linarith [Real.sqrt_nonneg RC])
      (by linarith [Real.sqrt_le_sqrt hRC_le]))
  by_cases htop : advC P0 P1 = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.inv_top, ENNReal.toReal_zero]
    exact le_zero_of_forall_pos_le_inv_one_add_sqrt fun M hM ↦
      h_lt M hM (htop ▸ ENNReal.ofReal_lt_top)
  · rw [inv_one_add_rpow_toReal_eq_rpow htop (by norm_num), ← Real.sqrt_eq_rpow]
    have hc_ge1 : 1 ≤ (advC P0 P1).toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono htop
      (one_le_advC hP0.subset_probSimplex hP1.subset_probSimplex)
    have hc_pos : 0 < (advC P0 P1).toReal := by linarith
    have h_fam := le_inv_one_add_sqrt_of_lt_family (g₀ := 1) (k := 0)
      fun t ht0 ht1 ↦ by
        simp only [pow_zero, mul_one]
        have hlt_real : t * (advC P0 P1).toReal < (advC P0 P1).toReal := by nlinarith
        refine h_lt (t * (advC P0 P1).toReal) (mul_pos ht0 hc_pos) ?_
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hlt_real
    simpa using h_fam

/-- Finite-`C` real companion to `minimaxRisk_two_le_advC`. -/
theorem minimaxRisk_two_le_advC_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (hfin : advC P0 P1 ≠ ⊤) :
    minimaxRisk P0 P1 2 ≤ 1 / (1 + Real.sqrt (advC P0 P1).toReal) := by
  have h := minimaxRisk_two_le_advC hP0 hP1
  rwa [inv_one_add_rpow_toReal_eq_rpow hfin (by norm_num), ← Real.sqrt_eq_rpow] at h

/-- Main achievability upper bound on the asymptotic minimax risk `minimaxRisk P0 P1 S` for
`3 ≤ S`: `P_e^*(S) ≤ ((1 + (C * γ^{S-2})^{1/2})⁻¹).toReal`. -/
theorem minimaxRisk_upper_bound {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {S : ℕ} (hS : 3 ≤ S) :
    minimaxRisk P0 P1 S ≤
      ((1 + (advC P0 P1 * (advGamma P0 P1) ^ (S - 2)) ^ (1 / 2 : ℝ))⁻¹).toReal := by
  have h_lt : ∀ RC RG : ℝ, 0 < RC → 0 < RG →
      ENNReal.ofReal RC < advC P0 P1 → ENNReal.ofReal RG < advGamma P0 P1 →
      minimaxRisk P0 P1 S ≤ 1 / (1 + Real.sqrt (RC * RG ^ (S - 2))) := by
    intro RC RG hRC hRG hltC hltG
    rw [advC_def, lt_iSup_iff] at hltC
    rcases hltC with ⟨fgC, hltC⟩
    rw [lt_iSup_iff] at hltC
    rcases hltC with ⟨hfgC, hltC⟩
    rw [advGamma_def, lt_iSup_iff] at hltG
    rcases hltG with ⟨fgG, hltG⟩
    rw [lt_iSup_iff] at hltG
    rcases hltG with ⟨hfgG, hltG⟩
    exact minimaxRisk_le_of_lt_cObj_gammaObj hP0 hP1 hS hfgC hfgG hRC hRG hltC hltG
  let C_adv := advC P0 P1
  let G_adv := advGamma P0 P1
  let W := C_adv * G_adv ^ (S - 2)
  have hC_ge1 : 1 ≤ C_adv := one_le_advC hP0.subset_probSimplex hP1.subset_probSimplex
  have hG_ge1 : 1 ≤ G_adv := one_le_advGamma hP0.subset_probSimplex hP1.subset_probSimplex
  have hC_ne0 : C_adv ≠ 0 := (lt_of_lt_of_le zero_lt_one hC_ge1).ne'
  have hG_pow_ne0 : G_adv ^ (S - 2) ≠ 0 :=
    pow_ne_zero _ (lt_of_lt_of_le zero_lt_one hG_ge1).ne'
  change minimaxRisk P0 P1 S ≤ ((1 + W ^ (1 / 2 : ℝ))⁻¹).toReal
  by_cases hW_top : W = ⊤
  · rw [hW_top, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.inv_top,
      ENNReal.toReal_zero]
    refine le_zero_of_forall_pos_le_inv_one_add_sqrt fun M hM ↦ ?_
    have hhalf_lt1 : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    by_cases hC_top : C_adv = ⊤
    · let RC : ℝ := M / (1 / 2 : ℝ) ^ (S - 2)
      have hRC_pos : 0 < RC := div_pos hM (by positivity)
      have hltC : ENNReal.ofReal RC < C_adv := hC_top ▸ ENNReal.ofReal_lt_top
      have h := h_lt RC (1 / 2) hRC_pos (by norm_num) hltC (hhalf_lt1.trans_le hG_ge1)
      have h_eq : RC * (1 / 2 : ℝ) ^ (S - 2) = M := div_mul_cancel₀ M (by positivity)
      rwa [h_eq] at h
    · have hG_top : G_adv = ⊤ := by
        by_contra hG_ntop
        exact absurd hW_top (ENNReal.mul_ne_top hC_top (ENNReal.pow_ne_top hG_ntop))
      let RG : ℝ := 2 * M + 1
      have hRG_gt1 : 1 < RG := by dsimp [RG]; linarith
      have hltG : ENNReal.ofReal RG < G_adv := hG_top ▸ ENNReal.ofReal_lt_top
      have h := h_lt (1 / 2) RG (by norm_num) (by linarith) (hhalf_lt1.trans_le hC_ge1) hltG
      have hpow_ge : RG ≤ RG ^ (S - 2) := by
        simpa using pow_le_pow_right₀ hRG_gt1.le (show 1 ≤ S - 2 by omega)
      have hM_le : M ≤ (1 / 2 : ℝ) * RG ^ (S - 2) := by dsimp [RG] at hpow_ge; linarith
      exact h.trans (one_div_le_one_div_of_le (by linarith [Real.sqrt_nonneg M])
        (by linarith [Real.sqrt_le_sqrt hM_le]))
  · have hC_ntop : C_adv ≠ ⊤ := fun htop ↦
      hW_top (by dsimp [W]; rw [htop, ENNReal.top_mul hG_pow_ne0])
    have hG_ntop : G_adv ≠ ⊤ := fun htop ↦ hW_top (by
      dsimp [W]; rw [htop, ENNReal.top_pow (by omega), ENNReal.mul_top hC_ne0])
    rw [inv_one_add_rpow_toReal_eq_rpow hW_top (by norm_num), ← Real.sqrt_eq_rpow]
    have hW_toReal : W.toReal = C_adv.toReal * G_adv.toReal ^ (S - 2) := by
      dsimp [W]; rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
    rw [hW_toReal]
    have hc₀_pos : 0 < C_adv.toReal := by
      have : 1 ≤ C_adv.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hC_ntop hC_ge1
      linarith
    have hg₀_pos : 0 < G_adv.toReal := by
      have : 1 ≤ G_adv.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hG_ntop hG_ge1
      linarith
    refine le_inv_one_add_sqrt_of_lt_family fun t ht0 ht1 ↦ ?_
    have hltC_real : t * C_adv.toReal < C_adv.toReal := by nlinarith
    have hltC : ENNReal.ofReal (t * C_adv.toReal) < C_adv := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hC_ntop]
      exact (ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr hltC_real
    have hltG_real : t * G_adv.toReal < G_adv.toReal := by nlinarith
    have hltG : ENNReal.ofReal (t * G_adv.toReal) < G_adv := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hG_ntop]
      exact (ENNReal.ofReal_lt_ofReal_iff hg₀_pos).mpr hltG_real
    exact h_lt (t * C_adv.toReal) (t * G_adv.toReal) (mul_pos ht0 hc₀_pos) (mul_pos ht0 hg₀_pos)
      hltC hltG

/-- Finite-`γ` real companion to `minimaxRisk_upper_bound`. -/
theorem minimaxRisk_upper_bound_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {S : ℕ} (hS : 3 ≤ S)
    (hfin : advGamma P0 P1 ≠ ⊤) :
    minimaxRisk P0 P1 S ≤
      1 / (1 + Real.sqrt ((advC P0 P1).toReal * (advGamma P0 P1).toReal ^ (S - 2))) := by
  have hC_ntop : advC P0 P1 ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (advC_le_advGamma P0 P1)
  have hW_ntop : advC P0 P1 * (advGamma P0 P1) ^ (S - 2) ≠ ⊤ :=
    ENNReal.mul_ne_top hC_ntop (ENNReal.pow_ne_top hfin)
  have h := minimaxRisk_upper_bound hP0 hP1 hS
  rwa [inv_one_add_rpow_toReal_eq_rpow hW_ntop (by norm_num), ← Real.sqrt_eq_rpow,
    ENNReal.toReal_mul, ENNReal.toReal_pow] at h

end Papers.arxiv_2605_12063

end
