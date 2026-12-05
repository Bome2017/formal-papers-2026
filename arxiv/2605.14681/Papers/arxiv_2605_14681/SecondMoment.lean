module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14681.GaussianTails

import Papers.arxiv_2605_14681.Bottleneck
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bivariate Gaussian Tails and Second-Moment Concentration

Bivariate Gaussian upper-tail inequalities, second-moment upper bound for the large negative
fluctuation set $|\mathcal{L}_\varepsilon|$, and the second-moment concentration theorem
(`prop_concentration`, corresponding to Gamarnik–Jagannath–Kızıldağ) for the Ising $p$-spin
glass (`arXiv:2605.14681`, Kouraich–Warzel), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.pairGaussianProb`,
  `Papers.arxiv_2605_14681.pairGaussianProb_le_gaussianQ`,
  `Papers.arxiv_2605_14681.pairGaussianProb_le_sq_of_nonpos`,
  `Papers.arxiv_2605_14681.pairGaussianProb_le_sum`,
  `Papers.arxiv_2605_14681.pairGaussianProb_le_split`:
  two-dimensional standard normal orthant tail estimates across negative, intermediate, and
  small positive correlations.
- `Papers.arxiv_2605_14681.integral_sq_card_largeFluctuationSet_le`,
  `Papers.arxiv_2605_14681.memLp_two_card_largeFluctuationSet`:
  second-moment upper bound and $L^2$-integrability of $|\mathcal{L}_\varepsilon|$.
- `Papers.arxiv_2605_14681.tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq`:
  second-moment concentration $\mathbb{E}[|\mathcal{L}_\varepsilon|]^2 /
  \mathbb{E}[|\mathcal{L}_\varepsilon|^2] \to 1$ for $p \ge p(\varepsilon)$.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`, Section 2.2):
- Proposition (`\label{prop_concentration}`, `main.tex:363-368`):
  `tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Bivariate standard normal orthant tail estimates -/

section BivariateGaussianTails

/-- Joint upper-tail probability $\mathbb{P}(U > u, \rho U + \sqrt{1 - \rho^2} V > u)$ for
independent $U, V \sim \mathcal{N}(0, 1)$. -/
noncomputable def pairGaussianProb (ρ u : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2}

/-- Definitional unfolding of `pairGaussianProb`. -/
theorem pairGaussianProb_def (ρ u : ℝ) :
    pairGaussianProb ρ u =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} := rfl

/-- `pairGaussianProb ρ u` is nonnegative. -/
theorem pairGaussianProb_nonneg (ρ u : ℝ) : 0 ≤ pairGaussianProb ρ u :=
  measureReal_nonneg

private lemma measurableSet_pairGaussianEvent (ρ u : ℝ) :
    MeasurableSet
      {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | u < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} :=
    measurableSet_lt measurable_const
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  exact h1.inter h2

/-- Marginal upper bound: `pairGaussianProb ρ u ≤ gaussianQ u`. -/
theorem pairGaussianProb_le_gaussianQ (ρ u : ℝ) :
    pairGaussianProb ρ u ≤ ProbabilityTheory.gaussianQ u := by
  rw [pairGaussianProb_def, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
  let ν := gaussianReal 0 1
  have hsub :
      {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} ⊆
        Set.Ioi u ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  calc (ν.prod ν).real {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2}
      ≤ (ν.prod ν).real (Set.Ioi u ×ˢ Set.univ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ν.real (Set.Ioi u) * ν.real Set.univ := measureReal_prod_prod _ _
    _ = ν.real (Set.Ioi u) := by simp [ν, probReal_univ]

/-- Negative/zero-correlation bound: for $\rho \in [-1, 0]$ and $u > 0$,
`pairGaussianProb ρ u ≤ gaussianQ u ^ 2`. -/
theorem pairGaussianProb_le_sq_of_nonpos {ρ u : ℝ} (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 0)
    (hu : 0 < u) :
    pairGaussianProb ρ u ≤ ProbabilityTheory.gaussianQ u ^ 2 := by
  rw [pairGaussianProb_def, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
  let ν := gaussianReal 0 1
  rcases eq_or_lt_of_le hρ_lo with rfl | hρ_gt
  · have hemp :
        {p : ℝ × ℝ | u < p.1 ∧ u < (-1 : ℝ) * p.1 + Real.sqrt (1 - (-1 : ℝ) ^ 2) * p.2} =
          ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      norm_num at hp2
      linarith
    rw [hemp, measureReal_empty]
    positivity
  · have h1m_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1m_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1m_pos
    have hs_le : Real.sqrt (1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr h1m_le
    have hsub :
        {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} ⊆
          Set.Ioi u ×ˢ Set.Ioi u := by
      intro p ⟨hp1, hp2⟩
      refine ⟨hp1, ?_⟩
      have hρp1 : ρ * p.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ_hi (hu.trans hp1).le
      have hsw : u < Real.sqrt (1 - ρ ^ 2) * p.2 := by linarith
      have hp2_pos : 0 < p.2 := (mul_pos_iff_of_pos_left hs_pos).mp (hu.trans hsw)
      have hle : Real.sqrt (1 - ρ ^ 2) * p.2 ≤ p.2 := by nlinarith
      exact hsw.trans_le hle
    calc (ν.prod ν).real {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2}
        ≤ (ν.prod ν).real (Set.Ioi u ×ˢ Set.Ioi u) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = ν.real (Set.Ioi u) * ν.real (Set.Ioi u) := measureReal_prod_prod _ _
      _ = ν.real (Set.Ioi u) ^ 2 := (sq _).symm

/-- Diagonal-sum tail bound: for $\rho \in (-1, 1)$ and $u \in \mathbb{R}$,
`pairGaussianProb ρ u ≤ gaussianQ (√(2 / (1 + ρ)) * u)`. -/
theorem pairGaussianProb_le_sum {ρ u : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    pairGaussianProb ρ u ≤ ProbabilityTheory.gaussianQ (Real.sqrt (2 / (1 + ρ)) * u) := by
  have h1p : 0 < 1 + ρ := by linarith [hρ.1]
  have h1m : 0 < 1 - ρ := by linarith [hρ.2]
  let s : ℝ := Real.sqrt (2 * (1 + ρ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let a : ℝ := (1 + ρ) / s
  let b : ℝ := Real.sqrt (1 - ρ ^ 2) / s
  have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hs2 : s ^ 2 = 2 * (1 + ρ) := Real.sq_sqrt (by positivity)
    dsimp only [a, b]
    rw [div_pow, div_pow, Real.sq_sqrt h1m2, hs2]
    have hnum : (1 + ρ) ^ 2 + (1 - ρ ^ 2) = 2 * (1 + ρ) := by ring
    rw [← add_div, hnum, div_self (by positivity)]
  let ν := gaussianReal 0 1
  let f : ℝ × ℝ → ℝ := fun p ↦ a * p.1 + b * p.2
  have hmap : (ν.prod ν).map f = ν :=
    TauCeti.Probability.gaussianReal_map_linear_combination a b hab
  have hf_meas : Measurable f :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  let t : ℝ := Real.sqrt (2 / (1 + ρ)) * u
  have ht_eq : t = (2 * u) / s := by
    dsimp only [t, s]
    have h2 : Real.sqrt (2 / (1 + ρ)) * Real.sqrt (2 * (1 + ρ)) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : 2 / (1 + ρ) * (2 * (1 + ρ)) = 2 ^ 2 := by
        field_simp [h1p.ne']
      rw [heq, Real.sqrt_sq zero_le_two]
    rw [eq_div_iff hs_pos.ne']
    calc Real.sqrt (2 / (1 + ρ)) * u * Real.sqrt (2 * (1 + ρ))
        = (Real.sqrt (2 / (1 + ρ)) * Real.sqrt (2 * (1 + ρ))) * u := by ring
      _ = 2 * u := by rw [h2]
  have hsub :
      {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2} ⊆
        f ⁻¹' Set.Ioi t := by
    intro p ⟨hp1, hp2⟩
    change t < a * p.1 + b * p.2
    have hsum : 2 * u < (1 + ρ) * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2 := by linarith
    have hdiv := div_lt_div_of_pos_right hsum hs_pos
    calc t = (2 * u) / s := ht_eq
      _ < ((1 + ρ) * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) / s := hdiv
      _ = a * p.1 + b * p.2 := by dsimp only [a, b]; ring
  calc pairGaussianProb ρ u
      ≤ (ν.prod ν).real (f ⁻¹' Set.Ioi t) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ((ν.prod ν).map f).real (Set.Ioi t) := by
        rw [Measure.real, Measure.real, Measure.map_apply hf_meas measurableSet_Ioi]
    _ = ν.real (Set.Ioi t) := by rw [hmap]
    _ = ProbabilityTheory.gaussianQ t :=
        (ProbabilityTheory.gaussianQ_eq_measureReal_Ioi t).symm

/-- Small positive-correlation splitting bound: for $\rho \in (0, 1/4)$ and $u > 0$,
`pairGaussianProb ρ u ≤ ((√(2π) * (1 - 2ρ) u)⁻¹ * exp(-u² / 2 + 2 ρ u²)) * gaussianQ u +
gaussianQ (2u)`. -/
theorem pairGaussianProb_le_split {ρ u : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hu : 0 < u) :
    pairGaussianProb ρ u ≤
      (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ * Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) *
        ProbabilityTheory.gaussianQ u +
      ProbabilityTheory.gaussianQ (2 * u) := by
  have h1m2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1m2_pos
  have hs_le : Real.sqrt (1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ρ])
  have h12ρ_pos : 0 < 1 - 2 * ρ := by linarith [hρ.2]
  let ν := gaussianReal 0 1
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | u < p.1 ∧ u < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2}
  let M : ℝ :=
    (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ * Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hprod : (ν.prod ν) S = ∫⁻ x : ℝ, ν {w : ℝ | (x, w) ∈ S} ∂ν :=
    Measure.prod_apply (measurableSet_pairGaussianEvent ρ u)
  have hpt : ∀ x : ℝ, ν {w : ℝ | (x, w) ∈ S} ≤
      (Set.Ioc u (2 * u)).indicator (fun _ ↦ ENNReal.ofReal M) x +
        (Set.Ioi (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx_le : x ≤ u
    · have hemp : {w : ℝ | (x, w) ∈ S} = ∅ := by
        ext w
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hlt
        exact absurd (hlt.trans_le hx_le) (lt_irrefl u)
      rw [hemp, measure_empty]
      exact zero_le
    · have hx_gt : u < x := lt_of_not_ge hx_le
      by_cases hx_le2 : x ≤ 2 * u
      · have hx_mem : x ∈ Set.Ioc u (2 * u) := ⟨hx_gt, hx_le2⟩
        have hslice : {w : ℝ | (x, w) ∈ S} = Set.Ioi ((u - ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by
          ext w
          simp only [S, Set.mem_ofPred_eq, Set.mem_Ioi, hx_gt, true_and]
          rw [div_lt_iff₀ hs_pos, mul_comm w]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        let v : ℝ := (u - ρ * x) / Real.sqrt (1 - ρ ^ 2)
        have hv_lo : (1 - 2 * ρ) * u ≤ v := by
          dsimp only [v]
          have hnum : (1 - 2 * ρ) * u ≤ u - ρ * x := by nlinarith [hρ.1, hx_le2]
          have hnum_nn : 0 ≤ u - ρ * x := (mul_nonneg h12ρ_pos.le hu.le).trans hnum
          exact hnum.trans (le_div_self hnum_nn hs_pos hs_le)
        have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos h12ρ_pos hu) hv_lo
        have hv2 : u ^ 2 - 4 * ρ * u ^ 2 ≤ v ^ 2 := by
          have h1 : (1 - 2 * ρ) * u ≤ u - ρ * x := by nlinarith [hρ.1, hx_le2]
          have h2 : 0 ≤ u - ρ * x := (mul_nonneg h12ρ_pos.le hu.le).trans h1
          have h3 : (u - ρ * x) ^ 2 ≤ v ^ 2 :=
            pow_le_pow_left₀ h2 (le_div_self h2 hs_pos hs_le) 2
          have h4 : u ^ 2 - 4 * ρ * u ^ 2 ≤ (u - ρ * x) ^ 2 := by
            nlinarith [sq_nonneg (ρ * x), hρ.1, hx_le2]
          exact h4.trans h3
        have hq_le : ProbabilityTheory.gaussianQ v ≤ M := by
          have hq1 := gaussianQ_le_inv_sqrt_two_pi_mul_exp hv_pos
          have hinv : (Real.sqrt (2 * Real.pi) * v)⁻¹ ≤
              (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ :=
            inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos h12ρ_pos hu))
              (mul_le_mul_of_nonneg_left hv_lo (Real.sqrt_nonneg _))
          have hexp : Real.exp (-v ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
          exact hq1.trans (mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity))
        have hm_eq : ν {w : ℝ | (x, w) ∈ S} = ENNReal.ofReal (ProbabilityTheory.gaussianQ v) := by
          rw [hslice, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi,
            Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hle_ind : ν {w : ℝ | (x, w) ∈ S} ≤
            (Set.Ioc u (2 * u)).indicator (fun _ ↦ ENNReal.ofReal M) x := by
          rw [hm_eq, Set.indicator_of_mem hx_mem]
          exact ENNReal.ofReal_le_ofReal hq_le
        exact hle_ind.trans le_self_add
      · have hx_gt2 : 2 * u < x := lt_of_not_ge hx_le2
        have hle1 : ν {w : ℝ | (x, w) ∈ S} ≤ 1 := by
          calc ν {w : ℝ | (x, w) ∈ S} ≤ ν Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        have hle_ind : ν {w : ℝ | (x, w) ∈ S} ≤
            (Set.Ioi (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
          rwa [Set.indicator_of_mem hx_gt2]
        exact hle_ind.trans le_add_self
  have hlint : (ν.prod ν) S ≤ ENNReal.ofReal M * ν (Set.Ioi u) + ν (Set.Ioi (2 * u)) := by
    rw [hprod]
    calc ∫⁻ x : ℝ, ν {w : ℝ | (x, w) ∈ S} ∂ν
        ≤ ∫⁻ x : ℝ,
            ((Set.Ioc u (2 * u)).indicator (fun _ ↦ ENNReal.ofReal M) x +
              (Set.Ioi (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂ν :=
          lintegral_mono hpt
      _ = (∫⁻ x : ℝ, (Set.Ioc u (2 * u)).indicator (fun _ ↦ ENNReal.ofReal M) x ∂ν) +
            (∫⁻ x : ℝ, (Set.Ioi (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν) :=
          lintegral_add_left (Measurable.indicator measurable_const measurableSet_Ioc) _
      _ = ENNReal.ofReal M * ν (Set.Ioc u (2 * u)) + 1 * ν (Set.Ioi (2 * u)) := by
          rw [lintegral_indicator_const measurableSet_Ioc,
            lintegral_indicator_const measurableSet_Ioi]
      _ ≤ ENNReal.ofReal M * ν (Set.Ioi u) + ν (Set.Ioi (2 * u)) := by
          rw [one_mul]
          exact add_le_add (mul_le_mul' le_rfl (measure_mono Set.Ioc_subset_Ioi_self)) le_rfl
  rw [pairGaussianProb_def, Measure.real,
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi u,
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi (2 * u), Measure.real, Measure.real]
  have hfin : ENNReal.ofReal M * ν (Set.Ioi u) + ν (Set.Ioi (2 * u)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      measure_ne_top _ _⟩
  have hreal := ENNReal.toReal_mono hfin hlint
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg] at hreal

end BivariateGaussianTails

/-! ### 2. Exact second-moment expansion and bridge to `pSpinHamiltonian` -/

section SecondMomentExpansion

private lemma card_filter_hammingDist_eq {N k : ℕ} (hkN : k ≤ N) (σ₀ : Fin N → Bool) :
    (Finset.univ.filter fun τ : Fin N → Bool ↦ hammingDist σ₀ τ = k).card = N.choose k := by
  have heq : (Finset.univ.filter fun τ : Fin N → Bool ↦ hammingDist σ₀ τ = k) =
      hammingSphere ((k : ℝ) / (N : ℝ)) σ₀ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingSphere_iff,
      hammingDist_comm]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [Subsingleton.elim τ σ₀]
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [div_mul_cancel₀ _ hN0]
      exact_mod_cast Iff.rfl
  rw [heq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hk0 : k = 0 := by omega
    subst hk0
    exact card_hammingSphere_eq_choose (by simp) σ₀
  · have hkr : (k : ℝ) = ((k : ℝ) / (N : ℝ)) * (N : ℝ) := by
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    exact card_hammingSphere_eq_choose hkr σ₀

private lemma measureReal_mem_largeFluctuationSet_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) (hp : 1 ≤ p) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε : ℝ) (σ τ : Fin N → Bool) :
    μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
        τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} ≤
      if hammingDist σ τ = 0 then
        ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))
      else if hammingDist σ τ = N then
        ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))
      else
        pairGaussianProb (covarianceProfile p ((hammingDist σ τ : ℝ) / (N : ℝ)))
          (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) := by
  have := hg.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let u : ℝ := Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  have hthresh : criticalBeta * (1 - ε) * (N : ℝ) = u * Real.sqrt (N : ℝ) := by
    dsimp only [u]
    rw [mul_assoc (Real.sqrt (N : ℝ)), mul_assoc (Real.sqrt (N : ℝ)),
      mul_left_comm (Real.sqrt (N : ℝ)), Real.mul_self_sqrt hN_pos.le]
  have hsub_single :
      μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
          τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} ≤
        ProbabilityTheory.gaussianQ u := by
    have hq : μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} =
        ProbabilityTheory.gaussianQ u := by
      have hev : {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} =
          {ω | u * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g ω) σ} := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_largeFluctuationSet_iff, hthresh]
      rw [hev]
      exact gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt hN hg σ u
    rw [← hq]
    exact measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _)
  by_cases hd0 : hammingDist σ τ = 0
  · simp only [hd0, ↓reduceIte]
    exact hsub_single
  · by_cases hdN : hammingDist σ τ = N
    · simp only [hdN, hN.ne', ↓reduceIte]
      exact hsub_single
    · simp only [hd0, hdN, ↓reduceIte]
      have hd_lt : hammingDist σ τ < N :=
        lt_of_le_of_ne (by simpa using hammingDist_le_card_fintype (x := σ) (y := τ)) hdN
      have hd_pos : 0 < hammingDist σ τ := Nat.pos_of_ne_zero hd0
      let r : ℝ := (hammingDist σ τ : ℝ) / (N : ℝ)
      have hr : r ∈ Set.Ioo 0 1 :=
        ⟨div_pos (Nat.cast_pos.mpr hd_pos) hN_pos,
          (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hd_lt)⟩
      let ρ : ℝ := covarianceProfile p r
      have hρ_abs : |ρ| < 1 := by
        dsimp only [ρ]
        rw [covarianceProfile_def, abs_pow]
        have hbase : |1 - 2 * r| < 1 := abs_lt.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
        exact pow_lt_one₀ (abs_nonneg _) hbase (by omega)
      have h1mρ_pos : 0 < 1 - ρ ^ 2 := by
        have hsq : ρ ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ρ, hρ_abs]
        linarith
      let X : Ω → ℝ := fun ω ↦ -pSpinHamiltonian (g ω) σ / Real.sqrt (N : ℝ)
      let W : Ω → ℝ := fun ω ↦
        -gaussianDecomp p (pSpinHamiltonian (g ω)) σ τ /
          Real.sqrt ((N : ℝ) * (1 - ρ ^ 2))
      have hX_law : HasLaw X (gaussianReal 0 1) μ := by
        have hneg := hasLaw_neg_pSpinHamiltonian hN hg σ
        have hmul := gaussianReal_const_mul hneg (Real.sqrt (N : ℝ))⁻¹
        have hv : NNReal.mk (((Real.sqrt (N : ℝ))⁻¹) ^ 2) (sq_nonneg _) * (N : ℝ≥0) = 1 := by
          ext
          simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one,
            inv_pow, Real.sq_sqrt hN_pos.le]
          exact inv_mul_cancel₀ hN_pos.ne'
        rw [mul_zero, hv] at hmul
        simpa [X, div_eq_inv_mul] using hmul
      have hW_law : HasLaw W (gaussianReal 0 1) μ := by
        have hgdec := hasLaw_gaussianDecomp hN hg σ τ
        have hneg : HasLaw (fun ω ↦ -gaussianDecomp p (pSpinHamiltonian (g ω)) σ τ)
            (gaussianReal 0 ((N : ℝ) * (1 - ρ ^ 2)).toNNReal) μ := by
          change HasLaw (-fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ τ) _ μ
          simpa [ρ, r] using gaussianReal_neg hgdec
        let c : ℝ := (Real.sqrt ((N : ℝ) * (1 - ρ ^ 2)))⁻¹
        have hmul := gaussianReal_const_mul hneg c
        have hvar_pos : 0 < (N : ℝ) * (1 - ρ ^ 2) := mul_pos hN_pos h1mρ_pos
        have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * ((N : ℝ) * (1 - ρ ^ 2)).toNNReal = 1 := by
          ext
          simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, inv_pow,
            Real.coe_toNNReal _ hvar_pos.le, Real.sq_sqrt hvar_pos.le]
          exact inv_mul_cancel₀ hvar_pos.ne'
        rw [mul_zero, hv] at hmul
        simpa [W, c, div_eq_inv_mul] using hmul
      have hind : IndepFun X W μ := by
        have hind0 := indepFun_pSpinHamiltonian_gaussianDecomp hN hg σ τ
        have hX_eq : X = (fun x ↦ -x / Real.sqrt (N : ℝ)) ∘ (fun ω ↦ pSpinHamiltonian (g ω) σ) :=
          rfl
        have hW_eq : W = (fun x ↦ -x / Real.sqrt ((N : ℝ) * (1 - ρ ^ 2))) ∘
            (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ τ) := rfl
        rw [hX_eq, hW_eq]
        exact hind0.comp (by fun_prop) (by fun_prop)
      have hXW_law : HasLaw (fun ω ↦ (X ω, W ω))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ :=
        hind.hasLaw_prod hX_law hW_law
      have hev_eq :
          {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
              τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} =
            {ω | u < X ω ∧ u < ρ * X ω + Real.sqrt (1 - ρ ^ 2) * W ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_largeFluctuationSet_iff, hthresh]
        have h1 : u * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g ω) σ ↔ u < X ω := by
          dsimp only [X]
          rw [lt_div_iff₀ hsN_pos]
        have hY : -pSpinHamiltonian (g ω) τ / Real.sqrt (N : ℝ) =
            ρ * X ω + Real.sqrt (1 - ρ ^ 2) * W ω := by
          dsimp only [X, W]
          rw [gaussianDecomp_def, Real.sqrt_mul hN_pos.le]
          change -pSpinHamiltonian (g ω) τ / Real.sqrt (N : ℝ) =
            ρ * (-pSpinHamiltonian (g ω) σ / Real.sqrt (N : ℝ)) +
              Real.sqrt (1 - ρ ^ 2) *
                (-(pSpinHamiltonian (g ω) τ - pSpinHamiltonian (g ω) σ * ρ) /
                  (Real.sqrt (N : ℝ) * Real.sqrt (1 - ρ ^ 2)))
          have hsρ_ne : Real.sqrt (1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mρ_pos).ne'
          field_simp [hsN_pos.ne', hsρ_ne]
          ring
        have h2 : u * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g ω) τ ↔
            u < ρ * X ω + Real.sqrt (1 - ρ ^ 2) * W ω := by
          rw [← hY, lt_div_iff₀ hsN_pos]
        exact and_congr h1 h2
      rw [hev_eq, pairGaussianProb_def]
      exact (hXW_law.measureReal_eq (measurableSet_pairGaussianEvent ρ u)).le

/-- Upper bound on $\mathbb{E}[|\mathcal{L}_\varepsilon|^2]$ decomposed by Hamming distance
for $N > 0$ and $p \ge 1$. -/
theorem integral_sq_card_largeFluctuationSet_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) (hp : 1 ≤ p) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε : ℝ) :
    (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ^ 2 ∂μ) ≤
      (2 : ℝ) ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        (if k = 0 ∨ k = N then
          ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))
        else
          pairGaussianProb (covarianceProfile p ((k : ℝ) / (N : ℝ)))
            (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))) := by
  have := hg.isProbabilityMeasure
  let c : ℝ := criticalBeta * (1 - ε) * (N : ℝ)
  have hsq : ∀ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ^ 2 =
      ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
            τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0 := by
    intro ω
    have hcard : ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) =
        ∑ σ : Fin N → Bool,
          if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0 := by
      simp only [largeFluctuationSet_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs <;> simp_all
  simp_rw [hsq]
  have hint : ∀ σ τ : Fin N → Bool,
      Integrable (fun ω ↦
        if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
            τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) μ := by
    intro σ τ
    have hσ : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg σ).aemeasurable
    have hτ : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) τ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg τ).aemeasurable
    let S' : Set Ω := {ω | c < hσ.mk (fun ω ↦ -pSpinHamiltonian (g ω) σ) ω ∧
      c < hτ.mk (fun ω ↦ -pSpinHamiltonian (g ω) τ) ω}
    have hS' : MeasurableSet S' :=
      (measurableSet_lt measurable_const hσ.measurable_mk).inter
        (measurableSet_lt measurable_const hτ.measurable_mk)
    refine ((integrable_const (1 : ℝ)).indicator hS').congr ?_
    filter_upwards [hσ.ae_eq_mk, hτ.ae_eq_mk] with ω hω₁ hω₂
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', mem_largeFluctuationSet_iff, c, hω₁,
      hω₂]
  rw [integral_finsetSum Finset.univ fun σ _ ↦
    integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ]
  have hterm_eq : ∀ σ τ : Fin N → Bool,
      (∫ ω, (if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
          τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) ∂μ) =
        μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
          τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} := by
    intro σ τ
    have hσ : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg σ).aemeasurable
    have hτ : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) τ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg τ).aemeasurable
    let S' : Set Ω := {ω | c < hσ.mk (fun ω ↦ -pSpinHamiltonian (g ω) σ) ω ∧
      c < hτ.mk (fun ω ↦ -pSpinHamiltonian (g ω) τ) ω}
    have hS' : MeasurableSet S' :=
      (measurableSet_lt measurable_const hσ.measurable_mk).inter
        (measurableSet_lt measurable_const hτ.measurable_mk)
    have h1 : (∫ ω, (if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
          τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) ∂μ) =
        ∫ ω, S'.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hσ.ae_eq_mk, hτ.ae_eq_mk] with ω hω₁ hω₂
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', mem_largeFluctuationSet_iff, c, hω₁,
        hω₂]
    have h2 : (∫ ω, S'.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = μ.real S' := by
      rw [integral_indicator hS', setIntegral_const, smul_eq_mul, mul_one]
    have h3 : μ.real S' = μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
        τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} := by
      have hae : S' =ᵐ[μ] {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
          τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} := by
        filter_upwards [hσ.ae_eq_mk, hτ.ae_eq_mk] with ω hω₁ hω₂
        simp only [Set.mem_ofPred_eq, S', mem_largeFluctuationSet_iff, c, hω₁, hω₂]
      simpa [measureReal_def] using congrArg ENNReal.toReal (measure_congr hae)
    exact h1.trans (h2.trans h3)
  let q : ℕ → ℝ := fun k ↦
    if k = 0 ∨ k = N then
      ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))
    else
      pairGaussianProb (covarianceProfile p ((k : ℝ) / (N : ℝ)))
        (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))
  have hinner : ∀ σ : Fin N → Bool,
      (∑ τ : Fin N → Bool,
        ∫ ω, (if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
            τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) ∂μ) ≤
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k := by
    intro σ
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm_eq σ τ]
    have hpair : ∀ τ : Fin N → Bool,
        μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
            τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} ≤
          q (hammingDist σ τ) := fun τ ↦ by
      have hbd := measureReal_mem_largeFluctuationSet_pair hN hp hg ε σ τ
      dsimp only [q]
      by_cases h0 : hammingDist σ τ = 0
      · simpa [h0] using hbd
      · by_cases hN' : hammingDist σ τ = N
        · simpa [h0, hN'] using hbd
        · simpa [h0, hN'] using hbd
    calc (∑ τ : Fin N → Bool,
            μ.real {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
              τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))})
        ≤ ∑ τ : Fin N → Bool, q (hammingDist σ τ) :=
          Finset.sum_le_sum fun τ _ ↦ hpair τ
      _ = ∑ k ∈ Finset.range (N + 1),
            ∑ _τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ hammingDist σ τ = k), q k := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
            (g := fun τ ↦ hammingDist σ τ)
            (fun τ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
              (by simpa using hammingDist_le_card_fintype (x := σ) (y := τ))))
            (fun τ ↦ q (hammingDist σ τ))]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [(Finset.mem_filter.mp hτ).2]
      _ = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_const,
            card_filter_hammingDist_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) σ,
            nsmul_eq_mul]
  calc (∑ σ : Fin N → Bool,
          ∫ ω, (∑ τ : Fin N → Bool,
            if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
                τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) ∂μ)
      = ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
          ∫ ω, (if σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) ∧
              τ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)) then (1 : ℝ) else 0) ∂μ :=
        Finset.sum_congr rfl fun σ _ ↦
          integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ
    _ ≤ ∑ _σ : Fin N → Bool, ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k :=
        Finset.sum_le_sum fun σ _ ↦ hinner σ
    _ = (2 : ℝ) ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k := by
        simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]

/-- Square-integrability of $|\mathcal{L}_\varepsilon|$ under `IsStandardNormalDisorder` for
$N > 0$. -/
theorem memLp_two_card_largeFluctuationSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε : ℝ) :
    MemLp (fun ω ↦ ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ)) 2 μ := by
  have := hg.isProbabilityMeasure
  let c : ℝ := criticalBeta * (1 - ε) * (N : ℝ)
  have heq : (fun ω ↦ ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ)) =
      ∑ σ : Fin N → Bool, fun ω ↦
        if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0 := by
    ext ω
    simp only [largeFluctuationSet_def, c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_apply]
  rw [heq]
  refine memLp_finsetSum' Finset.univ fun σ _ ↦ ?_
  have hσ : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
    (hasLaw_neg_pSpinHamiltonian hN hg σ).aemeasurable
  let S' : Set Ω := {ω | c < hσ.mk (fun ω ↦ -pSpinHamiltonian (g ω) σ) ω}
  have hS' : MeasurableSet S' := measurableSet_lt measurable_const hσ.measurable_mk
  have hae : S'.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
      fun ω ↦ if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0 := by
    filter_upwards [hσ.ae_eq_mk] with ω hω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', hω]
  exact ((memLp_const (1 : ℝ)).indicator hS'.nullMeasurableSet).ae_eq hae

end SecondMomentExpansion

/-! ### 3. Second-moment concentration (`prop_concentration`) -/

section SecondMomentConcentration

private lemma tendsto_poly_mul_exp_neg_sqrt_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * Real.sqrt (N : ℝ)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (t ^ 3 + t) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hpow3 : Tendsto (fun t : ℝ ↦ t ^ 3 * Real.exp (-c * t)) atTop (𝓝 0) := by
      have hsc : Tendsto (fun t : ℝ ↦ (c * t) ^ 3 * Real.exp (-(c * t))) atTop (𝓝 0) :=
        h3.comp (tendsto_id.const_mul_atTop hc)
      have hmul := (tendsto_const_nhds (x := (c ^ 3)⁻¹)).mul hsc
      rw [mul_zero] at hmul
      refine hmul.congr fun t ↦ ?_
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
    have hpow1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
      have hsc : Tendsto (fun t : ℝ ↦ (c * t) ^ 1 * Real.exp (-(c * t))) atTop (𝓝 0) :=
        h1.comp (tendsto_id.const_mul_atTop hc)
      have hmul := (tendsto_const_nhds (x := c⁻¹)).mul hsc
      rw [mul_zero] at hmul
      refine hmul.congr fun t ↦ ?_
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
    simpa [add_mul] using hpow3.add hpow1
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (hlim.comp hsqrt).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  have hsq : Real.sqrt (N : ℝ) ^ 3 = (N : ℝ) * Real.sqrt (N : ℝ) := by
    calc Real.sqrt (N : ℝ) ^ 3 = Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by ring
      _ = (N : ℝ) * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hsq]
  ring

private lemma tendsto_poly_mul_exp_neg_linear_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * (N : ℝ)))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_poly_mul_exp_neg_sqrt_atTop c hc)
  · exact Eventually.of_forall fun N ↦ by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma sum_binom_weights_eq_one (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ) = 1 := by
  rw [← Finset.mul_sum]
  have hbin : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [hbin, inv_mul_cancel₀ (by positivity)]

private lemma choose_le_exp_mul_binEntropy_symm {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    {δ : ℝ} (hδ : δ ∈ Set.Icc 0 (1 / 2)) (hs : 1 - 2 * δ ≤ |1 - 2 * ((k : ℝ) / (N : ℝ))|) :
    (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy δ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let r : ℝ := (k : ℝ) / (N : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hr1 : r ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
  have hbin : (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy r) :=
    choose_le_exp_mul_binEntropy N k
  have hent : Real.binEntropy r ≤ Real.binEntropy δ := by
    have hδ2 : δ ≤ (2⁻¹ : ℝ) := by linarith [hδ.2]
    rcases le_abs.mp hs with hpos | hneg
    · have hr_le : r ≤ δ := by linarith
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨hr0, hr_le.trans hδ2⟩ ⟨hδ.1, hδ2⟩ hr_le
    · have hr_le : 1 - r ≤ δ := by linarith
      rw [← Real.binEntropy_one_sub r]
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨sub_nonneg.mpr hr1, hr_le.trans hδ2⟩ ⟨hδ.1, hδ2⟩ hr_le
  exact hbin.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hent hN_pos.le))

private lemma tendsto_gaussianQ_two_mul_div_sq_atTop {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun N ↦ ProbabilityTheory.gaussianQ (2 * u N) / ProbabilityTheory.gaussianQ (u N) ^ 2)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have : 0 ≤ t := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsq : t ≤ t ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
  have hmaj : Tendsto (fun N ↦ 2 * Real.sqrt (2 * Real.pi) * u N * Real.exp (-u N ^ 2))
      atTop (𝓝 0) := by
    have ht := (hlim.comp hu).const_mul (2 * Real.sqrt (2 * Real.pi))
    rw [mul_zero] at ht
    refine ht.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    ring
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hmaj
  · exact div_nonneg (ProbabilityTheory.gaussianQ_nonneg _) (sq_nonneg _)
  · filter_upwards [hu.eventually_ge_atTop 2] with N hu2
    have hu_pos : 0 < u N := by linarith
    have hnum := gaussianQ_le_inv_sqrt_two_pi_mul_exp (by positivity : 0 < 2 * u N)
    have hden0 := inv_sqrt_two_pi_mul_one_sub_le_gaussianQ hu_pos
    have hu_sq : 4 ≤ u N ^ 2 := by nlinarith
    have hinv_le : (u N ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hden_sub : (1 / 2 : ℝ) ≤ 1 - (u N ^ 2)⁻¹ := by linarith
    have hden1 : (Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2) * Real.exp (-u N ^ 2 / 2) ≤
        ProbabilityTheory.gaussianQ (u N) := by
      refine le_trans ?_ hden0
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hden_sub (by positivity)) (Real.exp_pos _).le
    have hden_sq :
        ((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2) * Real.exp (-u N ^ 2 / 2)) ^ 2 ≤
          ProbabilityTheory.gaussianQ (u N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden1 2
    have hden_pos : 0 < ((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2) *
        Real.exp (-u N ^ 2 / 2)) ^ 2 := by positivity
    have hdiv := div_le_div₀ (by positivity) hnum hden_pos hden_sq
    refine hdiv.trans_eq ?_
    have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu0 : u N ≠ 0 := hu_pos.ne'
    have hexp_sq : (Real.exp (-u N ^ 2 / 2)) ^ 2 = Real.exp (-u N ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hexp_num : Real.exp (-(2 * u N) ^ 2 / 2) = Real.exp (-u N ^ 2) * Real.exp (-u N ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_ne : Real.exp (-u N ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hexp_num]
    calc (Real.sqrt (2 * Real.pi) * (2 * u N))⁻¹ * (Real.exp (-u N ^ 2) * Real.exp (-u N ^ 2)) /
          ((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2) * Real.exp (-u N ^ 2 / 2)) ^ 2
        = (Real.sqrt (2 * Real.pi) * (2 * u N))⁻¹ * (Real.exp (-u N ^ 2) * Real.exp (-u N ^ 2)) /
            (((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2)) ^ 2 * Real.exp (-u N ^ 2)) := by
          rw [mul_pow, hexp_sq]
      _ = 2 * Real.sqrt (2 * Real.pi) * u N * Real.exp (-u N ^ 2) := by
          field_simp [hs2p, hu0, hexp_ne]

private lemma secondMoment_term_mid_le {N p k : ℕ} (hN_pos : 0 < N)
    {u err₂ δ₀ r s ρ w : ℝ} (hu_pos : 0 < u) (hu2 : u ^ 2 ≤ 2 * Real.log 2 * (N : ℝ))
    (hu4 : 4 ≤ u ^ 2) (hp_eta : 2 * Real.log 2 * (1 - 2 * δ₀) ^ (p - 2) ≤ 1 / 4)
    (herr₂_eq : (16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u *
      Real.exp (-Real.sqrt (N : ℝ) / 4) ≤ err₂)
    (hr_eq : r = (k : ℝ) / (N : ℝ)) (hs_eq : s = 1 - 2 * r)
    (hw_eq : w = ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ))
    (hs_mem : s ∈ Set.Icc (-1 : ℝ) 1) (hs_lt : |s| < 1 - 2 * δ₀)
    (hρ_mem : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ_pos : 0 < ρ)
    (hρ_decomp : ρ = s ^ 2 * |s| ^ (p - 2)) (hs4 : 1 < s ^ 4 * (N : ℝ)) :
    w * (pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2) ≤ err₂ := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hw_nn : 0 ≤ w := by rw [hw_eq]; positivity
  let η₀ : ℝ := 1 - 2 * δ₀
  have hw_le : w ≤ Real.exp (-(N : ℝ) * s ^ 2 / 2) := by
    have hr_s : r = (1 - s) / 2 := by rw [hs_eq]; ring
    have hchoose := choose_le_exp_mul_binEntropy N k
    have hent : Real.binEntropy r ≤ Real.log 2 - s ^ 2 / 2 := by
      rw [hr_s]
      exact binEntropy_one_sub_div_two_le hs_mem
    have h2N : ((2 : ℝ) ^ N)⁻¹ = Real.exp (-(N : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) N, Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
      congr 1
      ring
    calc w = ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ) := hw_eq
      _ ≤ Real.exp (-(N : ℝ) * Real.log 2) * Real.exp ((N : ℝ) * Real.binEntropy r) := by
          rw [← h2N, hr_eq]
          exact mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ ≤ Real.exp (-(N : ℝ) * Real.log 2) *
            Real.exp ((N : ℝ) * (Real.log 2 - s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hent hN_real.le)) (by positivity)
      _ = Real.exp (-(N : ℝ) * s ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have ht_ge : 1 ≤ Real.sqrt (2 / (1 + ρ)) := by
    refine Real.one_le_sqrt.mpr ?_
    rw [le_div_iff₀ (by linarith [hρ_mem.1])]
    linarith [hρ_mem.2]
  have ht_pos : 0 < Real.sqrt (2 / (1 + ρ)) * u := by positivity
  have hpair_num : pairGaussianProb ρ u ≤
      (Real.sqrt (2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / (1 + ρ)) := by
    have h1 := pairGaussianProb_le_sum (u := u) hρ_mem
    have h2 := gaussianQ_le_inv_sqrt_two_pi_mul_exp ht_pos
    have hpre : (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 / (1 + ρ)) * u))⁻¹ ≤
        (Real.sqrt (2 * Real.pi) * u)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hu_pos.le ht_ge) (Real.sqrt_nonneg _))
    have hexp : -(Real.sqrt (2 / (1 + ρ)) * u) ^ 2 / 2 = -u ^ 2 / (1 + ρ) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two (by linarith [hρ_mem.1]))]
      ring
    rw [hexp] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le))
  have hinv_le : (u ^ 2)⁻¹ ≤ 1 / 4 :=
    (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hu_pos)).mpr
      ((by norm_num : (1 : ℝ) = (1 / 4) * 4).trans_le (mul_le_mul_of_nonneg_left hu4 (by norm_num)))
  have hq_lb : (Real.sqrt (2 * Real.pi) * u)⁻¹ * (3 / 4) * Real.exp (-u ^ 2 / 2) ≤
      ProbabilityTheory.gaussianQ u := by
    refine le_trans ?_ (inv_sqrt_two_pi_mul_one_sub_le_gaussianQ hu_pos)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.exp_pos _).le
  have hq_sq_lb : ((Real.sqrt (2 * Real.pi) * u)⁻¹ * (3 / 4) * Real.exp (-u ^ 2 / 2)) ^ 2 ≤
      ProbabilityTheory.gaussianQ u ^ 2 := pow_le_pow_left₀ (by positivity) hq_lb 2
  have hq_sq_pos : 0 < ((Real.sqrt (2 * Real.pi) * u)⁻¹ * (3 / 4) *
      Real.exp (-u ^ 2 / 2)) ^ 2 := by positivity
  have hterm_raw :
      w * (pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2) ≤
        (16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u *
          Real.exp (-(N : ℝ) * s ^ 2 / 2 - u ^ 2 / (1 + ρ) + u ^ 2) := by
    have hnum_le : w * pairGaussianProb ρ u ≤
        Real.exp (-(N : ℝ) * s ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / (1 + ρ))) :=
      mul_le_mul hw_le hpair_num (pairGaussianProb_nonneg ρ u) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum_le hq_sq_pos hq_sq_lb
    rw [← mul_div_assoc]
    refine hdiv.trans_eq ?_
    have hexp_sq : (Real.exp (-u ^ 2 / 2)) ^ 2 = Real.exp (-u ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h1 : Real.exp (-(N : ℝ) * s ^ 2 / 2) * Real.exp (-u ^ 2 / (1 + ρ)) /
        Real.exp (-u ^ 2) =
          Real.exp (-(N : ℝ) * s ^ 2 / 2 - u ^ 2 / (1 + ρ) + u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [mul_pow, mul_pow, hexp_sq]
    have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu0 : u ≠ 0 := hu_pos.ne'
    calc Real.exp (-(N : ℝ) * s ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / (1 + ρ))) /
          ((Real.sqrt (2 * Real.pi) * u)⁻¹ ^ 2 * (3 / 4) ^ 2 * Real.exp (-u ^ 2))
        = ((Real.sqrt (2 * Real.pi) * u)⁻¹ /
            ((Real.sqrt (2 * Real.pi) * u)⁻¹ ^ 2 * (3 / 4) ^ 2)) *
            (Real.exp (-(N : ℝ) * s ^ 2 / 2) * Real.exp (-u ^ 2 / (1 + ρ)) /
              Real.exp (-u ^ 2)) := by ring
      _ = ((16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u) *
            Real.exp (-(N : ℝ) * s ^ 2 / 2 - u ^ 2 / (1 + ρ) + u ^ 2) := by
          rw [h1]
          congr 1
          field_simp [hs2p, hu0]
          ring
  have hρ_le_eta : ρ ≤ s ^ 2 * η₀ ^ (p - 2) := by
    rw [hρ_decomp]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) hs_lt.le (p - 2)) (sq_nonneg s)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) * s ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hexp_le : -(N : ℝ) * s ^ 2 / 2 - u ^ 2 / (1 + ρ) + u ^ 2 ≤
      -Real.sqrt (N : ℝ) / 4 := by
    have h1p : 0 < 1 + ρ := by linarith
    have hdiv_eq : -(N : ℝ) * s ^ 2 / 2 - u ^ 2 / (1 + ρ) + u ^ 2 =
        -(N : ℝ) * s ^ 2 / 2 + u ^ 2 * (ρ / (1 + ρ)) := by
      field_simp [h1p.ne']
      ring
    have hfrac_le : ρ / (1 + ρ) ≤ ρ := div_le_self hρ_pos.le (by linarith)
    have hprod_le : u ^ 2 * (ρ / (1 + ρ)) ≤
        (2 * Real.log 2 * (N : ℝ)) * (s ^ 2 * η₀ ^ (p - 2)) := by
      refine mul_le_mul hu2 (hfrac_le.trans hρ_le_eta) ?_ (by positivity)
      exact div_nonneg hρ_pos.le h1p.le
    have hquarter : (2 * Real.log 2 * (N : ℝ)) * (s ^ 2 * η₀ ^ (p - 2)) ≤
        (N : ℝ) * s ^ 2 / 4 := by
      calc (2 * Real.log 2 * (N : ℝ)) * (s ^ 2 * η₀ ^ (p - 2))
          = (N : ℝ) * s ^ 2 * (2 * Real.log 2 * η₀ ^ (p - 2)) := by ring
        _ ≤ (N : ℝ) * s ^ 2 * (1 / 4) :=
            mul_le_mul_of_nonneg_left hp_eta (by positivity)
        _ = (N : ℝ) * s ^ 2 / 4 := by ring
    linarith
  refine hterm_raw.trans (le_trans ?_ herr₂_eq)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

private lemma secondMoment_term_small_le {N p : ℕ} (hN4 : 4 ≤ N) (hp6 : 6 ≤ p)
    {u θ s ρ : ℝ} (hu_pos : 0 < u) (hu2 : u ^ 2 ≤ 2 * Real.log 2 * (N : ℝ))
    (hu4 : 4 ≤ u ^ 2)
    (hθ_eq : ((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u ^ 2)⁻¹))⁻¹ *
        Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
      ProbabilityTheory.gaussianQ (2 * u) / ProbabilityTheory.gaussianQ u ^ 2 ≤ θ)
    (hs_mem : s ∈ Set.Icc (-1 : ℝ) 1) (hρ_eq : ρ = s ^ p) (hρ_pos : 0 < ρ)
    (hs4 : ¬ 1 < s ^ 4 * (N : ℝ)) :
    pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2 ≤ 1 + θ := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < ProbabilityTheory.gaussianQ u := ProbabilityTheory.gaussianQ_pos u
  have hs4_le : s ^ 4 ≤ (N : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hN_real]
    exact le_of_not_gt hs4
  let q : ℝ := Real.sqrt (N : ℝ)
  let rρ : ℝ := (N : ℝ)⁻¹ * q⁻¹
  have hq_ge : (2 : ℝ) ≤ q := by
    dsimp only [q]
    rw [Real.le_sqrt' (by norm_num)]
    exact_mod_cast hN4
  have hρ_le_rρ : ρ ≤ rρ := by
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs_mem.1, hs_mem.2]
    have hρ_sq : ρ ^ 2 ≤ rρ ^ 2 := by
      have heq : ρ ^ 2 = (s ^ 4) ^ 3 * (s ^ 2) ^ (p - 6) := by
        rw [hρ_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      have hrρ_sq : rρ ^ 2 = ((N : ℝ)⁻¹) ^ 3 := by
        simp only [rρ, q, mul_pow, inv_pow, Real.sq_sqrt hN_real.le]
        ring
      rw [heq, hrρ_sq]
      calc (s ^ 4) ^ 3 * (s ^ 2) ^ (p - 6)
          ≤ ((N : ℝ)⁻¹) ^ 3 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hs4_le 3)
              (pow_le_one₀ (sq_nonneg s) hs2_le) (by positivity) (by positivity)
        _ = ((N : ℝ)⁻¹) ^ 3 := mul_one _
    nlinarith [sq_nonneg ρ, (by positivity : 0 ≤ rρ)]
  have hrρ_le : rρ ≤ 1 / 8 := by
    dsimp only [rρ]
    have hN_inv : (N : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hN_real]
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
      linarith
    have hq_inv : q⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    exact (mul_le_mul hN_inv hq_inv (by positivity) (by positivity)).trans_eq (by norm_num)
  have hρ_lt_qtr : ρ < 1 / 4 := lt_of_le_of_lt (hρ_le_rρ.trans hrρ_le) (by norm_num)
  have hsplit := pairGaussianProb_le_split ⟨hρ_pos, hρ_lt_qtr⟩ hu_pos
  have hden0 := inv_sqrt_two_pi_mul_one_sub_le_gaussianQ hu_pos
  have hinv_u2 : (u ^ 2)⁻¹ ≤ 1 / 4 :=
    (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hu_pos)).mpr
      ((by norm_num : (1 : ℝ) = (1 / 4) * 4).trans_le (mul_le_mul_of_nonneg_left hu4 (by norm_num)))
  have h1u2_pos : 0 < 1 - (u ^ 2)⁻¹ := by linarith
  have h12ρ_pos : 0 < 1 - 2 * ρ := by linarith
  have h12rρ_pos : 0 < 1 - 2 * rρ := by linarith
  have hden_pos : 0 < (Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) *
      Real.exp (-u ^ 2 / 2) :=
    mul_pos (mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hu_pos))
      h1u2_pos) (Real.exp_pos _)
  have hratio_first :
      (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
          Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) / ProbabilityTheory.gaussianQ u ≤
        ((1 - 2 * rρ) * (1 - (u ^ 2)⁻¹))⁻¹ * Real.exp (4 * Real.log 2 * q⁻¹) := by
    let num : ℝ := (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
      Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2)
    have hnum_nn : 0 ≤ num := by positivity
    have hdiv : num / ProbabilityTheory.gaussianQ u ≤
        num / ((Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) * Real.exp (-u ^ 2 / 2)) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden0
    dsimp only [num] at hdiv
    have hfrac_eq :
        (Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
            Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) /
          ((Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) * Real.exp (-u ^ 2 / 2)) =
          ((1 - 2 * ρ) * (1 - (u ^ 2)⁻¹))⁻¹ * Real.exp (2 * ρ * u ^ 2) := by
      have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hu0 : u ≠ 0 := hu_pos.ne'
      have hexp_eq : Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) =
          Real.exp (-u ^ 2 / 2) * Real.exp (2 * ρ * u ^ 2) := Real.exp_add _ _
      have hexp_ne : Real.exp (-u ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
      rw [hexp_eq]
      field_simp [hs2p, hu0, hexp_ne, h1u2_pos.ne', h12ρ_pos.ne']
    refine hdiv.trans ?_
    rw [hfrac_eq]
    have hinv_le : ((1 - 2 * ρ) * (1 - (u ^ 2)⁻¹))⁻¹ ≤
        ((1 - 2 * rρ) * (1 - (u ^ 2)⁻¹))⁻¹ := by
      refine inv_anti₀ (mul_pos h12rρ_pos h1u2_pos) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h1u2_pos.le
    have hexp_arg : 2 * ρ * u ^ 2 ≤ 4 * Real.log 2 * q⁻¹ := by
      calc 2 * ρ * u ^ 2 ≤ 2 * rρ * (2 * Real.log 2 * (N : ℝ)) :=
            mul_le_mul (by linarith) hu2 (sq_nonneg u) (by positivity)
        _ = 4 * Real.log 2 * q⁻¹ := by
            dsimp only [rρ]
            field_simp [hN_real.ne']
            norm_num
    exact mul_le_mul hinv_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
  have h1 : pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2 ≤
      ((Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
        Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) * ProbabilityTheory.gaussianQ u +
        ProbabilityTheory.gaussianQ (2 * u)) / ProbabilityTheory.gaussianQ u ^ 2 :=
    div_le_div_of_nonneg_right hsplit (sq_nonneg _)
  have h2 :
      ((Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
        Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) * ProbabilityTheory.gaussianQ u +
        ProbabilityTheory.gaussianQ (2 * u)) / ProbabilityTheory.gaussianQ u ^ 2 =
      ((Real.sqrt (2 * Real.pi) * ((1 - 2 * ρ) * u))⁻¹ *
        Real.exp (-u ^ 2 / 2 + 2 * ρ * u ^ 2) / ProbabilityTheory.gaussianQ u) +
        ProbabilityTheory.gaussianQ (2 * u) / ProbabilityTheory.gaussianQ u ^ 2 := by
    field_simp [hq_pos.ne']
  linarith [h1.trans_eq h2, hratio_first, hθ_eq]

private lemma secondMoment_term_le {N p : ℕ} (hN4 : 4 ≤ N) (hp6 : 6 ≤ p)
    {u θ err₁ err₂ δ₀ : ℝ} (hu_pos : 0 < u) (hu2 : u ^ 2 ≤ 2 * Real.log 2 * (N : ℝ))
    (hu4 : 4 ≤ u ^ 2) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hp_eta : 2 * Real.log 2 * (1 - 2 * δ₀) ^ (p - 2) ≤ 1 / 4)
    (hθ_nn : 0 ≤ θ) (herr₁_nn : 0 ≤ err₁) (herr₂_nn : 0 ≤ err₂)
    (herr₁_eq : Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
      ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u) ≤ err₁)
    (herr₂_eq : (16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u *
      Real.exp (-Real.sqrt (N : ℝ) / 4) ≤ err₂)
    (hθ_eq : ((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u ^ 2)⁻¹))⁻¹ *
        Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
      ProbabilityTheory.gaussianQ (2 * u) / ProbabilityTheory.gaussianQ u ^ 2 ≤ θ)
    {k : ℕ} (hkN : k ≤ N) :
    ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ) *
        ((if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u
          else pairGaussianProb (covarianceProfile p ((k : ℝ) / (N : ℝ))) u) /
          ProbabilityTheory.gaussianQ u ^ 2) ≤
      (1 + θ) * (((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ)) + err₁ + err₂ := by
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hq_pos : 0 < ProbabilityTheory.gaussianQ u := ProbabilityTheory.gaussianQ_pos u
  let η₀ : ℝ := 1 - 2 * δ₀
  have hη₀_lt : η₀ < 1 := by dsimp only [η₀]; linarith [hδ₀.1]
  let r : ℝ := (k : ℝ) / (N : ℝ)
  let s : ℝ := 1 - 2 * r
  let ρ : ℝ := covarianceProfile p r
  let w : ℝ := ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ)
  have hw_nn : 0 ≤ w := by positivity
  by_cases hbd : k = 0 ∨ k = N ∨ η₀ ≤ |s|
  · have hq_le : (if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u
        else pairGaussianProb ρ u) ≤ ProbabilityTheory.gaussianQ u := by
      split_ifs
      · exact le_rfl
      · exact pairGaussianProb_le_gaussianQ ρ u
    have hs_ge : 1 - 2 * δ₀ ≤ |1 - 2 * r| := by
      rcases hbd with rfl | rfl | hs
      · simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero, abs_one, r]
        linarith [hδ₀.1]
      · simp only [r, div_self hN_real.ne', mul_one, show (1 : ℝ) - 2 = -1 by ring, abs_neg,
          abs_one]
        linarith [hδ₀.1]
      · exact hs
    have hchoose := choose_le_exp_mul_binEntropy_symm hN_pos hkN
      ⟨hδ₀.1.le, hδ₀.2.le.trans (by norm_num)⟩ hs_ge
    have hterm : w * ((if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u
        else pairGaussianProb ρ u) / ProbabilityTheory.gaussianQ u ^ 2) ≤ err₁ := by
      calc w * ((if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u
              else pairGaussianProb ρ u) / ProbabilityTheory.gaussianQ u ^ 2)
          ≤ w * (ProbabilityTheory.gaussianQ u / ProbabilityTheory.gaussianQ u ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hq_le (sq_nonneg _)) hw_nn
        _ = (N.choose k : ℝ) / ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u) := by
            dsimp only [w]
            field_simp [hq_pos.ne']
        _ ≤ Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
              ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u) :=
            div_le_div_of_nonneg_right hchoose (by positivity)
        _ ≤ err₁ := herr₁_eq
    have : 0 ≤ (1 + θ) * w := mul_nonneg (by linarith) hw_nn
    linarith
  · push Not at hbd
    rcases hbd with ⟨hk0, hkN', hs_lt⟩
    have hif : (if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u else pairGaussianProb ρ u) =
        pairGaussianProb ρ u := ite_eq_right_iff.mpr (by tauto)
    rw [hif]
    have hs_abs_le : |s| ≤ 1 := hs_lt.le.trans hη₀_lt.le
    have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hs_abs_le
    have hρ_eq : ρ = s ^ p := rfl
    have hρ_abs_lt : |ρ| < 1 := by
      rw [hρ_eq, abs_pow]
      exact pow_lt_one₀ (abs_nonneg s) (hs_lt.trans hη₀_lt) (by omega)
    have hρ_mem : ρ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hρ_abs_lt
    by_cases hρ_le : ρ ≤ 0
    · have hpair := pairGaussianProb_le_sq_of_nonpos hρ_mem.1.le hρ_le hu_pos
      have hterm : w * (pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2) ≤ w := by
        calc w * (pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2)
            ≤ w * (ProbabilityTheory.gaussianQ u ^ 2 / ProbabilityTheory.gaussianQ u ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpair (sq_nonneg _)) hw_nn
          _ = w := by rw [div_self (pow_ne_zero 2 hq_pos.ne'), mul_one]
      have : 0 ≤ θ * w := mul_nonneg hθ_nn hw_nn
      linarith
    · have hρ_pos : 0 < ρ := lt_of_not_ge hρ_le
      have hρ_decomp : ρ = s ^ 2 * |s| ^ (p - 2) := by
        calc ρ = |ρ| := (abs_of_pos hρ_pos).symm
          _ = |s| ^ p := by rw [hρ_eq, abs_pow]
          _ = |s| ^ (2 + (p - 2)) := by congr 1; omega
          _ = |s| ^ 2 * |s| ^ (p - 2) := pow_add _ _ _
          _ = s ^ 2 * |s| ^ (p - 2) := by rw [sq_abs]
      by_cases hs4 : 1 < s ^ 4 * (N : ℝ)
      · have herr2_bd := secondMoment_term_mid_le hN_pos hu_pos hu2 hu4 hp_eta herr₂_eq
          rfl rfl rfl hs_mem hs_lt hρ_mem hρ_pos hρ_decomp hs4
        have : 0 ≤ (1 + θ) * w := mul_nonneg (by linarith) hw_nn
        linarith
      · have hpair_div := secondMoment_term_small_le hN4 hp6 hu_pos hu2 hu4 hθ_eq hs_mem hρ_eq
          hρ_pos hs4
        have hterm : w * (pairGaussianProb ρ u / ProbabilityTheory.gaussianQ u ^ 2) ≤
            (1 + θ) * w := by
          rw [mul_comm (1 + θ) w]
          exact mul_le_mul_of_nonneg_left hpair_div hw_nn
        linarith

private lemma tendsto_theta_zero {u : ℕ → ℝ} (hu_tendsto : Tendsto u atTop atTop) :
    Tendsto (fun N : ℕ ↦
      max (0 : ℝ)
        (((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u N ^ 2)⁻¹))⁻¹ *
          Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
          ProbabilityTheory.gaussianQ (2 * u N) / ProbabilityTheory.gaussianQ (u N) ^ 2))
      atTop (𝓝 0) := by
  have hq : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq_inv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have hrρ : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hq_inv
  have hu_inv2 : Tendsto (fun N : ℕ ↦ (u N ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hu_tendsto)
  have ht1 : Tendsto (fun N : ℕ ↦
      ((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u N ^ 2)⁻¹))⁻¹ *
        Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1) atTop (𝓝 0) := by
    have hden : Tendsto (fun N : ℕ ↦
        (1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u N ^ 2)⁻¹)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrρ.const_mul 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_inv2)
    have hexp_arg : Tendsto (fun N : ℕ ↦ 4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq_inv.const_mul (4 * Real.log 2)
    have hexp : Tendsto (fun N : ℕ ↦
        Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hexp_arg
    simpa using ((hden.inv₀ one_ne_zero).mul hexp).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have ht2 := tendsto_gaussianQ_two_mul_div_sq_atTop hu_tendsto
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max (ht1.add ht2)
  simpa using hmax

private lemma tendsto_err1_zero {ε δ₀ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hδ₀_ent : Real.binEntropy δ₀ ≤ (criticalBeta ^ 2 / 2 * ε * (2 - ε)) / 2) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
      ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)))))
      atTop (𝓝 0) := by
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h2mε_pos : 0 < 2 - ε := by linarith [hε.2]
  let cε : ℝ := criticalBeta ^ 2 / 2 * ε * (2 - ε)
  have hc_pos : 0 < cε := by
    have := criticalBeta_pos
    have := hε.1
    dsimp only [cε]
    positivity
  let u : ℕ → ℝ := fun N ↦ Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  have hu_tendsto : Tendsto u atTop atTop := by
    have hc : 0 < criticalBeta * (1 - ε) := mul_pos criticalBeta_pos h1mε_pos
    have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (hs.atTop_mul_const hc).congr fun N ↦ by dsimp only [u]; ring
  let C₁ : ℝ := 2 * Real.sqrt (2 * Real.pi) * criticalBeta * (1 - ε)
  have hC₁_pos : 0 < C₁ := by
    have := criticalBeta_pos
    dsimp only [C₁]
    positivity
  have hmaj : Tendsto (fun N : ℕ ↦
      C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-(cε / 2) * (N : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_poly_mul_exp_neg_linear_atTop (cε / 2) (half_pos hc_pos)).const_mul C₁
  refine squeeze_zero' ?_ ?_ hmaj
  · refine Eventually.of_forall fun N ↦ ?_
    exact mul_nonneg (by positivity)
      (div_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity) (ProbabilityTheory.gaussianQ_nonneg _)))
  · filter_upwards [eventually_ge_atTop 1, hu_tendsto.eventually_ge_atTop 2] with N hN hu2
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hu_pos : 0 < u N := by dsimp only [u]; linarith
    have hq_lb := inv_sqrt_two_pi_mul_one_sub_le_gaussianQ hu_pos
    have hu_sq : 4 ≤ u N ^ 2 := by dsimp only [u] at hu2 ⊢; nlinarith
    have hinv_le : (u N ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have h12 : (1 / 2 : ℝ) ≤ 1 - (u N ^ 2)⁻¹ := by linarith
    have h2N_exp : (2 : ℝ) ^ N * Real.exp (-u N ^ 2 / 2) = Real.exp ((N : ℝ) * cε) := by
      have h2N : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2)) := by
        have hlog2 : Real.log 2 = criticalBeta ^ 2 / 2 := by rw [criticalBeta_sq]; ring
        rw [← Real.rpow_natCast (2 : ℝ) N, Real.rpow_def_of_pos two_pos, hlog2]
        ring_nf
      have hu2_eq : u N ^ 2 = criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ) := by
        dsimp only [u]
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_real.le]
        ring
      rw [h2N, ← Real.exp_add, hu2_eq]
      congr 1
      dsimp only [cε]
      ring
    have hsqrt : Real.sqrt (2 * Real.pi) * u N =
        Real.sqrt (2 * Real.pi) * criticalBeta * (1 - ε) * Real.sqrt (N : ℝ) := by
      dsimp only [u]
      ring
    have hE_lb : (C₁ * Real.sqrt (N : ℝ))⁻¹ * Real.exp ((N : ℝ) * cε) ≤
        (2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (u N) := by
      calc (C₁ * Real.sqrt (N : ℝ))⁻¹ * Real.exp ((N : ℝ) * cε)
          = (2 : ℝ) ^ N * ((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 / 2) *
              Real.exp (-u N ^ 2 / 2)) := by
            rw [← h2N_exp]
            rw [show C₁ * Real.sqrt (N : ℝ) = 2 * (Real.sqrt (2 * Real.pi) * u N) by
              dsimp only [C₁]; rw [hsqrt]; ring, mul_inv]
            ring
        _ ≤ (2 : ℝ) ^ N * ((Real.sqrt (2 * Real.pi) * u N)⁻¹ * (1 - (u N ^ 2)⁻¹) *
              Real.exp (-u N ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h12 (by positivity)) (Real.exp_pos _).le)
              (by positivity)
        _ ≤ (2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (u N) :=
            mul_le_mul_of_nonneg_left hq_lb (by positivity)
    have hE_lb_pos : 0 < (C₁ * Real.sqrt (N : ℝ))⁻¹ * Real.exp ((N : ℝ) * cε) := by positivity
    have hdiv := div_le_div_of_nonneg_left
      (Real.exp_pos ((N : ℝ) * Real.binEntropy δ₀)).le hE_lb_pos hE_lb
    calc ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
            ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (u N)))
        ≤ ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
            ((C₁ * Real.sqrt (N : ℝ))⁻¹ * Real.exp ((N : ℝ) * cε))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) *
            Real.exp ((N : ℝ) * (Real.binEntropy δ₀ - cε))) := by
          have hexp_sub : Real.exp ((N : ℝ) * Real.binEntropy δ₀) / Real.exp ((N : ℝ) * cε) =
              Real.exp ((N : ℝ) * (Real.binEntropy δ₀ - cε)) := by
            rw [← Real.exp_sub]
            congr 1
            ring
          have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real).ne'
          rw [← hexp_sub]
          field_simp [hC₁_pos.ne', hsN_ne]
      _ ≤ C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-(cε / 2) * (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC₁_pos.le
          have hδ₀_ent' : Real.binEntropy δ₀ ≤ cε / 2 := hδ₀_ent
          exact Real.exp_le_exp.mpr (by nlinarith [hδ₀_ent', hN_real])

private lemma secondMoment_ratio_ge_of_ge_four
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {p : ℕ} (hp6 : 6 ≤ p)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hp_eta : 2 * Real.log 2 * (1 - 2 * δ₀) ^ (p - 2) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (hN4 : 4 ≤ N) (hu2 : 2 ≤ Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) :
    (1 +
      max (0 : ℝ)
        (((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) *
            (1 - ((Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) ^ 2)⁻¹))⁻¹ *
          Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
          ProbabilityTheory.gaussianQ (2 * (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε))) /
            ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) ^ 2) +
      ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
        ((2 : ℝ) ^ N *
          ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)))) +
      ((N : ℝ) + 1) * ((16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) *
        (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) * Real.exp (-Real.sqrt (N : ℝ) / 4)))⁻¹ ≤
      (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ) ^ 2 /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ^ 2 ∂μ := by
  have := hg.isProbabilityMeasure
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let u : ℝ := Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu4 : 4 ≤ u ^ 2 := by dsimp only [u] at hu2 ⊢; nlinarith
  have hu2_le : u ^ 2 ≤ 2 * Real.log 2 * (N : ℝ) := by
    dsimp only [u]
    rw [mul_pow, mul_pow, Real.sq_sqrt hN_real.le, criticalBeta_sq]
    have h1mε_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    have hlog2 : 0 ≤ 2 * Real.log 2 * (N : ℝ) :=
      mul_nonneg (mul_nonneg two_pos.le (Real.log_nonneg (by norm_num))) hN_real.le
    calc (N : ℝ) * (2 * Real.log 2) * (1 - ε) ^ 2
        = 2 * Real.log 2 * (N : ℝ) * (1 - ε) ^ 2 := by ring
      _ ≤ 2 * Real.log 2 * (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h1mε_le hlog2
      _ = 2 * Real.log 2 * (N : ℝ) := mul_one _
  let Z : Ω → ℝ := fun ω ↦ ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ)
  let E : ℝ := ∫ ω, Z ω ∂μ
  let E2 : ℝ := ∫ ω, Z ω ^ 2 ∂μ
  have hE_eq : E = (2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u :=
    integral_card_largeFluctuationSet_eq hN_pos hg ε
  have hE_pos : 0 < E := by
    rw [hE_eq]
    exact mul_pos (by positivity) (ProbabilityTheory.gaussianQ_pos _)
  have hZ_Lp : MemLp Z 2 μ := memLp_two_card_largeFluctuationSet hN_pos hg ε
  have hE2_ge : E ^ 2 ≤ E2 := by
    have hvar : 0 ≤ Var[Z; μ] := variance_nonneg Z μ
    rw [variance_eq_sub hZ_Lp] at hvar
    change E2 - E ^ 2 ≥ 0 at hvar
    linarith
  have hE2_pos : 0 < E2 := lt_of_lt_of_le (sq_pos_of_pos hE_pos) hE2_ge
  have hE2_le := integral_sq_card_largeFluctuationSet_le hN_pos (by omega : 1 ≤ p) hg ε
  let θ : ℝ := max 0
    (((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u ^ 2)⁻¹))⁻¹ *
      Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
      ProbabilityTheory.gaussianQ (2 * u) / ProbabilityTheory.gaussianQ u ^ 2)
  let err₁ : ℝ :=
    Real.exp ((N : ℝ) * Real.binEntropy δ₀) / ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u)
  let err₂ : ℝ := (16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u * Real.exp (-Real.sqrt (N : ℝ) / 4)
  let q : ℕ → ℝ := fun k ↦
    if k = 0 ∨ k = N then ProbabilityTheory.gaussianQ u
    else pairGaussianProb (covarianceProfile p ((k : ℝ) / (N : ℝ))) u
  have hstep1 : E2 / E ^ 2 ≤
      ((2 : ℝ) ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k) /
        ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u) ^ 2 := by
    rw [← hE_eq]
    exact div_le_div_of_nonneg_right hE2_le (sq_nonneg _)
  have hstep2 :
      ((2 : ℝ) ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q k) /
        ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u) ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ) * (q k / ProbabilityTheory.gaussianQ u ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hq_ne : ProbabilityTheory.gaussianQ u ≠ 0 := (ProbabilityTheory.gaussianQ_pos _).ne'
    field_simp [hq_ne]
  have hstep3 :
      ∑ k ∈ Finset.range (N + 1),
        ((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ) * (q k / ProbabilityTheory.gaussianQ u ^ 2) ≤
      ∑ k ∈ Finset.range (N + 1),
        ((1 + θ) * (((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ)) + err₁ + err₂) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hθ_nn : 0 ≤ θ := le_max_left _ _
    have herr₁_nn : 0 ≤ err₁ :=
      div_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity) (ProbabilityTheory.gaussianQ_pos _).le)
    have herr₂_nn : 0 ≤ err₂ := by
      dsimp only [err₂]
      positivity
    exact secondMoment_term_le hN4 hp6 hu_pos hu2_le hu4 hδ₀ hp_eta hθ_nn herr₁_nn herr₂_nn
      le_rfl le_rfl (le_max_right _ _) hkN
  have hstep4 :
      ∑ k ∈ Finset.range (N + 1),
        ((1 + θ) * (((2 : ℝ) ^ N)⁻¹ * (N.choose k : ℝ)) + err₁ + err₂) =
      1 + θ + ((N : ℝ) + 1) * err₁ + ((N : ℝ) + 1) * err₂ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_binom_weights_eq_one, mul_one, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [hstep2] at hstep1
  have hsum_div : E2 / E ^ 2 ≤ 1 + θ + ((N : ℝ) + 1) * err₁ + ((N : ℝ) + 1) * err₂ :=
    hstep1.trans (hstep3.trans_eq hstep4)
  have hinv_le := inv_anti₀ (div_pos hE2_pos (sq_pos_of_pos hE_pos)) hsum_div
  rwa [inv_div] at hinv_le

private lemma tendsto_sq_integral_card_largeFluctuationSet_aux
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {p : ℕ} (hp6 : 6 ≤ p)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hδ₀_ent : Real.binEntropy δ₀ ≤ (criticalBeta ^ 2 / 2 * ε * (2 - ε)) / 2)
    (hp_eta : 2 * Real.log 2 * (1 - 2 * δ₀) ^ (p - 2) ≤ 1 / 4)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ)
    (hg : ∀ N, IsStandardNormalDisorder (μ N) (g N)) :
    Tendsto (fun N ↦
      (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)) ^ 2 /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ^ 2 ∂(μ N))
      atTop (𝓝 1) := by
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  let u : ℕ → ℝ := fun N ↦ Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  have hu_tendsto : Tendsto u atTop atTop := by
    have hc : 0 < criticalBeta * (1 - ε) := mul_pos criticalBeta_pos h1mε_pos
    have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (hs.atTop_mul_const hc).congr fun N ↦ by dsimp only [u]; ring
  have hθ_tendsto := tendsto_theta_zero hu_tendsto
  have herr₁_tendsto := tendsto_err1_zero hε hδ₀_ent
  have herr₂_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) *
      ((16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u N * Real.exp (-Real.sqrt (N : ℝ) / 4)))
      atTop (𝓝 0) := by
    let C₂ : ℝ := (16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * criticalBeta * (1 - ε)
    have ht := (tendsto_poly_mul_exp_neg_sqrt_atTop (1 / 4) (by norm_num)).const_mul C₂
    rw [mul_zero] at ht
    refine ht.congr fun N ↦ ?_
    dsimp only [u, C₂]
    rw [show -(1 / 4 : ℝ) * Real.sqrt (N : ℝ) = -Real.sqrt (N : ℝ) / 4 by ring]
    ring
  have hlow_lim : Tendsto
      (fun N : ℕ ↦
        (1 +
          max (0 : ℝ)
            (((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u N ^ 2)⁻¹))⁻¹ *
              Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
              ProbabilityTheory.gaussianQ (2 * u N) / ProbabilityTheory.gaussianQ (u N) ^ 2) +
          ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
            ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (u N))) +
          ((N : ℝ) + 1) *
            ((16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u N * Real.exp (-Real.sqrt (N : ℝ) / 4)))⁻¹)
      atTop (𝓝 1) := by
    have hden : Tendsto
        (fun N : ℕ ↦
          1 +
            max (0 : ℝ)
              (((1 - 2 * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) * (1 - (u N ^ 2)⁻¹))⁻¹ *
                Real.exp (4 * Real.log 2 * (Real.sqrt (N : ℝ))⁻¹) - 1 +
                ProbabilityTheory.gaussianQ (2 * u N) / ProbabilityTheory.gaussianQ (u N) ^ 2) +
            ((N : ℝ) + 1) * (Real.exp ((N : ℝ) * Real.binEntropy δ₀) /
              ((2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (u N))) +
            ((N : ℝ) + 1) *
              ((16 / 9 : ℝ) * Real.sqrt (2 * Real.pi) * u N * Real.exp (-Real.sqrt (N : ℝ) / 4)))
        atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hθ_tendsto).add herr₁_tendsto).add
        herr₂_tendsto
    simpa using hden.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4, hu_tendsto.eventually_ge_atTop 2] with N hN4 hu2
    exact secondMoment_ratio_ge_of_ge_four hε hp6 hδ₀ hp_eta (hg N) hN4 hu2
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := (hg N).isProbabilityMeasure
    have hN_pos : 0 < N := by omega
    let Z : Ω N → ℝ := fun ω ↦ ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ)
    have hE_eq := integral_card_largeFluctuationSet_eq hN_pos (hg N) ε
    have hE_pos : 0 < ∫ ω, Z ω ∂(μ N) := by
      change 0 < ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)
      rw [hE_eq]
      exact mul_pos (by positivity) (ProbabilityTheory.gaussianQ_pos _)
    have hZ_Lp : MemLp Z 2 (μ N) := memLp_two_card_largeFluctuationSet hN_pos (hg N) ε
    have hE2_ge : (∫ ω, Z ω ∂(μ N)) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂(μ N) := by
      have hvar : 0 ≤ Var[Z; μ N] := variance_nonneg Z (μ N)
      rw [variance_eq_sub hZ_Lp] at hvar
      change (∫ ω, Z ω ^ 2 ∂(μ N)) - (∫ ω, Z ω ∂(μ N)) ^ 2 ≥ 0 at hvar
      linarith
    have hE2_pos : 0 < ∫ ω, Z ω ^ 2 ∂(μ N) := lt_of_lt_of_le (sq_pos_of_pos hE_pos) hE2_ge
    exact (div_le_one hE2_pos).mpr hE2_ge

/-- Second-moment concentration (Gamarnik–Jagannath–Kızıldağ): for every $\varepsilon \in (0, 1)$,
there exists $p_0 \in \mathbb{N}$ such that for all $p \ge p_0$,
$\mathbb{E}[|\mathcal{L}_\varepsilon|]^2 / \mathbb{E}[|\mathcal{L}_\varepsilon|^2] \to 1$ as
$N \to \infty$. -/
theorem tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
        (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
        (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
        Tendsto (fun N ↦
          (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)) ^ 2 /
            ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ^ 2 ∂(μ N))
          atTop (𝓝 1) := by
  have h2mε_pos : 0 < 2 - ε := by linarith [hε.2]
  have hc_pos : 0 < criticalBeta ^ 2 / 2 * ε * (2 - ε) := by
    have := criticalBeta_pos
    have := hε.1
    positivity
  let cε : ℝ := criticalBeta ^ 2 / 2 * ε * (2 - ε)
  obtain ⟨δ', hδ'_pos, hδ'_cont⟩ :=
    Metric.tendsto_nhds_nhds.mp (Real.binEntropy_continuous.continuousAt (x := (0 : ℝ)))
      (cε / 2) (half_pos hc_pos)
  let δ₀ : ℝ := min (1 / 8 : ℝ) (δ' / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ'_pos)
  have hδ₀_le : δ₀ ≤ 1 / 8 := min_le_left _ _
  have hδ₀_ent : Real.binEntropy δ₀ ≤ cε / 2 := by
    have hlt := hδ'_cont (show dist δ₀ 0 < δ' by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ'_pos))
    rw [Real.binEntropy_zero, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  let η₀ : ℝ := 1 - 2 * δ₀
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  have hη₀_lt : η₀ < 1 := by dsimp only [η₀]; linarith
  have hpow_lim : Tendsto (fun m : ℕ ↦ 2 * Real.log 2 * η₀ ^ m) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hη₀_pos.le hη₀_lt).const_mul
      (2 * Real.log 2)
    simpa only [mul_zero] using ht
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hpow_lim (1 / 4) (by norm_num))
  refine ⟨max 6 (m₀ + 2), fun p hp Ω _ μ g hg ↦ ?_⟩
  have hp6 : 6 ≤ p := (le_max_left _ _).trans hp
  have hp_eta : 2 * Real.log 2 * η₀ ^ (p - 2) ≤ 1 / 4 := by
    have hm_le : m₀ ≤ p - 2 := by
      have := (le_max_right 6 (m₀ + 2)).trans hp
      omega
    have hdist := hm₀ (p - 2) hm_le
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  exact tendsto_sq_integral_card_largeFluctuationSet_aux hε hp6
    ⟨hδ₀_pos, hδ₀_le.trans_lt (by norm_num)⟩ hδ₀_ent hp_eta μ g hg

end SecondMomentConcentration

end Papers.arxiv_2605_14681
