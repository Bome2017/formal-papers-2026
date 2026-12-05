module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.TwoTimePropagators

import PaperLib.Probability.GaussianTail.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Importance Sampling Exponential Tilting and Exact Reweighting (`Supp_Mat.tex` Secs. 1–2)

This module formalizes the one-time and two-time rare-event importance-sampling schemes in
Sections 1 and 2 of `Supp_Mat.tex`:

* `singleTiltNorm`, `tiltedProbPlus`, `tiltedProbMinus`, `tiltedProbZero`, `singleTiltNorm_pos`,
  `tiltedProb_valid` — single-particle exponential biasing and normalization (`Supp_Mat.tex`
  Eq. (2), `eq: biased_prob`).
* `directCurrentPMF`, `tiltedCurrentPMF`, `directCurrentPMF_eq_reweighted` — exact `N`-particle
  one-time current distribution reweighting `P(Q) = Z e^{-β Q} P_β(Q)` (`Supp_Mat.tex` Eq. (3),
  `eq: bias_relation`).
* `aoupProbPlus`, `aoupProbMinus`, `singleTiltNorm_aoupProb_eq_singleParticleFactor`,
  `existsUnique_maxwellBoltzmann_quantile` — AOUP crossing probabilities and Maxwell–Boltzmann
  inverse-transform velocity quantiles (`Supp_Mat.tex` Eqs. (6)–(9), `eq: u_array_1`,
  `eq: u_array_2`).
* `twoTimeTiltNorm`, `twoTimeTiltedProb`, `twoTimeTiltNorm_pos`, `twoTimeTiltedProb_valid`,
  `twoTimeDirectPMF`, `twoTimeTiltedPMF`, `twoTimeDirectPMF_eq_reweighted`, `aoupTwoTimeProb`,
  `aoupTwoTimeProb_forbidden_zero`, `twoTimeTiltNorm_aoupTwoTimeProb_eq` — two-time 7-scenario
  transition probabilities and exact joint reweighting
  `P_{t₁, t₂}(Q₁, Q₂) = Z e^{-β₁ Q₁ - β₂ Q₂} P_{t₁, t₂}^{β₁, β₂}(Q₁, Q₂)` (`Supp_Mat.tex`
  Eqs. (11)–(14), `eq:two_time_indicator`, `eq:biased_to_unbiased`).

## Source correspondence

* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section 1 (`eq: biased_prob`, `eq: bias_relation`,
  `AA:positive_probability`, `eq: u_array_1`, `eq: u_array_2`) and Section 2
  (`eq:two_time_indicator`, `eq:biased_to_unbiased`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### Importance-sampling exponential tilting and exact reweighting (`Supp_Mat.tex` Secs. 1–2) -/

section ImportanceSampling

/-- Single-particle current outcome values `+1, -1, 0` indexed by `Fin 3`. -/
def currentSpinVal : Fin 3 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 0

/-- Direct single-particle outcome probability `(p^+, p^-, 1 - p^+ - p^-)` (`Supp_Mat.tex` Eq. (1)).
-/
def singleStepProb (pPlus pMinus : ℝ) : Fin 3 → ℝ
  | 0 => pPlus
  | 1 => pMinus
  | 2 => 1 - pPlus - pMinus

/-- Single-particle exponential tilting normalization `z_j = p_j^+ e^\beta + p_j^- e^{-\beta} +
1 - p_j^+ - p_j^-` (`Supp_Mat.tex` Eq. (2), `eq: biased_prob`). -/
def singleTiltNorm (pPlus pMinus β : ℝ) : ℝ :=
  pPlus * Real.exp β + pMinus * Real.exp (-β) + 1 - pPlus - pMinus

/-- Exponentially biased positive-crossing probability `p_j^{+,\beta} = p_j^+ e^\beta / z_j`
(`Supp_Mat.tex` Eq. (2), `eq: biased_prob`). -/
def tiltedProbPlus (pPlus pMinus β : ℝ) : ℝ :=
  pPlus * Real.exp β / singleTiltNorm pPlus pMinus β

/-- Exponentially biased negative-crossing probability `p_j^{-,\beta} = p_j^- e^{-\beta} / z_j`
(`Supp_Mat.tex` Eq. (2), `eq: biased_prob`). -/
def tiltedProbMinus (pPlus pMinus β : ℝ) : ℝ :=
  pMinus * Real.exp (-β) / singleTiltNorm pPlus pMinus β

/-- Exponentially biased zero-crossing probability `p_j^{0,\beta} = (1 - p_j^+ - p_j^-) / z_j`
(`Supp_Mat.tex` Eq. (2), `eq: biased_prob`). -/
def tiltedProbZero (pPlus pMinus β : ℝ) : ℝ :=
  (1 - pPlus - pMinus) / singleTiltNorm pPlus pMinus β

/-- Strict positivity `z_j > 0` for all valid probabilities `p^+, p^- \ge 0`, `p^+ + p^- \le 1`
and every bias parameter `\beta \in \mathbb{R}`. -/
theorem singleTiltNorm_pos {pPlus pMinus : ℝ}
    (hpP : 0 ≤ pPlus) (hpM : 0 ≤ pMinus) (hsum : pPlus + pMinus ≤ 1) (β : ℝ) :
    0 < singleTiltNorm pPlus pMinus β := by
  rw [singleTiltNorm]
  have he1 : 0 < Real.exp β := Real.exp_pos β
  have he2 : 0 < Real.exp (-β) := Real.exp_pos (-β)
  rcases lt_or_eq_of_le hsum with hlt | heq
  · have h1 : 0 ≤ pPlus * Real.exp β := mul_nonneg hpP he1.le
    have h2 : 0 ≤ pMinus * Real.exp (-β) := mul_nonneg hpM he2.le
    linarith
  · rcases lt_or_eq_of_le hpP with hpP_pos | rfl
    · have h1 : 0 < pPlus * Real.exp β := mul_pos hpP_pos he1
      have h2 : 0 ≤ pMinus * Real.exp (-β) := mul_nonneg hpM he2.le
      linarith
    · have hpM1 : pMinus = 1 := by linarith
      subst hpM1
      linarith [one_mul (Real.exp (-β))]

/-- Nonnegativity and normalization `p^{+,\beta} + p^{-,\beta} + p^{0,\beta} = 1` of the biased
single-particle probabilities (`Supp_Mat.tex` Eq. (2), `eq: biased_prob`). -/
theorem tiltedProb_valid {pPlus pMinus : ℝ}
    (hpP : 0 ≤ pPlus) (hpM : 0 ≤ pMinus) (hsum : pPlus + pMinus ≤ 1) (β : ℝ) :
    0 ≤ tiltedProbPlus pPlus pMinus β ∧
      0 ≤ tiltedProbMinus pPlus pMinus β ∧
      0 ≤ tiltedProbZero pPlus pMinus β ∧
      tiltedProbPlus pPlus pMinus β + tiltedProbMinus pPlus pMinus β +
        tiltedProbZero pPlus pMinus β = 1 := by
  have hz := singleTiltNorm_pos hpP hpM hsum β
  refine ⟨div_nonneg (mul_nonneg hpP (Real.exp_pos _).le) hz.le,
    div_nonneg (mul_nonneg hpM (Real.exp_pos _).le) hz.le,
    div_nonneg (by linarith) hz.le, ?_⟩
  simp only [tiltedProbPlus, tiltedProbMinus, tiltedProbZero]
  rw [← add_div, ← add_div]
  have hnum : pPlus * Real.exp β + pMinus * Real.exp (-β) + (1 - pPlus - pMinus) =
      singleTiltNorm pPlus pMinus β := by rw [singleTiltNorm]; ring
  rw [hnum, div_self hz.ne']

/-- Exact `N`-particle discrete probability `P(Q_t = Q)` of integrated current `Q \in \mathbb{Z}`
under independent single-particle crossing probabilities `(p_j^+, p_j^-)`. -/
def directCurrentPMF (N : ℕ) (pPlus pMinus : Fin N → ℝ) (Q : ℤ) : ℝ :=
  ∑ σ : Fin N → Fin 3 with (∑ j : Fin N, currentSpinVal (σ j)) = Q,
    ∏ j : Fin N, singleStepProb (pPlus j) (pMinus j) (σ j)

/-- Exact `N`-particle discrete probability `P_\beta(Q_t = Q)` under the exponentially tilted
probabilities `(p_j^{+,\beta}, p_j^{-,\beta}, p_j^{0,\beta})`. -/
def tiltedCurrentPMF (N : ℕ) (pPlus pMinus : Fin N → ℝ) (β : ℝ) (Q : ℤ) : ℝ :=
  directCurrentPMF N (fun j => tiltedProbPlus (pPlus j) (pMinus j) β)
    (fun j => tiltedProbMinus (pPlus j) (pMinus j) β) Q

/-- Exact importance-sampling reweighting identity `P(Q) = Z e^{-\beta Q} P_\beta(Q)` with
`Z = \prod_{j=1}^N z_j` (`Supp_Mat.tex` Eq. (3), `eq: bias_relation`). -/
theorem directCurrentPMF_eq_reweighted (N : ℕ) (pPlus pMinus : Fin N → ℝ)
    (hp : ∀ j, 0 ≤ pPlus j ∧ 0 ≤ pMinus j ∧ pPlus j + pMinus j ≤ 1) (β : ℝ) (Q : ℤ) :
    directCurrentPMF N pPlus pMinus Q =
      (∏ j : Fin N, singleTiltNorm (pPlus j) (pMinus j) β) *
        Real.exp (-β * (Q : ℝ)) * tiltedCurrentPMF N pPlus pMinus β Q := by
  simp only [tiltedCurrentPMF, directCurrentPMF]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hQ : (∑ j : Fin N, currentSpinVal (σ j)) = Q := (Finset.mem_filter.mp hσ).2
  have hstep : ∀ j : Fin N,
      singleStepProb (tiltedProbPlus (pPlus j) (pMinus j) β)
        (tiltedProbMinus (pPlus j) (pMinus j) β) (σ j) =
      singleStepProb (pPlus j) (pMinus j) (σ j) *
        Real.exp (β * (currentSpinVal (σ j) : ℝ)) /
        singleTiltNorm (pPlus j) (pMinus j) β := fun j => by
    have hz := (singleTiltNorm_pos (hp j).1 (hp j).2.1 (hp j).2.2 β).ne'
    match σ j with
    | 0 => simp [singleStepProb, tiltedProbPlus, currentSpinVal]
    | 1 => simp [singleStepProb, tiltedProbMinus, currentSpinVal]
    | 2 =>
      simp only [singleStepProb, tiltedProbPlus, tiltedProbMinus, currentSpinVal, Int.cast_zero,
        mul_zero, Real.exp_zero, mul_one]
      field_simp [hz]; rw [singleTiltNorm]; ring
  simp_rw [hstep, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hZ_ne : (∏ j : Fin N, singleTiltNorm (pPlus j) (pMinus j) β) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      (singleTiltNorm_pos (hp j).1 (hp j).2.1 (hp j).2.2 β).ne'
  have hsum_cast : (∑ j : Fin N, β * (currentSpinVal (σ j) : ℝ)) = β * (Q : ℝ) := by
    rw [← Finset.mul_sum, ← Int.cast_sum, hQ]
  rw [hsum_cast]
  field_simp [hZ_ne]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- Quenched single-particle positive crossing probability `p_{y, u}^+` (`Supp_Mat.tex` Eq. (9)). -/
def aoupProbPlus (D τ pe t y u : ℝ) : ℝ :=
  if y ≤ 0 then ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x else 0

/-- Quenched single-particle negative crossing probability `p_{y, u}^-` (`Supp_Mat.tex` Eq. (9)). -/
def aoupProbMinus (D τ pe t y u : ℝ) : ℝ :=
  if y ≤ 0 then 0 else ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x

/-- Identification of `singleTiltNorm` on `(aoupProbPlus, aoupProbMinus)` with
`singleParticleFactor` (`Supp_Mat.tex` Eqs. (2) and (9)). -/
theorem singleTiltNorm_aoupProb_eq_singleParticleFactor (D τ pe t β y u : ℝ) :
    singleTiltNorm (aoupProbPlus D τ pe t y u) (aoupProbMinus D τ pe t y u) β =
      singleParticleFactor D τ pe t β y u := by
  by_cases hy : y ≤ 0
  · simp only [singleTiltNorm, aoupProbPlus, aoupProbMinus, ite_eq_left hy,
      singleParticleFactor_of_nonpos hy]; ring
  · simp only [singleTiltNorm, aoupProbPlus, aoupProbMinus, ite_eq_right hy,
      singleParticleFactor_of_pos (lt_of_not_ge hy)]; ring

/-- Inverse-transform sampling relation `\mathrm{CDF}(u) = \int_{-\infty}^u p(v)\,dv = k` for the
Maxwell–Boltzmann velocity distribution (`Supp_Mat.tex` Eqs. (6)–(7), `eq: u_array_1`,
`eq: u_array_2`). -/
theorem existsUnique_maxwellBoltzmann_quantile {D τ pe k : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! u : ℝ, (∫ v in Iic u, maxwellBoltzmannPDF D τ pe v) = k := by
  let s : ℝ := √(D * pe ^ 2 / τ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hcdf_eq : ∀ u : ℝ, (∫ v in Iic u, maxwellBoltzmannPDF D τ pe v) =
      1 - TauCeti.Real.erfc (u / (√2 * s)) / 2 := fun u => by
    simp_rw [maxwellBoltzmannPDF_apply]
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 hv_ne u]
    have hsqrt : √(2 * (Real.toNNReal (D * pe ^ 2 / τ) : ℝ)) = √2 * s := by
      rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_mul zero_le_two]
    rw [sub_zero, hsqrt, TauCeti.Real.erfc_def]; ring
  -- Continuous strictly increasing bijection from `ℝ` onto `(0, 1)`:
  let F : ℝ → ℝ := fun u => 1 - TauCeti.Real.erfc (u / (√2 * s)) / 2
  have hc_pos : 0 < √2 * s := by positivity
  have hstrict : StrictMono F := fun u1 u2 hu => by
    dsimp only [F]
    have hdiv : u1 / (√2 * s) < u2 / (√2 * s) := div_lt_div_of_pos_right hu hc_pos
    have her : TauCeti.Real.erfc (u2 / (√2 * s)) < TauCeti.Real.erfc (u1 / (√2 * s)) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun w => -TauCeti.Real.erfc w)
          (2 / √π * Real.exp (-x ^ 2)) x := fun x =>
        (TauCeti.Real.hasDerivAt_erfc x).neg.congr_deriv (by ring)
      have hm := strictMonoOn_of_deriv_pos convex_univ
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        fun x _ => by rw [(hd x).deriv]; positivity
      have hlt := hm trivial trivial hdiv
      linarith
    linarith
  have hcont : Continuous F :=
    continuous_const.sub
      ((TauCeti.Real.continuous_erfc.comp (continuous_id.div_const _)).div_const 2)
  have hlim_top : Tendsto F atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => TauCeti.Real.erfc (u / (√2 * s))) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp (tendsto_id.atTop_div_const hc_pos)
    simpa [F] using tendsto_const_nhds.sub (h1.div_const 2)
  have hlim_bot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => TauCeti.Real.erfc (u / (√2 * s))) atBot (𝓝 2) := by
      have hneg : Tendsto (fun u : ℝ => -(u / (√2 * s))) atBot atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const hc_pos)
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (TauCeti.Real.tendsto_erfc_atTop.comp hneg)
      rw [sub_zero] at h2
      exact h2.congr fun u => by
        dsimp only [Function.comp_apply]; rw [TauCeti.Real.erfc_neg]; ring
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h1.div_const 2)
    norm_num at hsub
    exact hsub
  obtain ⟨a, ha⟩ := (hlim_bot.eventually (gt_mem_nhds hk0)).exists
  obtain ⟨b, hb⟩ := (hlim_top.eventually (lt_mem_nhds hk1)).exists
  have hab : a < b := by
    by_contra hba
    have hle := hstrict.monotone (not_lt.mp hba)
    linarith
  have hmem : k ∈ Icc (F a) (F b) := ⟨ha.le, hb.le⟩
  obtain ⟨u0, _, hu0⟩ := intermediate_value_Icc hab.le hcont.continuousOn hmem
  refine ⟨u0, by dsimp only; rw [hcdf_eq]; exact hu0, fun u hu => ?_⟩
  dsimp only at hu
  rw [hcdf_eq] at hu
  exact hstrict.injective (hu.trans hu0.symm)

/-! #### Two-time importance sampling (`Supp_Mat.tex` Sec. 2, Eqs. (11)–(14)) -/

/-- Two-time single-particle exponential tilting normalization
`z_j = \sum_{m, n} p_j^{m, n} e^{m \beta_1 + n \beta_2}` (`Supp_Mat.tex` Eq. (13)). -/
def twoTimeTiltNorm (p : Fin 3 → Fin 3 → ℝ) (β1 β2 : ℝ) : ℝ :=
  ∑ m : Fin 3, ∑ n : Fin 3,
    p m n * Real.exp ((currentSpinVal m : ℝ) * β1 + (currentSpinVal n : ℝ) * β2)

/-- Exponentially biased two-time transition probability
`p_j^{(m, n), (\beta_1, \beta_2)} = p_j^{m, n} e^{m \beta_1 + n \beta_2} / z_j`
(`Supp_Mat.tex` Eq. (12)). -/
def twoTimeTiltedProb (p : Fin 3 → Fin 3 → ℝ) (β1 β2 : ℝ) (m n : Fin 3) : ℝ :=
  p m n * Real.exp ((currentSpinVal m : ℝ) * β1 + (currentSpinVal n : ℝ) * β2) /
    twoTimeTiltNorm p β1 β2

/-- Strict positivity `z_j > 0` for any nonnegative normalized joint transition table `p`. -/
theorem twoTimeTiltNorm_pos {p : Fin 3 → Fin 3 → ℝ}
    (hp_nn : ∀ m n, 0 ≤ p m n) (hp_sum : (∑ m : Fin 3, ∑ n : Fin 3, p m n) = 1)
    (β1 β2 : ℝ) :
    0 < twoTimeTiltNorm p β1 β2 := by
  by_contra hle
  push Not at hle
  have hterm_nn : ∀ m n : Fin 3, 0 ≤ p m n *
      Real.exp ((currentSpinVal m : ℝ) * β1 + (currentSpinVal n : ℝ) * β2) :=
    fun m n => mul_nonneg (hp_nn m n) (Real.exp_pos _).le
  have hall_zero : ∀ m n : Fin 3, p m n = 0 := by
    intro m n
    have hsum0 : twoTimeTiltNorm p β1 β2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hterm_nn i j).mp hsum0 m (Finset.mem_univ m)
    have hn0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn m j).mp hm0 n
      (Finset.mem_univ n)
    exact (mul_eq_zero.mp hn0).resolve_right (Real.exp_pos _).ne'
  have : (∑ m : Fin 3, ∑ n : Fin 3, p m n) = 0 := by simp [hall_zero]
  linarith

/-- Nonnegativity and normalization `\sum_{m, n} p^{(m, n), (\beta_1, \beta_2)} = 1` of the
two-time biased transition probabilities. -/
theorem twoTimeTiltedProb_valid {p : Fin 3 → Fin 3 → ℝ}
    (hp_nn : ∀ m n, 0 ≤ p m n) (hp_sum : (∑ m : Fin 3, ∑ n : Fin 3, p m n) = 1)
    (β1 β2 : ℝ) :
    (∀ m n, 0 ≤ twoTimeTiltedProb p β1 β2 m n) ∧
      (∑ m : Fin 3, ∑ n : Fin 3, twoTimeTiltedProb p β1 β2 m n) = 1 := by
  have hz := twoTimeTiltNorm_pos hp_nn hp_sum β1 β2
  refine ⟨fun m n => div_nonneg (mul_nonneg (hp_nn m n) (Real.exp_pos _).le) hz.le, ?_⟩
  simp only [twoTimeTiltedProb, ← Finset.sum_div]
  exact div_self hz.ne'

/-- Direct `N`-particle joint two-time current PMF `P_{t_1, t_2}(Q_1, Q_2)` (`Supp_Mat.tex`
Eqs. (11) and (14)). -/
def twoTimeDirectPMF (N : ℕ) (p : Fin N → Fin 3 → Fin 3 → ℝ) (Q1 Q2 : ℤ) : ℝ :=
  ∑ σ : Fin N → Fin 3 × Fin 3 with
    (∑ j : Fin N, currentSpinVal (σ j).1) = Q1 ∧
      (∑ j : Fin N, currentSpinVal (σ j).2) = Q2,
    ∏ j : Fin N, p j (σ j).1 (σ j).2

/-- Exponentially biased `N`-particle joint two-time current PMF
`P_{t_1, t_2}^{\beta_1, \beta_2}(Q_1, Q_2)` (`Supp_Mat.tex` Eq. (14)). -/
def twoTimeTiltedPMF (N : ℕ) (p : Fin N → Fin 3 → Fin 3 → ℝ) (β1 β2 : ℝ) (Q1 Q2 : ℤ) : ℝ :=
  twoTimeDirectPMF N (fun j => twoTimeTiltedProb (p j) β1 β2) Q1 Q2

/-- Exact two-time importance-sampling reweighting identity
`P_{t_1, t_2}(Q_1, Q_2) =
Z e^{-\beta_1 Q_1 - \beta_2 Q_2} P_{t_1, t_2}^{\beta_1, \beta_2}(Q_1, Q_2)`
with `Z = \prod_{j=1}^N z_j` (`Supp_Mat.tex` Eq. (14), `eq:biased_to_unbiased`). -/
theorem twoTimeDirectPMF_eq_reweighted (N : ℕ) (p : Fin N → Fin 3 → Fin 3 → ℝ)
    (hp_nn : ∀ j m n, 0 ≤ p j m n)
    (hp_sum : ∀ j, (∑ m : Fin 3, ∑ n : Fin 3, p j m n) = 1)
    (β1 β2 : ℝ) (Q1 Q2 : ℤ) :
    twoTimeDirectPMF N p Q1 Q2 =
      (∏ j : Fin N, twoTimeTiltNorm (p j) β1 β2) *
        Real.exp (-β1 * (Q1 : ℝ) - β2 * (Q2 : ℝ)) *
        twoTimeTiltedPMF N p β1 β2 Q1 Q2 := by
  simp only [twoTimeTiltedPMF, twoTimeDirectPMF]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨hQ1, hQ2⟩ := (Finset.mem_filter.mp hσ).2
  simp_rw [twoTimeTiltedProb, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hZ_ne : (∏ j : Fin N, twoTimeTiltNorm (p j) β1 β2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (twoTimeTiltNorm_pos (hp_nn j) (hp_sum j) β1 β2).ne'
  have hsum_cast : (∑ j : Fin N, ((currentSpinVal (σ j).1 : ℝ) * β1 +
      (currentSpinVal (σ j).2 : ℝ) * β2)) = β1 * (Q1 : ℝ) + β2 * (Q2 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Int.cast_sum, ← Int.cast_sum, hQ1, hQ2]; ring
  rw [hsum_cast]
  field_simp [hZ_ne]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
    show -(β1 * (Q1 : ℝ)) - β2 * (Q2 : ℝ) + (β1 * (Q1 : ℝ) + β2 * (Q2 : ℝ)) = 0 by ring,
    Real.exp_zero, mul_one]

/-- Quenched single-particle AOUP two-time transition probabilities `p_j^{m, n}` (`Supp_Mat.tex`
Sec. 2, lines 191–222), supported on the seven physically realizable scenarios
`\{(+,+), (0,+), (+,0), (-,0), (0,-), (-,-), (0,0)\}`. -/
def aoupTwoTimeProb (D τ pe t1 t2 y u : ℝ) : Fin 3 → Fin 3 → ℝ :=
  if y ≤ 0 then
    let p1 := ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t1 y u x
    let p2 := ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t2 y u x
    let p12 := ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
      twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2
    fun m n =>
      match m, n with
      | 0, 0 => p12
      | 0, 2 => p1 - p12
      | 2, 0 => p2 - p12
      | 2, 2 => 1 - p1 - p2 + p12
      | _, _ => 0
  else
    let q1 := ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t1 y u x
    let q2 := ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t2 y u x
    let q12 := ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
      twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2
    fun m n =>
      match m, n with
      | 1, 1 => q12
      | 1, 2 => q1 - q12
      | 2, 1 => q2 - q12
      | 2, 2 => 1 - q1 - q2 + q12
      | _, _ => 0

/-- Forbidden opposite-sign transitions `(+, -)` and `(-, +)` vanish identically, leaving the
seven scenarios of `Supp_Mat.tex` line 191. -/
theorem aoupTwoTimeProb_forbidden_zero (D τ pe t1 t2 y u : ℝ) :
    aoupTwoTimeProb D τ pe t1 t2 y u 0 1 = 0 ∧
      aoupTwoTimeProb D τ pe t1 t2 y u 1 0 = 0 := by
  by_cases hy : y ≤ 0 <;> simp [aoupTwoTimeProb, hy]

/-- Normalization `z_j = F_{(t_1, t_2)}((\beta_1, \beta_2), y_j, u_j)` of `aoupTwoTimeProb`
(`Supp_Mat.tex` Eq. (13) and `Main.tex` Eq. `eq:F12`). -/
theorem twoTimeTiltNorm_aoupTwoTimeProb_eq (D τ pe t1 t2 β1 β2 y u : ℝ) :
    twoTimeTiltNorm (aoupTwoTimeProb D τ pe t1 t2 y u) β1 β2 =
      twoTimeParticleFactor D τ pe t1 t2 β1 β2 y u := by
  rw [twoTimeTiltNorm]
  simp only [Fin.sum_univ_three]
  by_cases hy : y ≤ 0
  · simp only [aoupTwoTimeProb, ite_eq_left hy, currentSpinVal,
      twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy]
    push_cast
    simp only [one_mul, zero_mul, add_zero, zero_add, Real.exp_zero, mul_one, Real.exp_add]
    ring
  · have hy' : 0 < y := lt_of_not_ge hy
    simp only [aoupTwoTimeProb, ite_eq_right hy, currentSpinVal,
      twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy']
    push_cast
    simp only [neg_one_mul, zero_mul, add_zero, zero_add, Real.exp_zero, mul_one]
    rw [show -β1 + -β2 = (-β1) + (-β2) by ring, Real.exp_add]
    ring

end ImportanceSampling

end Papers.arxiv_2608_25916
