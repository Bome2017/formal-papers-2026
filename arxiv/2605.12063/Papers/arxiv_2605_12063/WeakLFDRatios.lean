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
# Weak-LFD Generalized Ratio Equalities and Single-State Risk

This module formalizes the weak-LFD generalized ratio equalities from Theorem 2 and Appendix A-A,
together with the exact single-state minimax risk $P_e^*(1) = 1$ under the Section II detector
model of Managoli and Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms.

## Main declarations
* `weakLFDWeightPlus`, `weakLFDWeightMinus`, `distExpect_weakLFDWeightPlus`,
  `distExpect_weakLFDWeightMinus`, `weakLFDWeights_mem_validWeightPairs`: scaled indicator weights
  $(1 / 2)\mathbf{1}_{\mathcal{X}_+}$ and $(1 / 2)\mathbf{1}_{\mathcal{X}_-}$ on the extremizer
  sets $\mathcal{X}_+$ and $\mathcal{X}_-$ (under the $0 / 0 = 1$ LFD convention).
* `distSetProb_maxLRSet_pos`, `distSetProb_minLRSet_pos`, `ofReal_distSetProb_maxLRSet_div`,
  `ofReal_distSetProb_minLRSet_div`, `gammaRatio_weakLFDWeights_eq_gammaHC`: positivity and exact
  likelihood-ratio identities on $\mathcal{X}_+$ and $\mathcal{X}_-$ in `ℝ≥0∞` (including $\infty$).
* `cObj_weakLFDWeights_eq_gammaHC`, `gammaObj_weakLFDWeights_eq_gammaHC`,
  `gammaHC_le_advC_of_isWeakLFDPair`, `advC_eq_gammaHC_of_isWeakLFDPair`,
  `advGamma_eq_gammaHC_of_isWeakLFDPair`, `gammaBar_eq_gammaHC_of_isWeakLFDPair`,
  `advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair`: exact collapse
  $C = \gamma = \bar{\gamma} = \gamma_{\mathrm{HC}}(p^*, q^*)$ whenever a weak LFD pair exists
  (Theorem 2).
* `asymptoticErrorProb_one_eq_one`, `detectorRisk_one_eq_one`, `minimaxRisk_one_eq_one`,
  `isLFDPair_singleton`, `isWeakLFDPair_singleton`: proof that every $1$-state detector with
  deterministic decision map $\hat{H} : [1] \to \{0, 1\}$ has asymptotic error $1$ and
  $P_e^*(1) = 1$, plus singleton LFD / weak-LFD instances.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section III (`\label{thm:weak_LFD}`, lines 272–280) and Appendix A-A
    (`\label{sec:thm2_proof}`, lines 867–884): `weakLFDWeightPlus`, `weakLFDWeightMinus`,
    `cObj_weakLFDWeights_eq_gammaHC`, `gammaHC_le_advC_of_isWeakLFDPair`,
    `advC_eq_gammaHC_of_isWeakLFDPair`, `advGamma_eq_gammaHC_of_isWeakLFDPair`,
    `advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair`.
  - Section II (`\label{sec:prelims}`, lines 119–136): `minimaxRisk_one_eq_one`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Weak-LFD Scaled Indicator Weights and Generalized Ratio Equalities -/

/-- Scaled indicator weight `(1 / 2) 1_{𝒳_+}` on `maxLRSet pStar qStar`. -/
noncomputable def weakLFDWeightPlus {X : Type*} (pStar qStar : X → ℝ) (x : X) : ℝ :=
  (maxLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) x

theorem weakLFDWeightPlus_def {X : Type*} (pStar qStar : X → ℝ) :
    weakLFDWeightPlus pStar qStar =
      (maxLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) := by rfl

@[simp]
theorem weakLFDWeightPlus_apply {X : Type*} (pStar qStar : X → ℝ) (x : X) :
    weakLFDWeightPlus pStar qStar x =
      (maxLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by rfl

/-- Scaled indicator weight `(1 / 2) 1_{𝒳_-}` on `minLRSet pStar qStar`. -/
noncomputable def weakLFDWeightMinus {X : Type*} (pStar qStar : X → ℝ) (x : X) : ℝ :=
  (minLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) x

theorem weakLFDWeightMinus_def {X : Type*} (pStar qStar : X → ℝ) :
    weakLFDWeightMinus pStar qStar =
      (minLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) := by rfl

@[simp]
theorem weakLFDWeightMinus_apply {X : Type*} (pStar qStar : X → ℝ) (x : X) :
    weakLFDWeightMinus pStar qStar x =
      (minLRSet pStar qStar).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by rfl

private theorem distExpect_indicator_const {X : Type*} [Fintype X] (r : X → ℝ) (A : Set X)
    (c : ℝ) : distExpect r (A.indicator (fun _ ↦ c)) = c * distSetProb r A := by
  have h_eq : A.indicator (fun _ : X ↦ c) = c • A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h_eq, distExpect_smul, distSetProb_eq_distExpect_indicator]

/-- Expectation of `weakLFDWeightPlus pStar qStar` under `r` equals `(1 / 2) * r(𝒳_+)`. -/
theorem distExpect_weakLFDWeightPlus {X : Type*} [Fintype X] (r pStar qStar : X → ℝ) :
    distExpect r (weakLFDWeightPlus pStar qStar) =
      (1 / 2 : ℝ) * distSetProb r (maxLRSet pStar qStar) := by
  rw [weakLFDWeightPlus_def, distExpect_indicator_const]

/-- Expectation of `weakLFDWeightMinus pStar qStar` under `r` equals `(1 / 2) * r(𝒳_-)`. -/
theorem distExpect_weakLFDWeightMinus {X : Type*} [Fintype X] (r pStar qStar : X → ℝ) :
    distExpect r (weakLFDWeightMinus pStar qStar) =
      (1 / 2 : ℝ) * distSetProb r (minLRSet pStar qStar) := by
  rw [weakLFDWeightMinus_def, distExpect_indicator_const]

private theorem ennrealExpect_weakLFDWeightPlus {X : Type*} [Fintype X] (r pStar qStar : X → ℝ) :
    ennrealExpect r (weakLFDWeightPlus pStar qStar) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (distSetProb r (maxLRSet pStar qStar)) := by
  rw [ennrealExpect_def, distExpect_weakLFDWeightPlus,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem ennrealExpect_weakLFDWeightMinus {X : Type*} [Fintype X] (r pStar qStar : X → ℝ) :
    ennrealExpect r (weakLFDWeightMinus pStar qStar) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (distSetProb r (minLRSet pStar qStar)) := by
  rw [ennrealExpect_def, distExpect_weakLFDWeightMinus,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The scaled indicator pair `(weakLFDWeightPlus pStar qStar, weakLFDWeightMinus pStar qStar)` is
always a valid weight pair on `X` (even when `maxLRSet` and `minLRSet` overlap). -/
theorem weakLFDWeights_mem_validWeightPairs {X : Type*} (pStar qStar : X → ℝ) :
    (weakLFDWeightPlus pStar qStar, weakLFDWeightMinus pStar qStar) ∈ validWeightPairs X := by
  rw [mem_validWeightPairs_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ maxLRSet pStar qStar <;> simp [hx]
  · by_cases hx : x ∈ minLRSet pStar qStar <;> simp [hx]
  · by_cases hxP : x ∈ maxLRSet pStar qStar <;>
      by_cases hxM : x ∈ minLRSet pStar qStar <;>
      simp [hxP, hxM] <;> norm_num

private lemma eq_of_isProbDist_of_le {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hle : ∀ x, q x ≤ p x) : q = p := by
  ext x
  by_contra hne
  have hlt : q x < p x := lt_of_le_of_ne (hle x) hne
  have hsum : ∑ y : X, q y < ∑ y : X, p y :=
    sum_lt_sum (fun y _ ↦ hle y) ⟨x, mem_univ x, hlt⟩
  rw [hq.sum_eq_one, hp.sum_eq_one] at hsum
  exact lt_irrefl 1 hsum

private lemma extLikelihoodRatio_eq_lfdLikelihoodRatio_of_one_lt {X : Type*} {p q : X → ℝ}
    {x : X} (hlt : 1 < lfdLikelihoodRatio p q x) :
    extLikelihoodRatio p q x = lfdLikelihoodRatio p q x := by
  have hne : p x ≠ 0 ∨ q x ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [lfdLikelihoodRatio_eq_one_of_zero h0.1 h0.2] at hlt
    exact lt_irrefl 1 hlt
  exact (lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne hne).symm

/-- For any `p*, q* ∈ Δ(X)`, `q*(maxLRSet p* q*) > 0`. -/
theorem distSetProb_maxLRSet_pos {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    0 < distSetProb qStar (maxLRSet pStar qStar) := by
  have : Nonempty X := hpStar.nonempty
  obtain ⟨x₀, hx₀⟩ := maxLRSet_nonempty pStar qStar
  have hx₀_max : ∀ y : X, lfdLikelihoodRatio pStar qStar y ≤ lfdLikelihoodRatio pStar qStar x₀ := by
    rwa [maxLRSet_def] at hx₀
  have hx₀_ge_one : 1 ≤ lfdLikelihoodRatio pStar qStar x₀ :=
    (one_le_iSup_lfdLikelihoodRatio hpStar hqStar).trans (iSup_le hx₀_max)
  rcases eq_or_lt_of_le hx₀_ge_one with h_eq_one | h_gt_one
  · have h_le : ∀ x : X, qStar x ≤ pStar x := fun x ↦ by
      have hx_le : lfdLikelihoodRatio pStar qStar x ≤ 1 := h_eq_one ▸ hx₀_max x
      by_cases hpx : 0 < pStar x
      · rw [lfdLikelihoodRatio_eq_ofReal_div hpx, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hx_le
        exact (div_le_one hpx).mp hx_le
      · have hp0 : pStar x = 0 := le_antisymm (not_lt.mp hpx) (hpStar.nonneg x)
        by_contra hgt
        have hqx : 0 < qStar x := lt_of_le_of_lt (hpStar.nonneg x) (not_le.mp hgt)
        have htop : lfdLikelihoodRatio pStar qStar x = ⊤ := by
          rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inr hqx.ne'),
            extLikelihoodRatio_def, hp0, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr hqx).ne']
        rw [htop] at hx_le
        exact not_le_of_gt ENNReal.one_lt_top hx_le
    have hqp : qStar = pStar := eq_of_isProbDist_of_le hpStar hqStar h_le
    have h_univ : maxLRSet pStar qStar = Set.univ := by
      ext x
      simp only [maxLRSet_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro y
      rw [hqp]
      by_cases hpy : pStar y = 0 <;> by_cases hpx : pStar x = 0
      · rw [lfdLikelihoodRatio_eq_one_of_zero hpy hpy, lfdLikelihoodRatio_eq_one_of_zero hpx hpx]
      · rw [lfdLikelihoodRatio_eq_one_of_zero hpy hpy,
          lfdLikelihoodRatio_eq_ofReal_div (lt_of_le_of_ne (hpStar.nonneg x) (Ne.symm hpx)),
          div_self hpx, ENNReal.ofReal_one]
      · rw [lfdLikelihoodRatio_eq_ofReal_div (lt_of_le_of_ne (hpStar.nonneg y) (Ne.symm hpy)),
          lfdLikelihoodRatio_eq_one_of_zero hpx hpx, div_self hpy, ENNReal.ofReal_one]
      · rw [lfdLikelihoodRatio_eq_ofReal_div (lt_of_le_of_ne (hpStar.nonneg y) (Ne.symm hpy)),
          lfdLikelihoodRatio_eq_ofReal_div (lt_of_le_of_ne (hpStar.nonneg x) (Ne.symm hpx)),
          div_self hpy, div_self hpx]
    rw [h_univ, distSetProb_univ hqStar]
    exact zero_lt_one
  · have hqx₀_pos : 0 < qStar x₀ := by
      by_contra hnot
      have hq0 : qStar x₀ = 0 := le_antisymm (not_lt.mp hnot) (hqStar.nonneg x₀)
      by_cases hp0 : pStar x₀ = 0
      · rw [lfdLikelihoodRatio_eq_one_of_zero hp0 hq0] at h_gt_one
        exact lt_irrefl 1 h_gt_one
      · rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inl hp0),
          extLikelihoodRatio_def, hq0, ENNReal.ofReal_zero, ENNReal.zero_div] at h_gt_one
        exact not_lt_of_gt zero_lt_one h_gt_one
    have hle : qStar x₀ ≤ distSetProb qStar (maxLRSet pStar qStar) := by
      rw [← distSetProb_singleton qStar x₀]
      exact distSetProb_mono hqStar.nonneg (Set.singleton_subset_iff.mpr hx₀)
    exact lt_of_lt_of_le hqx₀_pos hle

/-- For any `p*, q* ∈ Δ(X)`, `p*(minLRSet p* q*) > 0`. -/
theorem distSetProb_minLRSet_pos {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    0 < distSetProb pStar (minLRSet pStar qStar) := by
  rw [minLRSet_eq_maxLRSet_swap hpStar hqStar]
  exact distSetProb_maxLRSet_pos hqStar hpStar

/-- For any `p*, q* ∈ Δ(X)`, the probability ratio `q*(𝒳_+) / p*(𝒳_+)` in `ℝ≥0∞` equals the
maximum likelihood ratio `⨆ x, extLikelihoodRatio p* q* x` (both when finite and when `⊤`). -/
theorem ofReal_distSetProb_maxLRSet_div {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    ENNReal.ofReal (distSetProb qStar (maxLRSet pStar qStar)) /
        ENNReal.ofReal (distSetProb pStar (maxLRSet pStar qStar)) =
      ⨆ x : X, extLikelihoodRatio pStar qStar x := by
  have : Nonempty X := hpStar.nonempty
  set A : Set X := maxLRSet pStar qStar
  set M : ℝ≥0∞ := ⨆ x : X, lfdLikelihoodRatio pStar qStar x
  have hM_ge_one : 1 ≤ M := one_le_iSup_lfdLikelihoodRatio hpStar hqStar
  have hM_eq_ext : M = ⨆ x : X, extLikelihoodRatio pStar qStar x := by
    refine le_antisymm ?_ (iSup_mono fun x ↦ extLikelihoodRatio_le_lfdLikelihoodRatio pStar qStar x)
    rcases eq_or_lt_of_le hM_ge_one with h1 | h1
    · rw [← h1]
      exact one_le_iSup_extLikelihoodRatio hpStar hqStar
    · obtain ⟨x₀, hx₀⟩ := maxLRSet_nonempty pStar qStar
      have hx₀_max : ∀ y : X,
          lfdLikelihoodRatio pStar qStar y ≤ lfdLikelihoodRatio pStar qStar x₀ := by
        rwa [maxLRSet_def] at hx₀
      have hM_eq_x₀ : M = lfdLikelihoodRatio pStar qStar x₀ :=
        le_antisymm (iSup_le hx₀_max) (le_iSup _ x₀)
      rw [hM_eq_x₀, ← extLikelihoodRatio_eq_lfdLikelihoodRatio_of_one_lt (hM_eq_x₀ ▸ h1)]
      exact le_iSup _ x₀
  rw [← hM_eq_ext]
  have hqA_pos : 0 < distSetProb qStar A := distSetProb_maxLRSet_pos hpStar hqStar
  have h_on_A : ∀ x ∈ A, lfdLikelihoodRatio pStar qStar x = M := fun x hx ↦ by
    have hx_max : ∀ y : X,
        lfdLikelihoodRatio pStar qStar y ≤ lfdLikelihoodRatio pStar qStar x := by
      simpa only [A, maxLRSet_def, Set.mem_ofPred_eq] using hx
    exact le_antisymm (le_iSup _ x) (iSup_le hx_max)
  by_cases hM : M = ⊤
  · have hp_zero : ∀ x ∈ A, pStar x = 0 := fun x hx ↦ by
      by_contra hpx_ne
      have hpx_pos : 0 < pStar x := lt_of_le_of_ne (hpStar.nonneg x) (Ne.symm hpx_ne)
      have hx_eq := h_on_A x hx
      rw [hM, lfdLikelihoodRatio_eq_ofReal_div hpx_pos] at hx_eq
      exact ENNReal.ofReal_ne_top hx_eq
    have hpA_zero : distSetProb pStar A = 0 := by
      classical
      rw [distSetProb_def]
      refine sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · exact hp_zero x hx
      · rfl
    rw [hM, hpA_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hqA_pos).ne']
  · let m : ℝ := M.toReal
    have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
    have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
    have hp_eq_on_A : ∀ x ∈ A, qStar x = m * pStar x := fun x hx ↦ by
      rcases eq_or_lt_of_le hM_ge_one with h1 | h1
      · have hm1 : m = 1 := by simp [m, ← h1]
        have hx1 : lfdLikelihoodRatio pStar qStar x = 1 := (h_on_A x hx).trans h1.symm
        by_cases hp0 : pStar x = 0
        · by_cases hq0 : qStar x = 0
          · simp [hm1, hp0, hq0]
          · have hqx : 0 < qStar x := lt_of_le_of_ne (hqStar.nonneg x) (Ne.symm hq0)
            have htop : lfdLikelihoodRatio pStar qStar x = ⊤ := by
              rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inr hq0),
                extLikelihoodRatio_def, hp0, ENNReal.ofReal_zero,
                ENNReal.div_zero (ENNReal.ofReal_pos.mpr hqx).ne']
            rw [htop] at hx1
            exact absurd hx1 ENNReal.top_ne_one
        · have hpx : 0 < pStar x := lt_of_le_of_ne (hpStar.nonneg x) (Ne.symm hp0)
          rw [lfdLikelihoodRatio_eq_ofReal_div hpx, ← ENNReal.ofReal_one,
            ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hqStar.nonneg x) hpx.le) zero_le_one] at hx1
          rw [hm1, one_mul, (div_eq_one_iff_eq hp0).mp hx1]
      · have hqx_pos : 0 < qStar x := by
          by_contra hnot
          have hq0 : qStar x = 0 := le_antisymm (not_lt.mp hnot) (hqStar.nonneg x)
          have hxM : lfdLikelihoodRatio pStar qStar x = M := h_on_A x hx
          by_cases hp0 : pStar x = 0
          · rw [lfdLikelihoodRatio_eq_one_of_zero hp0 hq0] at hxM
            exact not_le_of_gt h1 hxM.ge
          · rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inl hp0),
              extLikelihoodRatio_def, hq0, ENNReal.ofReal_zero, ENNReal.zero_div] at hxM
            exact not_lt_of_gt zero_lt_one (hxM ▸ h1)
        have hpx_pos : 0 < pStar x := by
          by_contra hnot
          have hp0 : pStar x = 0 := le_antisymm (not_lt.mp hnot) (hpStar.nonneg x)
          have hx_top : lfdLikelihoodRatio pStar qStar x = ⊤ := by
            rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inr hqx_pos.ne'),
              extLikelihoodRatio_def, hp0, ENNReal.ofReal_zero,
              ENNReal.div_zero (ENNReal.ofReal_pos.mpr hqx_pos).ne']
          exact hM ((h_on_A x hx).symm.trans hx_top)
        have hx_eq : ENNReal.ofReal (qStar x / pStar x) = ENNReal.ofReal m := by
          rw [← lfdLikelihoodRatio_eq_ofReal_div hpx_pos, h_on_A x hx, hM_eq]
        have hdiv_eq : qStar x / pStar x = m :=
          (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hqStar.nonneg x) hpx_pos.le) hm_nn).mp hx_eq
        exact (div_eq_iff hpx_pos.ne').mp hdiv_eq
    have hm_pos : 0 < m := by
      have hm_ge : 1 ≤ m := by
        calc
          (1 : ℝ) = (1 : ℝ≥0∞).toReal := by simp
          _ ≤ M.toReal := ENNReal.toReal_mono hM hM_ge_one
      linarith
    have hpA_pos : 0 < distSetProb pStar A := by
      have hqA_eq : distSetProb qStar A = m * distSetProb pStar A := by
        classical
        rw [distSetProb_def, distSetProb_def, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · exact hp_eq_on_A x hx
        · ring
      nlinarith [hqA_pos, hm_pos]
    have hqA_eq : distSetProb qStar A = m * distSetProb pStar A := by
      classical
      rw [distSetProb_def, distSetProb_def, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · exact hp_eq_on_A x hx
      · ring
    rw [hqA_eq, hM_eq, ENNReal.ofReal_mul hm_nn,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hpA_pos).ne' ENNReal.ofReal_ne_top]

/-- For any `p*, q* ∈ Δ(X)`, the probability ratio `p*(𝒳_-) / q*(𝒳_-)` in `ℝ≥0∞` equals the
reverse maximum likelihood ratio `⨆ x, extLikelihoodRatio q* p* x`. -/
theorem ofReal_distSetProb_minLRSet_div {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    ENNReal.ofReal (distSetProb pStar (minLRSet pStar qStar)) /
        ENNReal.ofReal (distSetProb qStar (minLRSet pStar qStar)) =
      ⨆ x : X, extLikelihoodRatio qStar pStar x := by
  rw [minLRSet_eq_maxLRSet_swap hpStar hqStar]
  exact ofReal_distSetProb_maxLRSet_div hqStar hpStar

/-- At `(p*, q*) ∈ Δ(X) × Δ(X)`, `gammaRatio` evaluated at `(weakLFDWeightPlus p* q*,
weakLFDWeightMinus p* q*)` equals `gammaHC p* q*`. -/
theorem gammaRatio_weakLFDWeights_eq_gammaHC {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    gammaRatio (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar) pStar qStar =
      gammaHC pStar qStar := by
  have hc_ne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [gammaRatio_eq_mul_lr, gammaHC_def,
    ennrealExpect_weakLFDWeightPlus, ennrealExpect_weakLFDWeightPlus,
    ennrealExpect_weakLFDWeightMinus, ennrealExpect_weakLFDWeightMinus,
    ENNReal.mul_div_mul_left _ _ hc_ne0 ENNReal.ofReal_ne_top,
    ENNReal.mul_div_mul_left _ _ hc_ne0 ENNReal.ofReal_ne_top,
    ofReal_distSetProb_maxLRSet_div hpStar hqStar,
    ofReal_distSetProb_minLRSet_div hpStar hqStar]

/-- When `(p*, q*)` is a weak LFD pair for `P₀, P₁ ⊆ Δ(X)`, the decoupled objective `cObj` at
`(weakLFDWeightPlus p* q*, weakLFDWeightMinus p* q*)` equals `gammaHC p* q*`. -/
theorem cObj_weakLFDWeights_eq_gammaHC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    cObj P0 P1 (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar) =
      gammaHC pStar qStar := by
  rw [isWeakLFDPair_def] at hW
  rcases hW with ⟨hpStar_mem, hqStar_mem, hW0, hW1⟩
  have hpStar : IsProbDist pStar := hP0 hpStar_mem
  have hqStar : IsProbDist qStar := hP1 hqStar_mem
  set fP := weakLFDWeightPlus pStar qStar
  set fM := weakLFDWeightMinus pStar qStar
  refine le_antisymm ?_ ?_
  · calc
      cObj P0 P1 fP fM
        ≤ cRatio fP fM pStar pStar qStar qStar := by
          rw [cObj_def]
          exact (((biInf_le _ hpStar_mem).trans (biInf_le _ hpStar_mem)).trans
            (biInf_le _ hqStar_mem)).trans (biInf_le _ hqStar_mem)
      _ = gammaRatio fP fM pStar qStar := cRatio_diag fP fM pStar qStar
      _ = gammaHC pStar qStar := gammaRatio_weakLFDWeights_eq_gammaHC hpStar hqStar
  · rw [← gammaRatio_weakLFDWeights_eq_gammaHC hpStar hqStar, cObj_def]
    refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦
      le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
    rw [gammaRatio_def, cRatio_def]
    have hqP : ennrealExpect qStar fP ≤ ennrealExpect q fP := by
      rw [ennrealExpect_def, ennrealExpect_def, distExpect_weakLFDWeightPlus,
        distExpect_weakLFDWeightPlus]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hW1 q hq).1 (by norm_num))
    have hpM : ennrealExpect pStar fM ≤ ennrealExpect p fM := by
      rw [ennrealExpect_def, ennrealExpect_def, distExpect_weakLFDWeightMinus,
        distExpect_weakLFDWeightMinus]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hW0 p hp).2 (by norm_num))
    have hq'M : ennrealExpect q' fM ≤ ennrealExpect qStar fM := by
      rw [ennrealExpect_def, ennrealExpect_def, distExpect_weakLFDWeightMinus,
        distExpect_weakLFDWeightMinus]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hW1 q' hq').2 (by norm_num))
    have hp'P : ennrealExpect p' fP ≤ ennrealExpect pStar fP := by
      rw [ennrealExpect_def, ennrealExpect_def, distExpect_weakLFDWeightPlus,
        distExpect_weakLFDWeightPlus]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hW0 p' hp').1 (by norm_num))
    exact ENNReal.div_le_div (mul_le_mul' hqP hpM) (mul_le_mul' hq'M hp'P)

/-- When `(p*, q*)` is a weak LFD pair for `P₀, P₁ ⊆ Δ(X)`, the coupled objective `gammaObj` at
`(weakLFDWeightPlus p* q*, weakLFDWeightMinus p* q*)` equals `gammaHC p* q*`. -/
theorem gammaObj_weakLFDWeights_eq_gammaHC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    gammaObj P0 P1 (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar) =
      gammaHC pStar qStar := by
  have hpStar_mem : pStar ∈ P0 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).1
  have hqStar_mem : qStar ∈ P1 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).2.1
  refine le_antisymm ?_ ?_
  · calc
      gammaObj P0 P1 (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar)
        ≤ gammaRatio (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar)
            pStar qStar := by
          rw [gammaObj_def]
          exact (biInf_le _ hpStar_mem).trans (biInf_le _ hqStar_mem)
      _ = gammaHC pStar qStar :=
          gammaRatio_weakLFDWeights_eq_gammaHC (hP0 hpStar_mem) (hP1 hqStar_mem)
  · rw [← cObj_weakLFDWeights_eq_gammaHC hP0 hP1 hW]
    exact cObj_le_gammaObj P0 P1 (weakLFDWeightPlus pStar qStar) (weakLFDWeightMinus pStar qStar)

/-- When `(p*, q*)` is a weak LFD pair for `P₀, P₁ ⊆ Δ(X)`, `gammaHC p* q* ≤ advC P0 P1`. -/
theorem gammaHC_le_advC_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    gammaHC pStar qStar ≤ advC P0 P1 := by
  rw [← cObj_weakLFDWeights_eq_gammaHC hP0 hP1 hW, advC_def]
  exact le_biSup (fun fg : (X → ℝ) × (X → ℝ) ↦ cObj P0 P1 fg.1 fg.2)
    (weakLFDWeights_mem_validWeightPairs pStar qStar)

/-- For any subsets `P₀, P₁ ⊆ Δ(X)` admitting a weak LFD pair `(p*, q*)`, the decoupled boundary
ratio satisfies `advC P0 P1 = gammaHC p* q*`. -/
theorem advC_eq_gammaHC_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    advC P0 P1 = gammaHC pStar qStar := by
  have hpStar_mem : pStar ∈ P0 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).1
  have hqStar_mem : qStar ∈ P1 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).2.1
  refine le_antisymm ?_ (gammaHC_le_advC_of_isWeakLFDPair hP0 hP1 hW)
  calc
    advC P0 P1 ≤ advGamma P0 P1 := advC_le_advGamma P0 P1
    _ ≤ gammaBar P0 P1 := advGamma_le_gammaBar hP0 hP1
    _ ≤ gammaHC pStar qStar := by
      rw [gammaBar_def]
      exact (biInf_le _ hpStar_mem).trans (biInf_le _ hqStar_mem)

/-- For any subsets `P₀, P₁ ⊆ Δ(X)` admitting a weak LFD pair `(p*, q*)`, the generalized
adversarial ratio satisfies `advGamma P0 P1 = gammaHC p* q*`. -/
theorem advGamma_eq_gammaHC_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    advGamma P0 P1 = gammaHC pStar qStar := by
  have hpStar_mem : pStar ∈ P0 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).1
  have hqStar_mem : qStar ∈ P1 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).2.1
  refine le_antisymm ?_ ?_
  · calc
      advGamma P0 P1 ≤ gammaBar P0 P1 := advGamma_le_gammaBar hP0 hP1
      _ ≤ gammaHC pStar qStar := by
        rw [gammaBar_def]
        exact (biInf_le _ hpStar_mem).trans (biInf_le _ hqStar_mem)
  · rw [← advC_eq_gammaHC_of_isWeakLFDPair hP0 hP1 hW]
    exact advC_le_advGamma P0 P1

/-- For any subsets `P₀, P₁ ⊆ Δ(X)` admitting a weak LFD pair `(p*, q*)`, the minimax
Hellman-Cover parameter satisfies `gammaBar P0 P1 = gammaHC p* q*`. -/
theorem gammaBar_eq_gammaHC_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    gammaBar P0 P1 = gammaHC pStar qStar := by
  have hpStar_mem : pStar ∈ P0 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).1
  have hqStar_mem : qStar ∈ P1 := (isWeakLFDPair_def P0 P1 pStar qStar ▸ hW).2.1
  refine le_antisymm ?_ ?_
  · rw [gammaBar_def]
    exact (biInf_le _ hpStar_mem).trans (biInf_le _ hqStar_mem)
  · rw [← advGamma_eq_gammaHC_of_isWeakLFDPair hP0 hP1 hW]
    exact advGamma_le_gammaBar hP0 hP1

/-- Whenever `P₀, P₁ ⊆ Δ(X)` admit a weak LFD pair `(p*, q*)`, `advC P0 P1 = advGamma P0 P1`. -/
theorem advC_eq_advGamma_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    advC P0 P1 = advGamma P0 P1 := by
  rw [advC_eq_gammaHC_of_isWeakLFDPair hP0 hP1 hW, advGamma_eq_gammaHC_of_isWeakLFDPair hP0 hP1 hW]

/-- Whenever a weak LFD pair `(p*, q*)` exists for `P₀, P₁ ⊆ Δ(X)`, the minimax ratios collapse
to `C = γ = γ_HC(p*, q*)`. -/
theorem advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    {pStar qStar : X → ℝ} (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    advC P0 P1 = advGamma P0 P1 ∧ advGamma P0 P1 = gammaHC pStar qStar :=
  ⟨advC_eq_advGamma_of_isWeakLFDPair hP0 hP1 hW,
    advGamma_eq_gammaHC_of_isWeakLFDPair hP0 hP1 hW⟩

/-! ### Section 2: Exact Single-State Risk (`S = 1`) and Singleton LFD Instances -/

private theorem stateProb_one_eq_one {X : Type*} [Fintype X] (D : Detector 1 X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 1 X P) (n : ℕ) :
    stateProb D A n 0 = 1 := by
  have hsum := sum_stateProb_eq_one D hP A n
  rwa [Fin.sum_univ_one] at hsum

private theorem cesaroErrorProb_one_eq_one_of_decide_ne {X : Type*} [Fintype X]
    (D : Detector 1 X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 1 X P)
    {hyp : Fin 2} (hdec : D.decide 0 ≠ hyp) {n : ℕ} (hn : 1 ≤ n) :
    cesaroErrorProb D A hyp n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∀ i : ℕ, stepErrorProb D A hyp i = 1 := fun i ↦ by
    simp [stepErrorProb_def, hdec, stateProb_one_eq_one D hP A i]
  rw [cesaroErrorProb_def]
  simp only [hstep, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hn_ne

private theorem branchAsymptoticError_one_eq_one_of_decide_ne {X : Type*} [Fintype X]
    (D : Detector 1 X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 1 X P)
    {hyp : Fin 2} (hdec : D.decide 0 ≠ hyp) :
    branchAsymptoticError D A hyp = 1 := by
  refine branchAsymptoticError_eq_of_tendsto D A hyp (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (cesaroErrorProb_one_eq_one_of_decide_ne D hP A hdec hn).symm

/-- Every `1`-state detector `D : Detector 1 X` has asymptotic error probability `1` against any
pair of adversarial strategies `(A₀, A₁)` on `P₀, P₁ ⊆ Δ(X)`. -/
theorem asymptoticErrorProb_one_eq_one {X : Type*} [Fintype X] (D : Detector 1 X)
    {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    (A0 : AdvStrategy 1 X P0) (A1 : AdvStrategy 1 X P1) :
    asymptoticErrorProb D A0 A1 = 1 := by
  rw [asymptoticErrorProb_def]
  by_cases h0 : D.decide 0 = 0
  · have h1 : D.decide 0 ≠ 1 := by rw [h0]; decide
    rw [branchAsymptoticError_one_eq_one_of_decide_ne D hP1 A1 h1]
    exact max_eq_right (branchAsymptoticError_le_one D hP0 A0 0)
  · rw [branchAsymptoticError_one_eq_one_of_decide_ne D hP0 A0 h0]
    exact max_eq_left (branchAsymptoticError_le_one D hP1 A1 1)

/-- Every `1`-state detector `D : Detector 1 X` has worst-case adversarial risk `1` on non-empty
subsets `P₀, P₁ ⊆ Δ(X)`. -/
theorem detectorRisk_one_eq_one {X : Type*} [Fintype X] (D : Detector 1 X)
    {P0 P1 : Set (X → ℝ)} (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    detectorRisk D P0 P1 = 1 := by
  refine le_antisymm (detectorRisk_le_one D hP0_ne hP1_ne hP0 hP1) ?_
  rcases hP0_ne with ⟨p, hp⟩
  rcases hP1_ne with ⟨q, hq⟩
  calc
    (1 : ℝ) = asymptoticErrorProb D (constAdvStrategy 1 p hp) (constAdvStrategy 1 q hq) :=
      (asymptoticErrorProb_one_eq_one D hP0 hP1 _ _).symm
    _ ≤ detectorRisk D P0 P1 :=
      le_detectorRisk D hP0 hP1 (constAdvStrategy 1 p hp) (constAdvStrategy 1 q hq)

/-- For any non-empty subsets `P₀, P₁ ⊆ Δ(X)`, the single-state minimax risk satisfies
`minimaxRisk P0 P1 1 = 1`. -/
theorem minimaxRisk_one_eq_one {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    minimaxRisk P0 P1 1 = 1 := by
  refine le_antisymm (minimaxRisk_le_one hP0_ne hP1_ne hP0 hP1 Nat.one_pos) ?_
  exact le_minimaxRisk Nat.one_pos fun D ↦ (detectorRisk_one_eq_one D hP0_ne hP1_ne hP0 hP1).ge

/-- On singleton hypothesis sets `{p}` and `{q}`, `(p, q)` is an LFD pair. -/
theorem isLFDPair_singleton {X : Type*} [Fintype X] (p q : X → ℝ) :
    IsLFDPair {p} {q} p q := by
  rw [isLFDPair_def]
  exact ⟨rfl, rfl, fun _ _ _ hp ↦ hp ▸ le_rfl, fun _ _ _ hq ↦ hq ▸ le_rfl⟩

/-- On singleton hypothesis sets `{p}` and `{q}`, `(p, q)` is a weak LFD pair. -/
theorem isWeakLFDPair_singleton {X : Type*} [Fintype X] (p q : X → ℝ) :
    IsWeakLFDPair {p} {q} p q := by
  rw [isWeakLFDPair_def]
  exact ⟨rfl, rfl, fun _ hp ↦ hp ▸ ⟨le_rfl, le_rfl⟩, fun _ hq ↦ hq ▸ ⟨le_rfl, le_rfl⟩⟩

end Papers.arxiv_2605_12063

end
