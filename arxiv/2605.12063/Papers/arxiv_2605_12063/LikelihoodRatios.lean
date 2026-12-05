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

public import Papers.arxiv_2605_12063.Defs

/-!
# Likelihood Ratios, LFD / Weak LFD Pairs, and Generalized Ratios `γ`, `C`, `γ̄`

This module formalizes likelihood-ratio quantities, least favourable distribution (LFD) and weak
LFD pairs (with the $0 / 0 = 1$ convention for LFD ratios), and the `[0, ∞]`-valued generalized
ratios $\gamma$, $C$, and $\bar{\gamma}$ (with the convention $0 / 0 = 0$) from Sections II-A,
II-B, III, and V of Managoli and Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms.

## Main declarations
* `extLikelihoodRatio`, `gammaHC`, `one_le_iSup_extLikelihoodRatio`, `one_le_gammaHC`,
  `gammaHC_eq_ofReal_sSup`: extended-real likelihood ratio $q(x) / p(x) \in [0, \infty]$ ($0 / 0 =
  0$) and Hellman-Cover parameter $\gamma_{\mathrm{HC}}(p, q) \in [1, \infty]$.
* `lfdLikelihoodRatio`, `IsLFDPair`, `maxLRSet`, `minLRSet`, `minLRSet_eq_maxLRSet_swap`,
  `IsWeakLFDPair`, `IsLFDPair.isWeakLFDPair`: LFD likelihood ratio with $0 / 0 = 1$, LFD pairs,
  extremizer sets $\mathcal{X}_+$ and $\mathcal{X}_-$, weak LFD pairs, and Remark 1 showing
  unconditionally that every LFD pair is a
  weak LFD pair.
* `validWeightPairs`, `gammaRatio`, `cRatio`, `gammaObj`, `cObj`, `advGamma`, `advC`,
  `advC_eq_iSup_Icc`, `gammaBar`: valid transition-weight pairs $(f_+, f_-)$ and generalized ratios
  $\gamma$, $C$, and $\bar{\gamma}$ in `ℝ≥0∞`.
* `ennrealExpect_div_le_iSup_extLikelihoodRatio`, `gammaRatio_le_gammaHC`,
  `iSup_gammaRatio_eq_gammaHC`, `advGamma_singleton_eq_gammaHC`, `advC_singleton_eq_gammaHC`,
  `advGamma_le_gammaBar`, `one_le_advC`, `one_le_advGamma`, `gammaObj_eq_zero_of_cObj_eq_zero`:
  Remark 2 and foundational
  positivity and vanishing properties from Sections III and V.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section II-A (`\label{sec:hellman-cover}`, lines 140–163): `gammaHC`
    (`\label{eq:gamma_HC_def}`, line 146).
  - Section II-B (`\label{sec:composite}`, lines 164–202): `lfdLikelihoodRatio` ($0 / 0 = 1$),
    `IsLFDPair` (`\label{def:LFD_pair}`, lines 166–176), `maxLRSet`, `minLRSet`, `IsWeakLFDPair`
    (`\label{def:weak_LFD_pair}`, lines 182–190), `IsLFDPair.isWeakLFDPair` (Remark 1, lines
    191–195).
  - Section III (`\label{sec:results}`, lines 203–236): `validWeightPairs`, `gammaRatio`, `cRatio`,
    `gammaObj`, `cObj`, `advGamma` (`\label{eq:gamma_def}`, line 209), `advC` / `advC_eq_iSup_Icc`
    (`\label{eq:C_def}`, line 210), Remark 2 (`\label{rem:gamma_relation_to_pvp}`, lines
    214–236), and `gammaObj_eq_zero_of_cObj_eq_zero` ($0 / 0 =
    0$ convention, line 212).
  - Section V (`\label{sec:converse}`, lines 478–480, 526): `gammaBar`
    and `gammaObj_eq_zero_of_cObj_eq_zero`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Likelihood Ratio, Hellman-Cover Parameter, and LFD / Weak LFD Pairs -/

/-- The `[0, ∞]`-valued likelihood ratio `q(x) / p(x)` in `ℝ≥0∞`. -/
noncomputable def extLikelihoodRatio {X : Type*} (p q : X → ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (q x) / ENNReal.ofReal (p x)

theorem extLikelihoodRatio_def {X : Type*} (p q : X → ℝ) (x : X) :
    extLikelihoodRatio p q x = ENNReal.ofReal (q x) / ENNReal.ofReal (p x) := by rfl

/-- When `0 ≤ p(x)` and `0 < η`, `ENNReal.ofReal η < extLikelihoodRatio p q x ↔ η * p x < q x`. -/
theorem ofReal_lt_extLikelihoodRatio_iff {X : Type*} {p q : X → ℝ} {x : X} {η : ℝ}
    (hp : 0 ≤ p x) (hη : 0 < η) :
    ENNReal.ofReal η < extLikelihoodRatio p q x ↔ η * p x < q x := by
  rw [extLikelihoodRatio_def,
    ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hη.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hη.le hp)]

/-- When `0 < p(x)` and `0 < η`, `ENNReal.ofReal η < extLikelihoodRatio p q x ↔ η < q x / p x`. -/
theorem ofReal_lt_extLikelihoodRatio_iff_lt_div {X : Type*} {p q : X → ℝ} {x : X} {η : ℝ}
    (hp : 0 < p x) (hη : 0 < η) :
    ENNReal.ofReal η < extLikelihoodRatio p q x ↔ η < q x / p x := by
  rw [ofReal_lt_extLikelihoodRatio_iff hp.le hη, lt_div_iff₀ hp]

/-- When `0 < p(x)`, `extLikelihoodRatio p q x = ENNReal.ofReal (q x / p x)`. -/
theorem extLikelihoodRatio_eq_ofReal_div {X : Type*} {p q : X → ℝ} {x : X} (hp : 0 < p x) :
    extLikelihoodRatio p q x = ENNReal.ofReal (q x / p x) := by
  rw [extLikelihoodRatio_def, ENNReal.ofReal_div_of_pos hp]

/-- Reciprocal relation `(extLikelihoodRatio p q x)⁻¹ = extLikelihoodRatio q p x` whenever
`p x ≠ 0 ∨ q x ≠ 0` (with `p x, q x ≥ 0`). -/
theorem inv_extLikelihoodRatio {X : Type*} {p q : X → ℝ} {x : X}
    (hp : 0 ≤ p x) (hq : 0 ≤ q x) (hsupp : p x ≠ 0 ∨ q x ≠ 0) :
    (extLikelihoodRatio p q x)⁻¹ = extLikelihoodRatio q p x := by
  rw [extLikelihoodRatio_def, extLikelihoodRatio_def, div_eq_mul_inv, div_eq_mul_inv]
  have h1 : ENNReal.ofReal (q x) ≠ 0 ∨ (ENNReal.ofReal (p x))⁻¹ ≠ ⊤ := by
    rcases hsupp with hp0 | hq0
    · right
      rw [ENNReal.inv_ne_top]
      exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp0))).ne'
    · left
      exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hq (Ne.symm hq0))).ne'
  rw [ENNReal.mul_inv h1 (Or.inl ENNReal.ofReal_ne_top), inv_inv, mul_comm]

/-- The Hellman-Cover parameter `γ_HC(p, q) = (max_x q(x) / p(x)) * (max_x p(x) / q(x))` in
`ℝ≥0∞`. -/
noncomputable def gammaHC {X : Type*} (p q : X → ℝ) : ℝ≥0∞ :=
  (⨆ x : X, extLikelihoodRatio p q x) * (⨆ x : X, extLikelihoodRatio q p x)

theorem gammaHC_def {X : Type*} (p q : X → ℝ) :
    gammaHC p q =
      (⨆ x : X, extLikelihoodRatio p q x) * (⨆ x : X, extLikelihoodRatio q p x) := by rfl

/-- Symmetry of the Hellman-Cover parameter `γ_HC(p, q) = γ_HC(q, p)`. -/
theorem gammaHC_symm {X : Type*} (p q : X → ℝ) : gammaHC p q = gammaHC q p :=
  mul_comm _ _

/-- For any two probability distributions `p, q ∈ Δ(X)`, `1 ≤ ⨆ x, extLikelihoodRatio p q x`. -/
theorem one_le_iSup_extLikelihoodRatio {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    1 ≤ ⨆ x : X, extLikelihoodRatio p q x := by
  have : Nonempty X := hp.nonempty
  by_contra h_lt
  push Not at h_lt
  have h_all : ∀ x : X, q x < p x := fun x ↦ by
    have hx : extLikelihoodRatio p q x < 1 := lt_of_le_of_lt (le_iSup _ x) h_lt
    by_cases hp0 : p x = 0
    · by_cases hq0 : q x = 0
      · exfalso
        have hsum_lt : ∑ y : X, q y < ∑ y : X, p y := by
          refine sum_lt_sum (fun y _ ↦ ?_) ?_
          · have hy : extLikelihoodRatio p q y ≤ 1 := (le_iSup _ y).trans h_lt.le
            by_cases hpy : p y = 0
            · by_cases hqy : q y = 0
              · rw [hpy, hqy]
              · have hqpos : 0 < ENNReal.ofReal (q y) :=
                  ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hq.nonneg y) (Ne.symm hqy))
                rw [extLikelihoodRatio_def, hpy, ENNReal.ofReal_zero,
                  ENNReal.div_zero hqpos.ne'] at hy
                exact absurd hy (by simp)
            · have hppos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hpy)
              rw [extLikelihoodRatio_eq_ofReal_div hppos, ← ENNReal.ofReal_one,
                ENNReal.ofReal_le_ofReal_iff zero_le_one] at hy
              exact (div_le_one hppos).mp hy
          · obtain ⟨z, hz⟩ := hq.exists_pos
            refine ⟨z, mem_univ z, ?_⟩
            have hz_lt : extLikelihoodRatio p q z < 1 := lt_of_le_of_lt (le_iSup _ z) h_lt
            have hpz_ne : p z ≠ 0 := by
              intro hpz0
              have hqpos : 0 < ENNReal.ofReal (q z) := ENNReal.ofReal_pos.mpr hz
              rw [extLikelihoodRatio_def, hpz0, ENNReal.ofReal_zero,
                ENNReal.div_zero hqpos.ne'] at hz_lt
              exact not_top_lt hz_lt
            have hpz_pos : 0 < p z := lt_of_le_of_ne (hp.nonneg z) (Ne.symm hpz_ne)
            rw [extLikelihoodRatio_eq_ofReal_div hpz_pos, ← ENNReal.ofReal_one,
              ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hz_lt
            exact (div_lt_one hpz_pos).mp hz_lt
        linarith [hp.sum_eq_one, hq.sum_eq_one]
      · have hqpos : 0 < ENNReal.ofReal (q x) :=
          ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hq.nonneg x) (Ne.symm hq0))
        rw [extLikelihoodRatio_def, hp0, ENNReal.ofReal_zero, ENNReal.div_zero hqpos.ne'] at hx
        exact False.elim (not_top_lt hx)
    · have hppos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hp0)
      rw [extLikelihoodRatio_eq_ofReal_div hppos, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hx
      exact (div_lt_one hppos).mp hx
  have h_sum : (∑ x : X, q x) < ∑ x : X, p x :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ h_all x
  linarith [hp.sum_eq_one, hq.sum_eq_one]

/-- For any two probability distributions `p, q ∈ Δ(X)`, `1 ≤ gammaHC p q`. -/
theorem one_le_gammaHC {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    1 ≤ gammaHC p q := by
  rw [gammaHC_def, ← mul_one (1 : ℝ≥0∞)]
  exact mul_le_mul' (one_le_iSup_extLikelihoodRatio hp hq) (one_le_iSup_extLikelihoodRatio hq hp)

/-- When `p` and `q` are strictly positive on a non-empty finite alphabet `X`, `gammaHC p q` equals
`ENNReal.ofReal ((sSup ((q / p) '' univ)) * (sSup ((p / q) '' univ)))`. -/
theorem gammaHC_eq_ofReal_sSup {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x) :
    gammaHC p q = ENNReal.ofReal
      (sSup ((fun x ↦ q x / p x) '' Set.univ) * sSup ((fun x ↦ p x / q x) '' Set.univ)) := by
  have : Nonempty X := hp.nonempty
  classical
  obtain ⟨x₁, _, hx₁⟩ := exists_max_image univ (fun x : X ↦ q x / p x) univ_nonempty
  obtain ⟨x₂, _, hx₂⟩ := exists_max_image univ (fun x : X ↦ p x / q x) univ_nonempty
  have hS1 : sSup ((fun x ↦ q x / p x) '' Set.univ) = q x₁ / p x₁ := by
    refine le_antisymm (csSup_le ⟨_, x₁, Set.mem_univ x₁, rfl⟩ ?_)
      (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨x₁, Set.mem_univ x₁, rfl⟩)
    rintro _ ⟨x, _, rfl⟩; exact hx₁ x (mem_univ x)
  have hS2 : sSup ((fun x ↦ p x / q x) '' Set.univ) = p x₂ / q x₂ := by
    refine le_antisymm (csSup_le ⟨_, x₂, Set.mem_univ x₂, rfl⟩ ?_)
      (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨x₂, Set.mem_univ x₂, rfl⟩)
    rintro _ ⟨x, _, rfl⟩; exact hx₂ x (mem_univ x)
  have hI1 : (⨆ x : X, extLikelihoodRatio p q x) = ENNReal.ofReal (q x₁ / p x₁) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [extLikelihoodRatio_eq_ofReal_div (hp_pos x)]
      exact ENNReal.ofReal_le_ofReal (hx₁ x (mem_univ x))
    · rw [← extLikelihoodRatio_eq_ofReal_div (hp_pos x₁)]
      exact le_iSup _ x₁
  have hI2 : (⨆ x : X, extLikelihoodRatio q p x) = ENNReal.ofReal (p x₂ / q x₂) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [extLikelihoodRatio_eq_ofReal_div (hq_pos x)]
      exact ENNReal.ofReal_le_ofReal (hx₂ x (mem_univ x))
    · rw [← extLikelihoodRatio_eq_ofReal_div (hq_pos x₂)]
      exact le_iSup _ x₂
  rw [gammaHC_def, hI1, hI2, hS1, hS2,
    ENNReal.ofReal_mul (div_nonneg (hq.nonneg x₁) (hp_pos x₁).le)]

/-- The `[0, ∞]`-valued LFD likelihood ratio `q(x) / p(x)` in `ℝ≥0∞`, taking the value `1`
when `p(x) = q(x) = 0`. -/
noncomputable def lfdLikelihoodRatio {X : Type*} (p q : X → ℝ) (x : X) : ℝ≥0∞ :=
  if p x = 0 ∧ q x = 0 then 1 else extLikelihoodRatio p q x

theorem lfdLikelihoodRatio_def {X : Type*} (p q : X → ℝ) (x : X) :
    lfdLikelihoodRatio p q x =
      if p x = 0 ∧ q x = 0 then 1 else extLikelihoodRatio p q x := by rfl

/-- Outside joint-zero symbols `p x = q x = 0`, `lfdLikelihoodRatio` agrees with
`extLikelihoodRatio`. -/
theorem lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne {X : Type*} {p q : X → ℝ} {x : X}
    (h : p x ≠ 0 ∨ q x ≠ 0) :
    lfdLikelihoodRatio p q x = extLikelihoodRatio p q x := by
  rw [lfdLikelihoodRatio_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_and_or.mpr h)]

/-- At joint-zero symbols `p x = q x = 0`, `lfdLikelihoodRatio p q x = 1`. -/
theorem lfdLikelihoodRatio_eq_one_of_zero {X : Type*} {p q : X → ℝ} {x : X}
    (hp : p x = 0) (hq : q x = 0) :
    lfdLikelihoodRatio p q x = 1 := by
  rw [lfdLikelihoodRatio_def, ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨hp, hq⟩ h0]

/-- Pointwise comparison `extLikelihoodRatio p q x ≤ lfdLikelihoodRatio p q x`. -/
theorem extLikelihoodRatio_le_lfdLikelihoodRatio {X : Type*} (p q : X → ℝ) (x : X) :
    extLikelihoodRatio p q x ≤ lfdLikelihoodRatio p q x := by
  rw [lfdLikelihoodRatio_def]
  split_ifs with h
  · rw [extLikelihoodRatio_def, h.1, h.2, ENNReal.ofReal_zero, ENNReal.zero_div]
    exact zero_le
  · exact le_rfl

/-- When `0 < p(x)`, `lfdLikelihoodRatio p q x = ENNReal.ofReal (q x / p x)`. -/
theorem lfdLikelihoodRatio_eq_ofReal_div {X : Type*} {p q : X → ℝ} {x : X} (hp : 0 < p x) :
    lfdLikelihoodRatio p q x = ENNReal.ofReal (q x / p x) := by
  rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inl hp.ne'),
    extLikelihoodRatio_eq_ofReal_div hp]

/-- Unconditional reciprocal relation `(lfdLikelihoodRatio p q x)⁻¹ = lfdLikelihoodRatio q p x`
for all `p x ≥ 0` and `q x ≥ 0` (including joint-zero symbols, where `1⁻¹ = 1`). -/
theorem inv_lfdLikelihoodRatio {X : Type*} {p q : X → ℝ} {x : X}
    (hp : 0 ≤ p x) (hq : 0 ≤ q x) :
    (lfdLikelihoodRatio p q x)⁻¹ = lfdLikelihoodRatio q p x := by
  by_cases hsupp : p x ≠ 0 ∨ q x ≠ 0
  · rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne hsupp,
      lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne hsupp.symm,
      inv_extLikelihoodRatio hp hq hsupp]
  · push Not at hsupp
    rw [lfdLikelihoodRatio_eq_one_of_zero hsupp.1 hsupp.2,
      lfdLikelihoodRatio_eq_one_of_zero hsupp.2 hsupp.1, inv_one]

/-- When `0 < p(x)` and `0 < η`,
`ENNReal.ofReal η < lfdLikelihoodRatio p q x ↔ η < q x / p x`. -/
theorem ofReal_lt_lfdLikelihoodRatio_iff_lt_div {X : Type*} {p q : X → ℝ} {x : X} {η : ℝ}
    (hp : 0 < p x) (hη : 0 < η) :
    ENNReal.ofReal η < lfdLikelihoodRatio p q x ↔ η < q x / p x := by
  rw [lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inl hp.ne'),
    ofReal_lt_extLikelihoodRatio_iff_lt_div hp hη]

/-- For any two probability distributions `p, q ∈ Δ(X)`, `1 ≤ ⨆ x, lfdLikelihoodRatio p q x`. -/
theorem one_le_iSup_lfdLikelihoodRatio {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    1 ≤ ⨆ x : X, lfdLikelihoodRatio p q x :=
  (one_le_iSup_extLikelihoodRatio hp hq).trans
    (iSup_mono fun x ↦ extLikelihoodRatio_le_lfdLikelihoodRatio p q x)

/-- Least favourable distribution (LFD) pair `(p*, q*) ∈ P₀ × P₁` for likelihood-ratio tests
under the `0 / 0 = 1` convention (`lfdLikelihoodRatio`). -/
def IsLFDPair {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (pStar qStar : X → ℝ) : Prop :=
  pStar ∈ P0 ∧ qStar ∈ P1 ∧
    (∀ η : ℝ, 0 < η → ∀ p ∈ P0,
      distSetProb p {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x} ≤
        distSetProb pStar {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x}) ∧
    (∀ η : ℝ, 0 < η → ∀ q ∈ P1,
      distSetProb qStar {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x} ≤
        distSetProb q {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x})

theorem isLFDPair_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (pStar qStar : X → ℝ) :
    IsLFDPair P0 P1 pStar qStar =
      (pStar ∈ P0 ∧ qStar ∈ P1 ∧
        (∀ η : ℝ, 0 < η → ∀ p ∈ P0,
          distSetProb p {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x} ≤
            distSetProb pStar {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x}) ∧
        (∀ η : ℝ, 0 < η → ∀ q ∈ P1,
          distSetProb qStar {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x} ≤
            distSetProb q {x | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x})) := by rfl

/-- Characterization of `IsLFDPair` in terms of `q*(x) / p*(x)` when `p* > 0`. -/
theorem isLFDPair_iff_likelihoodRatio {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {pStar qStar : X → ℝ} (hpStar : ∀ x, 0 < pStar x) :
    IsLFDPair P0 P1 pStar qStar ↔
      pStar ∈ P0 ∧ qStar ∈ P1 ∧
        (∀ η : ℝ, 0 < η → ∀ p ∈ P0,
          distSetProb p {x | η < qStar x / pStar x} ≤
            distSetProb pStar {x | η < qStar x / pStar x}) ∧
        (∀ η : ℝ, 0 < η → ∀ q ∈ P1,
          distSetProb qStar {x | η < qStar x / pStar x} ≤
            distSetProb q {x | η < qStar x / pStar x}) := by
  have h_set : ∀ η : ℝ, 0 < η →
      {x : X | ENNReal.ofReal η < lfdLikelihoodRatio pStar qStar x} =
        {x : X | η < qStar x / pStar x} := fun η hη ↦ by
    ext x; exact ofReal_lt_lfdLikelihoodRatio_iff_lt_div (hpStar x) hη
  rw [isLFDPair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun η hη ↦ by rw [h_set η hη])
    (forall₂_congr fun η hη ↦ by rw [h_set η hη])

/-- The set `𝒳_+ = argmax_{x ∈ X} q*(x) / p*(x)` maximizing `lfdLikelihoodRatio pStar qStar`. -/
def maxLRSet {X : Type*} (pStar qStar : X → ℝ) : Set X :=
  {x : X | ∀ y : X, lfdLikelihoodRatio pStar qStar y ≤ lfdLikelihoodRatio pStar qStar x}

theorem maxLRSet_def {X : Type*} (pStar qStar : X → ℝ) :
    maxLRSet pStar qStar =
      {x : X | ∀ y : X, lfdLikelihoodRatio pStar qStar y ≤ lfdLikelihoodRatio pStar qStar x} := by
  rfl

/-- The set `𝒳_- = argmin_{x ∈ X} q*(x) / p*(x)` minimizing `lfdLikelihoodRatio pStar qStar`. -/
def minLRSet {X : Type*} (pStar qStar : X → ℝ) : Set X :=
  {x : X | ∀ y : X, lfdLikelihoodRatio pStar qStar x ≤ lfdLikelihoodRatio pStar qStar y}

theorem minLRSet_def {X : Type*} (pStar qStar : X → ℝ) :
    minLRSet pStar qStar =
      {x : X | ∀ y : X, lfdLikelihoodRatio pStar qStar x ≤ lfdLikelihoodRatio pStar qStar y} := by
  rfl

/-- Characterization of `maxLRSet` via real division when `p* > 0` and `q* ≥ 0`. -/
theorem mem_maxLRSet_iff_le_div {X : Type*} {pStar qStar : X → ℝ} (hpStar : ∀ x, 0 < pStar x)
    (hqStar : ∀ x, 0 ≤ qStar x) (x : X) :
    x ∈ maxLRSet pStar qStar ↔ ∀ y : X, qStar y / pStar y ≤ qStar x / pStar x := by
  rw [maxLRSet_def]; simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun y ↦ ?_
  rw [lfdLikelihoodRatio_eq_ofReal_div (hpStar y), lfdLikelihoodRatio_eq_ofReal_div (hpStar x),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (hqStar x) (hpStar x).le)]

/-- Characterization of `minLRSet` via real division when `p* > 0` and `q* ≥ 0`. -/
theorem mem_minLRSet_iff_div_le {X : Type*} {pStar qStar : X → ℝ} (hpStar : ∀ x, 0 < pStar x)
    (hqStar : ∀ x, 0 ≤ qStar x) (x : X) :
    x ∈ minLRSet pStar qStar ↔ ∀ y : X, qStar x / pStar x ≤ qStar y / pStar y := by
  rw [minLRSet_def]; simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun y ↦ ?_
  rw [lfdLikelihoodRatio_eq_ofReal_div (hpStar x), lfdLikelihoodRatio_eq_ofReal_div (hpStar y),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (hqStar y) (hpStar y).le)]

/-- On a non-empty finite alphabet `X`, `maxLRSet pStar qStar` is non-empty. -/
theorem maxLRSet_nonempty {X : Type*} [Finite X] [Nonempty X] (pStar qStar : X → ℝ) :
    (maxLRSet pStar qStar).Nonempty := by
  cases nonempty_fintype X
  obtain ⟨x, _, hx⟩ := exists_max_image univ (lfdLikelihoodRatio pStar qStar) univ_nonempty
  exact ⟨x, fun y ↦ hx y (mem_univ y)⟩

/-- For non-negative `p*, q*`, `minLRSet pStar qStar` coincides with `maxLRSet qStar pStar`
(`argmax_x p*(x) / q*(x)` under the `0 / 0 = 1` convention). -/
theorem minLRSet_eq_maxLRSet_swap_of_nonneg {X : Type*} {pStar qStar : X → ℝ}
    (hpStar : ∀ x, 0 ≤ pStar x) (hqStar : ∀ x, 0 ≤ qStar x) :
    minLRSet pStar qStar = maxLRSet qStar pStar := by
  ext x
  simp only [minLRSet_def, maxLRSet_def, Set.mem_ofPred_eq]
  refine forall_congr' fun y ↦ ?_
  rw [← inv_lfdLikelihoodRatio (hpStar x) (hqStar x),
    ← inv_lfdLikelihoodRatio (hpStar y) (hqStar y), ENNReal.inv_le_inv]

/-- For probability distributions `p*, q* ∈ Δ(X)`, `minLRSet pStar qStar` coincides with
`maxLRSet qStar pStar` (`argmax_x p*(x) / q*(x)`). -/
theorem minLRSet_eq_maxLRSet_swap {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) (hqStar : IsProbDist qStar) :
    minLRSet pStar qStar = maxLRSet qStar pStar :=
  minLRSet_eq_maxLRSet_swap_of_nonneg hpStar.nonneg hqStar.nonneg

/-- On a non-empty finite alphabet `X`, `minLRSet pStar qStar` is non-empty. -/
theorem minLRSet_nonempty_of_finite {X : Type*} [Finite X] [Nonempty X] (pStar qStar : X → ℝ) :
    (minLRSet pStar qStar).Nonempty := by
  cases nonempty_fintype X
  obtain ⟨x, _, hx⟩ := exists_min_image univ (lfdLikelihoodRatio pStar qStar) univ_nonempty
  exact ⟨x, fun y ↦ hx y (mem_univ y)⟩

/-- For `p* ∈ Δ(X)` and `q* : X → ℝ`, `minLRSet pStar qStar` is non-empty. -/
theorem minLRSet_nonempty {X : Type*} [Fintype X] {pStar qStar : X → ℝ}
    (hpStar : IsProbDist pStar) :
    (minLRSet pStar qStar).Nonempty := by
  have : Nonempty X := hpStar.nonempty
  exact minLRSet_nonempty_of_finite pStar qStar

/-- Weak LFD pair `(p*, q*) ∈ P₀ × P₁` controlling probabilities of `maxLRSet` and `minLRSet`. -/
def IsWeakLFDPair {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (pStar qStar : X → ℝ) : Prop :=
  pStar ∈ P0 ∧ qStar ∈ P1 ∧
    (∀ p ∈ P0,
      distSetProb p (maxLRSet pStar qStar) ≤ distSetProb pStar (maxLRSet pStar qStar) ∧
      distSetProb pStar (minLRSet pStar qStar) ≤ distSetProb p (minLRSet pStar qStar)) ∧
    (∀ q ∈ P1,
      distSetProb qStar (maxLRSet pStar qStar) ≤ distSetProb q (maxLRSet pStar qStar) ∧
      distSetProb q (minLRSet pStar qStar) ≤ distSetProb qStar (minLRSet pStar qStar))

theorem isWeakLFDPair_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (pStar qStar : X → ℝ) :
    IsWeakLFDPair P0 P1 pStar qStar =
      (pStar ∈ P0 ∧ qStar ∈ P1 ∧
        (∀ p ∈ P0,
          distSetProb p (maxLRSet pStar qStar) ≤ distSetProb pStar (maxLRSet pStar qStar) ∧
          distSetProb pStar (minLRSet pStar qStar) ≤ distSetProb p (minLRSet pStar qStar)) ∧
        (∀ q ∈ P1,
          distSetProb qStar (maxLRSet pStar qStar) ≤ distSetProb q (maxLRSet pStar qStar) ∧
          distSetProb q (minLRSet pStar qStar) ≤ distSetProb qStar (minLRSet pStar qStar))) := by
  rfl

private theorem exists_pos_threshold_for_upper_set {X : Type*} [Finite X] (f : X → ℝ≥0∞)
    {r₀ : ℝ≥0∞} (hr₀ : r₀ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ {x : X | ENNReal.ofReal η < f x} = {x : X | r₀ ≤ f x} := by
  cases nonempty_fintype X
  classical
  let Slt : Finset X := univ.filter fun x ↦ f x < r₀
  let b1 : ℝ≥0∞ := if h : Slt.Nonempty then Slt.sup' h f else 0
  have hb1_lt : b1 < r₀ := by
    dsimp [b1]; split_ifs with h
    · rw [sup'_lt_iff]; exact fun x hx ↦ (mem_filter.mp hx).2
    · exact pos_iff_ne_zero.mpr hr₀
  have hb1_ne_top : b1 ≠ ⊤ := ne_top_of_lt hb1_lt
  let r1 : ℝ≥0∞ := min r₀ (b1 + 1)
  have hr1_ne_top : r1 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _)
    (ENNReal.add_lt_top.mpr ⟨hb1_ne_top.lt_top, ENNReal.one_lt_top⟩))
  have h_toReal_lt : b1.toReal < r1.toReal :=
    (ENNReal.toReal_lt_toReal hb1_ne_top hr1_ne_top).mpr
      (lt_min hb1_lt (ENNReal.lt_add_right hb1_ne_top one_ne_zero))
  have hb1_nonneg : 0 ≤ b1.toReal := ENNReal.toReal_nonneg
  let η : ℝ := (b1.toReal + r1.toReal) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hb1_lt_η : b1 < ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal hb1_ne_top, ENNReal.ofReal_lt_ofReal_iff hη_pos]
    dsimp [η]; linarith
  have hη_lt_r₀ : ENNReal.ofReal η < r₀ := by
    have hη_lt_r1 : ENNReal.ofReal η < r1 := by
      rw [← ENNReal.ofReal_toReal hr1_ne_top,
        ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r1.toReal)]
      dsimp [η]; linarith
    exact lt_of_lt_of_le hη_lt_r1 (min_le_left r₀ (b1 + 1))
  refine ⟨η, hη_pos, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hηx ↦ ?_, fun hr₀x ↦ lt_of_lt_of_le hη_lt_r₀ hr₀x⟩
  by_contra hnot; push Not at hnot
  have hx_mem : x ∈ Slt := mem_filter.mpr ⟨mem_univ x, hnot⟩
  have hfx_le_b1 : f x ≤ b1 := by
    dsimp [b1]; split_ifs with h
    · exact le_sup' f hx_mem
    · exact False.elim (h ⟨x, hx_mem⟩)
  exact not_lt_of_ge hfx_le_b1 (lt_trans hb1_lt_η hηx)

/-- Every strong LFD pair `(p*, q*)` is unconditionally a weak LFD pair under the `0 / 0 = 1`
convention (`lfdLikelihoodRatio`). -/
theorem IsLFDPair.isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) {pStar qStar : X → ℝ}
    (hLFD : IsLFDPair P0 P1 pStar qStar) : IsWeakLFDPair P0 P1 pStar qStar := by
  rcases hLFD with ⟨hpStar_mem, hqStar_mem, hLFD0, hLFD1⟩
  have hpStar_prob : IsProbDist pStar := hP0 hpStar_mem
  have hqStar_prob : IsProbDist qStar := hP1 hqStar_mem
  have : Nonempty X := hpStar_prob.nonempty
  let f := lfdLikelihoodRatio pStar qStar
  rcases maxLRSet_nonempty pStar qStar with ⟨xMax, hxMax⟩
  have hrMax_ne_zero : f xMax ≠ 0 := by
    have hge : 1 ≤ f xMax :=
      (one_le_iSup_lfdLikelihoodRatio hpStar_prob hqStar_prob).trans (iSup_le hxMax)
    exact (lt_of_lt_of_le zero_lt_one hge).ne'
  obtain ⟨ηMax, hηMax_pos, hηMax_set⟩ := exists_pos_threshold_for_upper_set f hrMax_ne_zero
  have h_maxSet_eq : {x : X | ENNReal.ofReal ηMax < f x} = maxLRSet pStar qStar := by
    rw [hηMax_set]; ext x; simp only [Set.mem_ofPred_eq, maxLRSet_def]
    exact ⟨fun hx y ↦ le_trans (hxMax y) hx, fun hx ↦ hx xMax⟩
  obtain ⟨xMin, hxMin_mem⟩ := minLRSet_nonempty hpStar_prob
  have hxMin : ∀ y : X, f xMin ≤ f y := hxMin_mem
  have h_min_compl :
      (∀ p ∈ P0, distSetProb pStar (minLRSet pStar qStar) ≤ distSetProb p (minLRSet pStar qStar)) ∧
      (∀ q ∈ P1, distSetProb q (minLRSet pStar qStar) ≤
        distSetProb qStar (minLRSet pStar qStar)) := by
    by_cases h_exist_gt : ∃ y : X, f xMin < f y
    · classical
      let Sgt : Finset X := univ.filter fun y ↦ f xMin < f y
      have hSgt_ne : Sgt.Nonempty :=
        let ⟨y, hy⟩ := h_exist_gt
        ⟨y, mem_filter.mpr ⟨mem_univ y, hy⟩⟩
      let rMin1 : ℝ≥0∞ := Sgt.inf' hSgt_ne f
      have hrMin1_gt : f xMin < rMin1 := by
        dsimp [rMin1]; rw [lt_inf'_iff]; exact fun y hy ↦ (mem_filter.mp hy).2
      obtain ⟨ηMin, hηMin_pos, hηMin_set⟩ :=
        exists_pos_threshold_for_upper_set f (pos_of_gt hrMin1_gt).ne'
      have h_minCompl_eq :
          {x : X | ENNReal.ofReal ηMin < f x} = (minLRSet pStar qStar)ᶜ := by
        rw [hηMin_set, minLRSet_def]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        refine ⟨fun hx h_all ↦ not_lt_of_ge (le_trans hx (h_all xMin)) hrMin1_gt, fun h_not ↦ ?_⟩
        push Not at h_not; rcases h_not with ⟨y, hy⟩
        have hxy : f xMin < f x := lt_of_le_of_lt (hxMin y) hy
        exact inf'_le f (mem_filter.mpr ⟨mem_univ x, hxy⟩)
      refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · have h1 := hLFD0 ηMin hηMin_pos p hp
        rw [h_minCompl_eq, distSetProb_compl (hP0 hp), distSetProb_compl hpStar_prob] at h1
        linarith
      · have h1 := hLFD1 ηMin hηMin_pos q hq
        rw [h_minCompl_eq, distSetProb_compl (hP1 hq), distSetProb_compl hqStar_prob] at h1
        linarith
    · have h_min_univ : minLRSet pStar qStar = Set.univ := by
        rw [minLRSet_def]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun y ↦ le_trans (not_lt.mp fun hlt ↦ h_exist_gt ⟨x, hlt⟩) (hxMin y)
      rw [h_min_univ]; refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · rw [distSetProb_univ hpStar_prob, distSetProb_univ (hP0 hp)]
      · rw [distSetProb_univ (hP1 hq), distSetProb_univ hqStar_prob]
  refine ⟨hpStar_mem, hqStar_mem, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · have hmax := hLFD0 ηMax hηMax_pos p hp; rw [h_maxSet_eq] at hmax
    exact ⟨hmax, h_min_compl.1 p hp⟩
  · have hmax := hLFD1 ηMax hηMax_pos q hq; rw [h_maxSet_eq] at hmax
    exact ⟨hmax, h_min_compl.2 q hq⟩

/-! ### Section 2: Generalized Ratios `γ`, `C`, `γ̄` in `ℝ≥0∞`, and Remark 2 -/

/-- Set of valid weight pairs `(f_+, f_-)` with `f_+ ≥ 0`, `f_- ≥ 0`, and `f_+ + f_- ≤ 1`. -/
def validWeightPairs (X : Type*) : Set ((X → ℝ) × (X → ℝ)) :=
  {fg | (∀ x, 0 ≤ fg.1 x) ∧ (∀ x, 0 ≤ fg.2 x) ∧ (∀ x, fg.1 x + fg.2 x ≤ 1)}

theorem validWeightPairs_def (X : Type*) :
    validWeightPairs X =
      {fg | (∀ x, 0 ≤ fg.1 x) ∧ (∀ x, 0 ≤ fg.2 x) ∧ (∀ x, fg.1 x + fg.2 x ≤ 1)} := by rfl

@[simp]
theorem mem_validWeightPairs_iff {X : Type*} {fg : (X → ℝ) × (X → ℝ)} :
    fg ∈ validWeightPairs X ↔
      (∀ x, 0 ≤ fg.1 x) ∧ (∀ x, 0 ≤ fg.2 x) ∧ (∀ x, fg.1 x + fg.2 x ≤ 1) := by rfl

/-- The constant weight pair `(fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)` belongs to `validWeightPairs X`. -/
theorem half_pair_mem_validWeightPairs (X : Type*) :
    ((fun _ : X ↦ (1 / 2 : ℝ)), (fun _ : X ↦ (1 / 2 : ℝ))) ∈ validWeightPairs X :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Coupled expectation ratio `(𝔼_q[f_+] * 𝔼_p[f_-]) / (𝔼_q[f_-] * 𝔼_p[f_+])` in `ℝ≥0∞`, obeying
`0 / 0 = 0` and `(> 0) / 0 = ⊤`. -/
noncomputable def gammaRatio {X : Type*} [Fintype X] (fPlus fMinus p q : X → ℝ) : ℝ≥0∞ :=
  (ennrealExpect q fPlus * ennrealExpect p fMinus) /
    (ennrealExpect q fMinus * ennrealExpect p fPlus)

theorem gammaRatio_def {X : Type*} [Fintype X] (fPlus fMinus p q : X → ℝ) :
    gammaRatio fPlus fMinus p q =
      (ennrealExpect q fPlus * ennrealExpect p fMinus) /
        (ennrealExpect q fMinus * ennrealExpect p fPlus) := by rfl

/-- Exact factoring of `gammaRatio` into `(𝔼_q[f_+] / 𝔼_p[f_+]) * (𝔼_p[f_-] / 𝔼_q[f_-])` in
`ℝ≥0∞`. -/
theorem gammaRatio_eq_mul_lr {X : Type*} [Fintype X] (fPlus fMinus p q : X → ℝ) :
    gammaRatio fPlus fMinus p q =
      (ennrealExpect q fPlus / ennrealExpect p fPlus) *
        (ennrealExpect p fMinus / ennrealExpect q fMinus) := by
  rw [gammaRatio_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ennrealExpect_ne_top p fPlus))
      (Or.inl (ennrealExpect_ne_top q fMinus))]
  calc
    (ennrealExpect q fPlus * ennrealExpect p fMinus) *
        ((ennrealExpect q fMinus)⁻¹ * (ennrealExpect p fPlus)⁻¹)
      = (ennrealExpect q fPlus * ennrealExpect p fMinus) *
          ((ennrealExpect p fPlus)⁻¹ * (ennrealExpect q fMinus)⁻¹) := by
          rw [mul_comm (ennrealExpect q fMinus)⁻¹]
    _ = (ennrealExpect q fPlus * (ennrealExpect p fPlus)⁻¹) *
          (ennrealExpect p fMinus * (ennrealExpect q fMinus)⁻¹) :=
          mul_mul_mul_comm _ _ _ _

/-- Exact factoring of `gammaRatio` into `(𝔼_q[f_+] / 𝔼_q[f_-]) * (𝔼_p[f_-] / 𝔼_p[f_+])` in
`ℝ≥0∞`. -/
theorem gammaRatio_eq_mul_hyp {X : Type*} [Fintype X] (fPlus fMinus p q : X → ℝ) :
    gammaRatio fPlus fMinus p q =
      (ennrealExpect q fPlus / ennrealExpect q fMinus) *
        (ennrealExpect p fMinus / ennrealExpect p fPlus) := by
  rw [gammaRatio_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ennrealExpect_ne_top p fPlus))
      (Or.inl (ennrealExpect_ne_top q fMinus)),
    mul_mul_mul_comm]

/-- When `distExpect q fPlus ≥ 0` and the denominator expectations are positive,
`gammaRatio` agrees with `ENNReal.ofReal` of the real ratio. -/
theorem gammaRatio_eq_ofReal {X : Type*} [Fintype X] {fPlus fMinus p q : X → ℝ}
    (hqP : 0 ≤ distExpect q fPlus)
    (hqM : 0 < distExpect q fMinus) (hpP : 0 < distExpect p fPlus) :
    gammaRatio fPlus fMinus p q = ENNReal.ofReal
      ((distExpect q fPlus * distExpect p fMinus) /
        (distExpect q fMinus * distExpect p fPlus)) := by
  rw [gammaRatio_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def,
    ← ENNReal.ofReal_mul hqP, ← ENNReal.ofReal_mul hqM.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos hqM hpP)]

/-- Positive scalar rescaling of `f_+` and `f_-` preserves `gammaRatio`. -/
theorem gammaRatio_smul {X : Type*} [Fintype X] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (fPlus fMinus p q : X → ℝ) :
    gammaRatio (c₁ • fPlus) (c₂ • fMinus) p q = gammaRatio fPlus fMinus p q := by
  have hc₁_ne0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁).ne'
  have hc₂_ne0 : ENNReal.ofReal c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₂).ne'
  rw [gammaRatio_eq_mul_lr, gammaRatio_eq_mul_lr, ennrealExpect_smul q hc₁.le,
    ennrealExpect_smul p hc₁.le, ennrealExpect_smul p hc₂.le, ennrealExpect_smul q hc₂.le,
    ENNReal.mul_div_mul_left _ _ hc₁_ne0 ENNReal.ofReal_ne_top,
    ENNReal.mul_div_mul_left _ _ hc₂_ne0 ENNReal.ofReal_ne_top]

/-- Decoupled expectation ratio `(𝔼_q[f_+] * 𝔼_p[f_-]) / (𝔼_{q'}[f_-] * 𝔼_{p'}[f_+])` in `ℝ≥0∞`. -/
noncomputable def cRatio {X : Type*} [Fintype X] (fPlus fMinus p p' q q' : X → ℝ) : ℝ≥0∞ :=
  (ennrealExpect q fPlus * ennrealExpect p fMinus) /
    (ennrealExpect q' fMinus * ennrealExpect p' fPlus)

theorem cRatio_def {X : Type*} [Fintype X] (fPlus fMinus p p' q q' : X → ℝ) :
    cRatio fPlus fMinus p p' q q' =
      (ennrealExpect q fPlus * ennrealExpect p fMinus) /
        (ennrealExpect q' fMinus * ennrealExpect p' fPlus) := by rfl

@[simp]
theorem cRatio_diag {X : Type*} [Fintype X] (fPlus fMinus p q : X → ℝ) :
    cRatio fPlus fMinus p p q q = gammaRatio fPlus fMinus p q := by rfl

/-- When `distExpect q fPlus ≥ 0` and the denominator expectations are positive,
`cRatio` agrees with `ENNReal.ofReal` of the real ratio. -/
theorem cRatio_eq_ofReal {X : Type*} [Fintype X] {fPlus fMinus p p' q q' : X → ℝ}
    (hqP : 0 ≤ distExpect q fPlus)
    (hqM : 0 < distExpect q' fMinus) (hpP : 0 < distExpect p' fPlus) :
    cRatio fPlus fMinus p p' q q' = ENNReal.ofReal
      ((distExpect q fPlus * distExpect p fMinus) /
        (distExpect q' fMinus * distExpect p' fPlus)) := by
  rw [cRatio_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def,
    ← ENNReal.ofReal_mul hqP, ← ENNReal.ofReal_mul hqM.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos hqM hpP)]

/-- Positive scalar rescaling of `f_+` and `f_-` preserves `cRatio`. -/
theorem cRatio_smul {X : Type*} [Fintype X] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (fPlus fMinus p p' q q' : X → ℝ) :
    cRatio (c₁ • fPlus) (c₂ • fMinus) p p' q q' = cRatio fPlus fMinus p p' q q' := by
  have hc₁_ne0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁).ne'
  have hc₂_ne0 : ENNReal.ofReal c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₂).ne'
  have hfactor : ∀ gPlus gMinus : X → ℝ,
      cRatio gPlus gMinus p p' q q' =
        (ennrealExpect q gPlus / ennrealExpect p' gPlus) *
          (ennrealExpect p gMinus / ennrealExpect q' gMinus) := fun gPlus gMinus ↦ by
    rw [cRatio_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (ennrealExpect_ne_top p' gPlus))
        (Or.inl (ennrealExpect_ne_top q' gMinus))]
    calc
      (ennrealExpect q gPlus * ennrealExpect p gMinus) *
          ((ennrealExpect q' gMinus)⁻¹ * (ennrealExpect p' gPlus)⁻¹)
        = (ennrealExpect q gPlus * ennrealExpect p gMinus) *
            ((ennrealExpect p' gPlus)⁻¹ * (ennrealExpect q' gMinus)⁻¹) := by
            rw [mul_comm (ennrealExpect q' gMinus)⁻¹]
      _ = (ennrealExpect q gPlus * (ennrealExpect p' gPlus)⁻¹) *
            (ennrealExpect p gMinus * (ennrealExpect q' gMinus)⁻¹) :=
            mul_mul_mul_comm _ _ _ _
  rw [hfactor, hfactor, ennrealExpect_smul q hc₁.le, ennrealExpect_smul p' hc₁.le,
    ennrealExpect_smul p hc₂.le, ennrealExpect_smul q' hc₂.le,
    ENNReal.mul_div_mul_left _ _ hc₁_ne0 ENNReal.ofReal_ne_top,
    ENNReal.mul_div_mul_left _ _ hc₂_ne0 ENNReal.ofReal_ne_top]

/-- Inner infimum objective `min_{p ∈ P₀, q ∈ P₁} gammaRatio f_+ f_- p q` in `ℝ≥0∞`. -/
noncomputable def gammaObj {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (fPlus fMinus : X → ℝ) :
    ℝ≥0∞ :=
  ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fPlus fMinus p q

theorem gammaObj_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (fPlus fMinus : X → ℝ) :
    gammaObj P0 P1 fPlus fMinus = ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fPlus fMinus p q := by rfl

@[simp]
theorem gammaObj_singleton {X : Type*} [Fintype X] (p q fPlus fMinus : X → ℝ) :
    gammaObj {p} {q} fPlus fMinus = gammaRatio fPlus fMinus p q := by
  simp [gammaObj_def]

/-- Inner infimum objective `min_{p, p' ∈ P₀, q, q' ∈ P₁} cRatio f_+ f_- p p' q q'` in `ℝ≥0∞`. -/
noncomputable def cObj {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (fPlus fMinus : X → ℝ) :
    ℝ≥0∞ :=
  ⨅ p ∈ P0, ⨅ p' ∈ P0, ⨅ q ∈ P1, ⨅ q' ∈ P1, cRatio fPlus fMinus p p' q q'

theorem cObj_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (fPlus fMinus : X → ℝ) :
    cObj P0 P1 fPlus fMinus =
      ⨅ p ∈ P0, ⨅ p' ∈ P0, ⨅ q ∈ P1, ⨅ q' ∈ P1, cRatio fPlus fMinus p p' q q' := by rfl

@[simp]
theorem cObj_singleton {X : Type*} [Fintype X] (p q fPlus fMinus : X → ℝ) :
    cObj {p} {q} fPlus fMinus = gammaRatio fPlus fMinus p q := by
  simp [cObj_def]

/-- For every weight pair `(f_+, f_-)`, `cObj P0 P1 fPlus fMinus ≤ gammaObj P0 P1 fPlus fMinus`. -/
theorem cObj_le_gammaObj {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (fPlus fMinus : X → ℝ) :
    cObj P0 P1 fPlus fMinus ≤ gammaObj P0 P1 fPlus fMinus := by
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
  calc
    cObj P0 P1 fPlus fMinus
      ≤ ⨅ p' ∈ P0, ⨅ q₁ ∈ P1, ⨅ q' ∈ P1, cRatio fPlus fMinus p p' q₁ q' := biInf_le _ hp
    _ ≤ ⨅ q₁ ∈ P1, ⨅ q' ∈ P1, cRatio fPlus fMinus p p q₁ q' := biInf_le _ hp
    _ ≤ ⨅ q' ∈ P1, cRatio fPlus fMinus p p q q' := biInf_le _ hq
    _ ≤ cRatio fPlus fMinus p p q q := biInf_le _ hq
    _ = gammaRatio fPlus fMinus p q := by rfl

/-- The generalized adversarial likelihood-ratio supremum `γ` in `ℝ≥0∞`. -/
noncomputable def advGamma {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : ℝ≥0∞ :=
  ⨆ fg ∈ validWeightPairs X, gammaObj P0 P1 fg.1 fg.2

theorem advGamma_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    advGamma P0 P1 = ⨆ fg ∈ validWeightPairs X, gammaObj P0 P1 fg.1 fg.2 := by rfl

/-- The generalized decoupled boundary ratio `C` in `ℝ≥0∞`. -/
noncomputable def advC {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : ℝ≥0∞ :=
  ⨆ fg ∈ validWeightPairs X, cObj P0 P1 fg.1 fg.2

theorem advC_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    advC P0 P1 = ⨆ fg ∈ validWeightPairs X, cObj P0 P1 fg.1 fg.2 := by rfl

/-- The minimax Hellman-Cover parameter `γ̄ = ⨅ p ∈ P₀, ⨅ q ∈ P₁, γ_HC(p, q)` in `ℝ≥0∞`. -/
noncomputable def gammaBar {X : Type*} (P0 P1 : Set (X → ℝ)) : ℝ≥0∞ :=
  ⨅ p ∈ P0, ⨅ q ∈ P1, gammaHC p q

theorem gammaBar_def {X : Type*} (P0 P1 : Set (X → ℝ)) :
    gammaBar P0 P1 = ⨅ p ∈ P0, ⨅ q ∈ P1, gammaHC p q := by rfl

@[simp]
theorem gammaBar_singleton {X : Type*} (p q : X → ℝ) :
    gammaBar ({p} : Set (X → ℝ)) {q} = gammaHC p q := by
  simp [gammaBar_def]

/-- `advC P0 P1 ≤ advGamma P0 P1` for all sets `P0, P1`. -/
theorem advC_le_advGamma {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    advC P0 P1 ≤ advGamma P0 P1 :=
  iSup₂_mono fun fg _ ↦ cObj_le_gammaObj P0 P1 fg.1 fg.2

/-- Positive scalar rescaling of `f_+` and `f_-` preserves `gammaObj`. -/
theorem gammaObj_smul {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (fPlus fMinus : X → ℝ) :
    gammaObj P0 P1 (c₁ • fPlus) (c₂ • fMinus) = gammaObj P0 P1 fPlus fMinus := by
  simp only [gammaObj_def, gammaRatio_smul hc₁ hc₂]

/-- Positive scalar rescaling of `f_+` and `f_-` preserves `cObj`. -/
theorem cObj_smul {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (fPlus fMinus : X → ℝ) :
    cObj P0 P1 (c₁ • fPlus) (c₂ • fMinus) = cObj P0 P1 fPlus fMinus := by
  simp only [cObj_def, cRatio_smul hc₁ hc₂]

/-- Any valid weight pair `(f_+, f_-) ∈ validWeightPairs X` satisfies
`gammaObj P0 P1 fPlus fMinus ≤ advGamma P0 P1`. -/
theorem gammaObj_le_advGamma {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ))
    {fPlus fMinus : X → ℝ} (hfg : (fPlus, fMinus) ∈ validWeightPairs X) :
    gammaObj P0 P1 fPlus fMinus ≤ advGamma P0 P1 := by
  rw [advGamma_def]
  exact le_iSup₂_of_le (fPlus, fMinus) hfg le_rfl

/-- Any valid weight pair `(f_+, f_-) ∈ validWeightPairs X` satisfies
`cObj P0 P1 fPlus fMinus ≤ advC P0 P1`. -/
theorem cObj_le_advC {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ))
    {fPlus fMinus : X → ℝ} (hfg : (fPlus, fMinus) ∈ validWeightPairs X) :
    cObj P0 P1 fPlus fMinus ≤ advC P0 P1 := by
  rw [advC_def]
  exact le_iSup₂_of_le (fPlus, fMinus) hfg le_rfl

/-- Any `[0, 1]`-valued weight functions `f_+, f_-` (without requiring `f_+ + f_- ≤ 1`) satisfy
`cObj P0 P1 fPlus fMinus ≤ advC P0 P1`. -/
theorem cObj_le_advC_of_Icc {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ))
    {fPlus fMinus : X → ℝ} (hfPlus : ∀ x, fPlus x ∈ Set.Icc (0 : ℝ) 1)
    (hfMinus : ∀ x, fMinus x ∈ Set.Icc (0 : ℝ) 1) :
    cObj P0 P1 fPlus fMinus ≤ advC P0 P1 := by
  let gPlus : X → ℝ := (1 / 2 : ℝ) • fPlus
  let gMinus : X → ℝ := (1 / 2 : ℝ) • fMinus
  have hg_mem : (gPlus, gMinus) ∈ validWeightPairs X := by
    rw [mem_validWeightPairs_iff]
    refine ⟨fun x ↦ mul_nonneg (by norm_num) (hfPlus x).1,
      fun x ↦ mul_nonneg (by norm_num) (hfMinus x).1, fun x ↦ ?_⟩
    simp only [gPlus, gMinus, Pi.smul_apply, smul_eq_mul]
    linarith [(hfPlus x).2, (hfMinus x).2]
  calc
    cObj P0 P1 fPlus fMinus
      = cObj P0 P1 gPlus gMinus :=
        (cObj_smul P0 P1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
          fPlus fMinus).symm
    _ ≤ advC P0 P1 := cObj_le_advC P0 P1 hg_mem

/-- Characterization of `advC` over independent `[0, 1]`-valued weight functions `f_+, f_-`,
without requiring `f_+ + f_- ≤ 1`. -/
theorem advC_eq_iSup_Icc {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    advC P0 P1 =
      ⨆ fPlus ∈ {f : X → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1},
        ⨆ fMinus ∈ {f : X → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1},
          cObj P0 P1 fPlus fMinus := by
  refine le_antisymm ?_ ?_
  · rw [advC_def]
    refine iSup₂_le fun fg hfg ↦ ?_
    rw [mem_validWeightPairs_iff] at hfg
    rcases hfg with ⟨hfP_nn, hfM_nn, hf_sum⟩
    have hfP_mem : fg.1 ∈ {f : X → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} := fun x ↦
      ⟨hfP_nn x, by linarith [hfM_nn x, hf_sum x]⟩
    have hfM_mem : fg.2 ∈ {f : X → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} := fun x ↦
      ⟨hfM_nn x, by linarith [hfP_nn x, hf_sum x]⟩
    exact le_iSup₂_of_le fg.1 hfP_mem (le_iSup₂_of_le fg.2 hfM_mem le_rfl)
  · exact iSup₂_le fun fPlus hfPlus ↦ iSup₂_le fun fMinus hfMinus ↦
      cObj_le_advC_of_Icc P0 P1 hfPlus hfMinus

/-- For `P₀, P₁ ⊆ Δ(X)`, `1 ≤ advC P0 P1` (attained at `f_+ = f_- = 1 / 2`). -/
theorem one_le_advC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    1 ≤ advC P0 P1 := by
  let fg₀ : (X → ℝ) × (X → ℝ) := ((fun _ ↦ (1 / 2 : ℝ)), (fun _ ↦ (1 / 2 : ℝ)))
  refine le_trans ?_ (le_biSup (fun fg : (X → ℝ) × (X → ℝ) ↦ cObj P0 P1 fg.1 fg.2)
    (half_pair_mem_validWeightPairs X))
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
  have hc_pos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2)) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  dsimp [fg₀]
  rw [cRatio_def, ennrealExpect_const (hP1 hq), ennrealExpect_const (hP0 hp),
    ennrealExpect_const (hP1 hq'), ennrealExpect_const (hP0 hp'),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (ENNReal.div_self hc_pos.ne' ENNReal.ofReal_ne_top).ge

/-- For `P₀, P₁ ⊆ Δ(X)`, `1 ≤ advGamma P0 P1`. -/
theorem one_le_advGamma {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    1 ≤ advGamma P0 P1 :=
  (one_le_advC hP0 hP1).trans (advC_le_advGamma P0 P1)

/-- For `P₀, P₁ ⊆ Δ(X)`, `1 ≤ gammaBar P0 P1`. -/
theorem one_le_gammaBar {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    1 ≤ gammaBar P0 P1 :=
  le_iInf₂ fun _ hp ↦ le_iInf₂ fun _ hq ↦ one_le_gammaHC (hP0 hp) (hP1 hq)

/-- For hypothesis sets `P₀, P₁` and a valid weight pair `(f_+, f_-)`, if the decoupled objective
`cObj P0 P1 fPlus fMinus` vanishes, then either `𝔼_q[f_+] = 0` for some `q ∈ P₁` or
`𝔼_p[f_-] = 0` for some `p ∈ P₀`, so `0 / 0 = 0` forces `gammaObj P0 P1 fPlus fMinus = 0`. -/
theorem gammaObj_eq_zero_of_cObj_eq_zero {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {fPlus fMinus : X → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) (hC : cObj P0 P1 fPlus fMinus = 0) :
    gammaObj P0 P1 fPlus fMinus = 0 := by
  rcases hfg with ⟨hfP_nn, hfM_nn, hf_sum⟩
  have hfP_le1 : ∀ x, fPlus x ≤ 1 := fun x ↦ by linarith [hfM_nn x, hf_sum x]
  have hfM_le1 : ∀ x, fMinus x ≤ 1 := fun x ↦ by linarith [hfP_nn x, hf_sum x]
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hP0.isCompact.exists_isMinOn hP0.nonempty
    (continuous_distExpect_left fMinus).continuousOn
  obtain ⟨q₀, hq₀, hq₀_min⟩ := hP1.isCompact.exists_isMinOn hP1.nonempty
    (continuous_distExpect_left fPlus).continuousOn
  by_cases hq₀_zero : distExpect q₀ fPlus ≤ 0
  · refine le_antisymm ?_ zero_le
    have hq_exp0 : ennrealExpect q₀ fPlus = 0 := by
      rw [ennrealExpect_def]; exact ENNReal.ofReal_eq_zero.mpr hq₀_zero
    calc
      gammaObj P0 P1 fPlus fMinus ≤ gammaRatio fPlus fMinus p₀ q₀ :=
        (biInf_le _ hp₀).trans (biInf_le _ hq₀)
      _ = 0 := by simp [gammaRatio_def, hq_exp0]
  · by_cases hp₀_zero : distExpect p₀ fMinus ≤ 0
    · refine le_antisymm ?_ zero_le
      have hp_exp0 : ennrealExpect p₀ fMinus = 0 := by
        rw [ennrealExpect_def]; exact ENNReal.ofReal_eq_zero.mpr hp₀_zero
      calc
        gammaObj P0 P1 fPlus fMinus ≤ gammaRatio fPlus fMinus p₀ q₀ :=
          (biInf_le _ hp₀).trans (biInf_le _ hq₀)
        _ = 0 := by simp [gammaRatio_def, hp_exp0]
    · exfalso
      push Not at hq₀_zero hp₀_zero
      have h_pos : 0 < ENNReal.ofReal (distExpect q₀ fPlus * distExpect p₀ fMinus) :=
        ENNReal.ofReal_pos.mpr (mul_pos hq₀_zero hp₀_zero)
      have h_le_cObj :
          ENNReal.ofReal (distExpect q₀ fPlus * distExpect p₀ fMinus) ≤
            cObj P0 P1 fPlus fMinus := by
        refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦
          le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
        have hnum : ENNReal.ofReal (distExpect q₀ fPlus * distExpect p₀ fMinus) ≤
            ennrealExpect q fPlus * ennrealExpect p fMinus := by
          rw [ENNReal.ofReal_mul hq₀_zero.le, ennrealExpect_def, ennrealExpect_def]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hq₀_min hq))
            (ENNReal.ofReal_le_ofReal (hp₀_min hp))
        have hden : ennrealExpect q' fMinus * ennrealExpect p' fPlus ≤ 1 := by
          rw [← mul_one (1 : ℝ≥0∞), ennrealExpect_def, ennrealExpect_def]
          exact mul_le_mul'
            (ENNReal.ofReal_le_one.mpr (distExpect_le_of_le_const (hP1.isProbDist hq') hfM_le1))
            (ENNReal.ofReal_le_one.mpr (distExpect_le_of_le_const (hP0.isProbDist hp') hfP_le1))
        calc
          ENNReal.ofReal (distExpect q₀ fPlus * distExpect p₀ fMinus)
            = ENNReal.ofReal (distExpect q₀ fPlus * distExpect p₀ fMinus) / 1 := (div_one _).symm
          _ ≤ (ennrealExpect q fPlus * ennrealExpect p fMinus) /
                (ennrealExpect q' fMinus * ennrealExpect p' fPlus) :=
              ENNReal.div_le_div hnum hden
      rw [hC] at h_le_cObj
      exact not_le_of_gt h_pos h_le_cObj

/-- For non-negative `p, q, f`, `𝔼_q[f] / 𝔼_p[f] ≤ max_{x ∈ X} q(x) / p(x)` in `ℝ≥0∞`. -/
theorem ennrealExpect_div_le_iSup_extLikelihoodRatio {X : Type*} [Fintype X] {p q f : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hf : ∀ x, 0 ≤ f x) :
    ennrealExpect q f / ennrealExpect p f ≤ ⨆ x : X, extLikelihoodRatio p q x := by
  set M : ℝ≥0∞ := ⨆ x : X, extLikelihoodRatio p q x
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  · have h_pt : ∀ x : X, ENNReal.ofReal (q x) ≤ M * ENNReal.ofReal (p x) := fun x ↦ by
      have hx : extLikelihoodRatio p q x ≤ M := le_iSup _ x
      by_cases hp0 : p x = 0
      · by_cases hq0 : q x = 0
        · simp [hq0]
        · have hqpos : 0 < ENNReal.ofReal (q x) :=
            ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hq x) (Ne.symm hq0))
          rw [extLikelihoodRatio_def, hp0, ENNReal.ofReal_zero,
            ENNReal.div_zero hqpos.ne'] at hx
          exact False.elim (hM (top_unique hx))
      · have hppos : 0 < ENNReal.ofReal (p x) :=
          ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hp x) (Ne.symm hp0))
        exact (ENNReal.div_le_iff_le_mul (Or.inl hppos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hx
    have h_sum : ennrealExpect q f ≤ M * ennrealExpect p f := by
      rw [ennrealExpect_eq_sum hq hf, ennrealExpect_eq_sum hp hf, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul' (h_pt x) le_rfl
    by_cases hp_exp0 : ennrealExpect p f = 0
    · rw [hp_exp0, mul_zero] at h_sum
      rw [nonpos_iff_eq_zero.mp h_sum, hp_exp0, ENNReal.zero_div]
      exact zero_le
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hp_exp0)
        (Or.inl (ennrealExpect_ne_top p f))).mpr h_sum

/-- For any non-negative `p, q` and valid weight pair `(f_+, f_-)`,
`gammaRatio f_+ f_- p q ≤ gammaHC p q`. -/
theorem gammaRatio_le_gammaHC {X : Type*} [Fintype X] {p q fPlus fMinus : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hfg : (fPlus, fMinus) ∈ validWeightPairs X) :
    gammaRatio fPlus fMinus p q ≤ gammaHC p q := by
  rw [gammaRatio_eq_mul_lr, gammaHC_def]
  exact mul_le_mul' (ennrealExpect_div_le_iSup_extLikelihoodRatio hp hq hfg.1)
    (ennrealExpect_div_le_iSup_extLikelihoodRatio hq hp hfg.2.1)

/-- For any `p, q ∈ Δ(X)`,
`sup_{(f_+, f_-) ∈ validWeightPairs X} gammaRatio f_+ f_- p q = gammaHC p q`. -/
theorem iSup_gammaRatio_eq_gammaHC {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (⨆ fg ∈ validWeightPairs X, gammaRatio fg.1 fg.2 p q) = gammaHC p q := by
  have : Nonempty X := hp.nonempty
  refine le_antisymm (iSup₂_le fun fg hfg ↦ gammaRatio_le_gammaHC hp.nonneg hq.nonneg hfg) ?_
  classical
  obtain ⟨xPlus, _, hxPlus⟩ :=
    exists_max_image univ (extLikelihoodRatio p q) univ_nonempty
  obtain ⟨xMinus, _, hxMinus⟩ :=
    exists_max_image univ (extLikelihoodRatio q p) univ_nonempty
  have hsup1 : (⨆ x : X, extLikelihoodRatio p q x) = extLikelihoodRatio p q xPlus :=
    le_antisymm (iSup_le fun y ↦ hxPlus y (mem_univ y)) (le_iSup _ xPlus)
  have hsup2 : (⨆ x : X, extLikelihoodRatio q p x) = extLikelihoodRatio q p xMinus :=
    le_antisymm (iSup_le fun y ↦ hxMinus y (mem_univ y)) (le_iSup _ xMinus)
  let fPlus : X → ℝ := fun x ↦ if x = xPlus then (1 / 2 : ℝ) else 0
  let fMinus : X → ℝ := fun x ↦ if x = xMinus then (1 / 2 : ℝ) else 0
  have hfg_mem : (fPlus, fMinus) ∈ validWeightPairs X := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp [fPlus]; split_ifs <;> norm_num
    · dsimp [fMinus]; split_ifs <;> norm_num
    · dsimp [fPlus, fMinus]; split_ifs <;> norm_num
  have h_exp : ∀ (r : X → ℝ) (z : X),
      ennrealExpect r (fun x ↦ if x = z then (1 / 2 : ℝ) else 0) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (r z) := fun r z ↦ by
    have hdist : distExpect r (fun x ↦ if x = z then (1 / 2 : ℝ) else 0) = (1 / 2) * r z := by
      simp [distExpect_def, mul_ite]; ring
    rw [ennrealExpect_def, hdist, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hc_ne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have h_val : gammaRatio fPlus fMinus p q = gammaHC p q := by
    rw [gammaRatio_eq_mul_lr, gammaHC_def, hsup1, hsup2]
    dsimp [fPlus, fMinus]
    rw [h_exp q xPlus, h_exp p xPlus, h_exp p xMinus, h_exp q xMinus,
      ENNReal.mul_div_mul_left _ _ hc_ne0 ENNReal.ofReal_ne_top,
      ENNReal.mul_div_mul_left _ _ hc_ne0 ENNReal.ofReal_ne_top]
    rfl
  rw [← h_val]
  exact le_biSup (fun fg : (X → ℝ) × (X → ℝ) ↦ gammaRatio fg.1 fg.2 p q) hfg_mem

/-- On singleton hypothesis sets `{p}, {q}` with `p, q ∈ Δ(X)`,
`advGamma {p} {q} = gammaHC p q`. -/
theorem advGamma_singleton_eq_gammaHC {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    advGamma {p} {q} = gammaHC p q := by
  simp only [advGamma_def, gammaObj_singleton, iSup_gammaRatio_eq_gammaHC hp hq]

/-- On singleton hypothesis sets `{p}, {q}` with `p, q ∈ Δ(X)`,
`advC {p} {q} = gammaHC p q`. -/
theorem advC_singleton_eq_gammaHC {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    advC {p} {q} = gammaHC p q := by
  simp only [advC_def, cObj_singleton, iSup_gammaRatio_eq_gammaHC hp hq]

/-- Weak minimax inequality: `advGamma P0 P1 ≤ gammaBar P0 P1` for any subsets
`P₀, P₁ ⊆ Δ(X)`. -/
theorem advGamma_le_gammaBar {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    advGamma P0 P1 ≤ gammaBar P0 P1 := by
  refine iSup₂_le fun fg hfg ↦ le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
  exact ((biInf_le _ hp).trans (biInf_le _ hq)).trans
    (gammaRatio_le_gammaHC (hP0 hp).nonneg (hP1 hq).nonneg hfg)

/-- Variational minimax characterization of `gammaBar`: for `P₀, P₁ ⊆ Δ(X)`,
`gammaBar P0 P1 = ⨅ p ∈ P0, ⨅ q ∈ P1, ⨆ fg ∈ validWeightPairs X, gammaRatio fg.1 fg.2 p q`. -/
theorem gammaBar_eq_iInf_iSup_gammaRatio {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    gammaBar P0 P1 =
      ⨅ p ∈ P0, ⨅ q ∈ P1, ⨆ fg ∈ validWeightPairs X, gammaRatio fg.1 fg.2 p q := by
  rw [gammaBar_def]
  exact iInf_congr fun p ↦ iInf_congr fun hp ↦ iInf_congr fun q ↦ iInf_congr fun hq ↦
    (iSup_gammaRatio_eq_gammaHC (hP0 hp) (hP1 hq)).symm

end Papers.arxiv_2605_12063

end
