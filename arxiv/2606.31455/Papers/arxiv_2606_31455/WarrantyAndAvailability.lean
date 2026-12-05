module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Papers.arxiv_2606_31455.Distributions
public import Papers.arxiv_2606_31455.Renewal

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Measure

/-!
# Two-Attribute Non-Renewing Warranties and Alternating Renewal Availability (`arXiv:2606.31455`)

Formalizes Section 6.2 (`\label{subsec:warranty}`) and Section 6.3 (`\label{subsec:alt-renewal}`)
of Leonidas Kordalis and Samis Trevezas, *"Discrete time-multidimensional renewal theory and
applications"* (`arXiv:2606.31455`, `main.tex`, lines 2090--2389).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `regionClaimsENNReal`, `regionExpectedClaims`, `warrantyCost`: claim count
  $N_{\mathcal{R}} = \sum_{n \ge 1} \mathbf{1}_{\{S_n \in \mathcal{R}\}}$, expected claims
  $M_{\mathcal{R}} = \mathbb{E}[N_{\mathcal{R}}]$, and proportional warranty cost
  $C_{\mathcal{R}} = c\,M_{\mathcal{R}}$ (`\label{subsec:warranty}`).
- `policyARegion`, `regionClaimsENNReal_policyA`, `regionExpectedClaims_policyA`,
  `warrantyCost_policyA`: rectangular warranty Policy A (`\label{subsec:warranty}`).
- `policyBRegion`, `regionClaimsENNReal_policyB_eq_max`, `regionClaimsENNReal_policyB_add`,
  `regionExpectedClaims_policyB`, `warrantyCost_policyB`: union-of-strips warranty Policy B
  via marginal counting processes and inclusion--exclusion (`\label{subsec:warranty}`).
- `policyCRegion`, `policyARegion_inter_eq`, `regionClaimsENNReal_policyC_eq_max`,
  `regionClaimsENNReal_policyC_add`, `regionExpectedClaims_policyC`, `warrantyCost_policyC`:
  two-rectangle L-shaped warranty Policy C (`\label{subsec:warranty}`).
- `monotone_renewalFunc`, `one_sub_mul_convInv_one_sub`, `warrantyBDWPMF_apply_zero_lt_one`,
  `measureReal_pos_coord_warrantyBDW`, `regionExpectedClaims_policyA_warrantyBDW`,
  `regionExpectedClaims_policyB_warrantyBDW`, `regionExpectedClaims_policyC_warrantyBDW`:
  computational validation checks (multiply-back residual and coordinatewise monotonicity of $M$)
  and concrete instantiation on `warrantyBDWPMF` (`\label{subsec:warranty}`).
- `cycleDur`, `operationalEvent`, `pairwise_disjoint_operationalEvent`, `pointAvailability`,
  `hasSum_pointAvailability`, `pointAvailability_eq_finset_sum_of_zero`, `upSurvivalSeq`,
  `pmfSeq_cycleDur_eq_mul`, `pointAvailability_eq_renewalEq`, `pointAvailability_eq_convInv_mul`,
  `pointAvailability_eq_convInv_mul_of_indep`: bivariate discrete alternating renewal availability
  $A(k)$, renewal equation $A = S_U + f_C * A$, and explicit convolutional solution
  $A = (e_0 - f_C)^{(-1)} * S_U$ (`\label{subsec:alt-renewal}`, `\eqref{eq:availability-def}`,
  `\eqref{eq:SU-def}`, `\eqref{eq:availability-renewal-eq}`, `\eqref{eq:availability-solution}`).
- `canonicalAltRenewalMeasure`, `pointAvailability_altRenewalBDW`: canonical infinite-product
  realization and concrete instantiation on `altRenewalUpBDWPMF` and `altRenewalDownBDWPMF`
  (`\label{subsec:alt-renewal}`).

## Source correspondence

- `\label{subsec:warranty}` (general claim count & cost, L2097--2123): `regionClaimsENNReal`,
  `regionExpectedClaims`, `regionExpectedClaims_eq_tsum`, `warrantyCost`.
- `\label{subsec:warranty}` (Policy A, L2131--2142): `policyARegion`,
  `regionClaimsENNReal_policyA`, `regionExpectedClaims_policyA`,
  `regionExpectedClaims_policyA_eq_convInv`, `warrantyCost_policyA`.
- `\label{subsec:warranty}` (Policy B, L2161--2194): `policyBRegion`,
  `regionClaimsENNReal_policyB_eq_max`, `regionClaimsENNReal_policyB_add`,
  `regionExpectedClaims_policyB`, `warrantyCost_policyB`.
- `\label{subsec:warranty}` (Policy C, L2214--2243): `policyCRegion`, `policyARegion_inter_eq`,
  `regionClaimsENNReal_policyC_eq_max`, `regionClaimsENNReal_policyC_add`,
  `regionExpectedClaims_policyC`, `warrantyCost_policyC`.
- `\label{subsec:warranty}` (computational validation & BDW model, L2124--2130, L2266--2270):
  `monotone_renewalFunc`, `one_sub_mul_convInv_one_sub`, `warrantyBDWPMF_apply_zero_lt_one`,
  `measureReal_pos_coord_warrantyBDW`, `one_sub_mul_convInv_warrantyBDW`,
  `monotone_renewalFunc_warrantyBDW`, `regionExpectedClaims_policyA_warrantyBDW`,
  `regionExpectedClaims_policyB_warrantyBDW`, `regionExpectedClaims_policyC_warrantyBDW`.
- `\label{subsec:alt-renewal}`, `\eqref{eq:availability-def}`, `\eqref{eq:SU-def}`,
  `\eqref{eq:availability-renewal-eq}`, `\eqref{eq:availability-solution}` (L2272--2389):
  `cycleDur`, `operationalEvent`, `pairwise_disjoint_operationalEvent`, `pointAvailability`,
  `hasSum_pointAvailability`, `pointAvailability_eq_finset_sum_of_zero`, `upSurvivalSeq`,
  `pmfSeq_cycleDur_eq_mul`, `pointAvailability_eq_renewalEq`, `pointAvailability_eq_convInv_mul`,
  `pointAvailability_eq_convInv_mul_of_indep`, `canonicalAltRenewalMeasure`,
  `pointAvailability_altRenewalBDW`.

-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section WarrantyGeneral

/-- Extended-valued covered claim count
$N_{\mathcal{R}}(\omega) = \sum_{n \ge 1} \mathbf{1}_{\{S_n(\omega) \in \mathcal{R}\}}$ for a
warranty coverage region $\mathcal{R} \subseteq \mathbb{N}^2$ (`\label{subsec:warranty}`). -/
noncomputable def regionClaimsENNReal {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (R : Set (Fin 2 → ℕ)) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, R.indicator (fun _ ↦ 1) (renewalEpoch X (n + 1) ω)

/-- Definitional formula for `regionClaimsENNReal`. -/
theorem regionClaimsENNReal_def {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (R : Set (Fin 2 → ℕ)) (ω : Ω) :
    regionClaimsENNReal X R ω =
      ∑' n : ℕ, R.indicator (fun _ ↦ 1) (renewalEpoch X (n + 1) ω) := (rfl)

/-- If-then-else expansion of `regionClaimsENNReal` for decidable coverage regions. -/
theorem regionClaimsENNReal_eq_tsum_ite {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (R : Set (Fin 2 → ℕ)) [DecidablePred (· ∈ R)] (ω : Ω) :
    regionClaimsENNReal X R ω = ∑' n : ℕ, if renewalEpoch X (n + 1) ω ∈ R then 1 else 0 := by
  simp only [regionClaimsENNReal_def, Set.indicator_apply]

/-- Measurability of `regionClaimsENNReal X R` when each increment `X n` is measurable. -/
@[fun_prop]
theorem measurable_regionClaimsENNReal {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin 2 → ℕ} (hX : ∀ n, Measurable (X n)) (R : Set (Fin 2 → ℕ)) :
    Measurable (regionClaimsENNReal X R) := by
  have hf : regionClaimsENNReal X R =
      fun ω ↦ ∑' n : ℕ, R.indicator (fun _ ↦ (1 : ℝ≥0∞)) (renewalEpoch X (n + 1) ω) :=
    funext (regionClaimsENNReal_def X R)
  rw [hf]
  exact Measurable.tsum fun n ↦
    (measurable_of_countable (R.indicator fun _ ↦ (1 : ℝ≥0∞))).comp
      (measurable_renewalEpoch hX (n + 1))

/-- Almost-everywhere measurability of `regionClaimsENNReal X R`. -/
@[fun_prop]
theorem aemeasurable_regionClaimsENNReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (R : Set (Fin 2 → ℕ)) :
    AEMeasurable (regionClaimsENNReal X R) P := by
  refine (measurable_regionClaimsENNReal (fun n ↦ (hX n).measurable_mk) R).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun n ↦ (hX n).ae_eq_mk.symm] with ω hω
  simp only [regionClaimsENNReal_def]
  refine tsum_congr fun n ↦ ?_
  have heq : renewalEpoch (fun m ↦ (hX m).mk (X m)) (n + 1) ω = renewalEpoch X (n + 1) ω := by
    simp only [renewalEpoch_def]; exact Finset.sum_congr rfl fun i _ ↦ hω i
  rw [heq]

/-- Tonelli identity $\mathbb{E}[N_{\mathcal{R}}] = \sum_{n \ge 1} \mathbb{P}(S_n \in \mathcal{R})$
in `ℝ≥0∞` (`\label{subsec:warranty}`). -/
theorem lintegral_regionClaimsENNReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → Fin 2 → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (R : Set (Fin 2 → ℕ)) :
    ∫⁻ ω, regionClaimsENNReal X R ω ∂P =
      ∑' n : ℕ, P {ω | renewalEpoch X (n + 1) ω ∈ R} := by
  have hnull : ∀ n : ℕ, NullMeasurableSet {ω | renewalEpoch X (n + 1) ω ∈ R} P := fun n ↦
    (aemeasurable_renewalEpoch hX (n + 1)).nullMeasurableSet_preimage .of_discrete
  have hterm : ∀ n, (fun ω ↦ R.indicator (fun _ ↦ (1 : ℝ≥0∞)) (renewalEpoch X (n + 1) ω)) =
      ({ω | renewalEpoch X (n + 1) ω ∈ R}).indicator (fun _ ↦ 1) := fun n ↦ by
    ext ω
    by_cases h : renewalEpoch X (n + 1) ω ∈ R <;> simp [h]
  simp only [regionClaimsENNReal_def]
  simp_rw [fun n ω ↦ congr_fun (hterm n) ω]
  rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hnull n)]
  exact tsum_congr fun n ↦ by rw [lintegral_indicator_const₀ (hnull n), one_mul]

/-- Expected number of covered warranty claims
$M_{\mathcal{R}} = \mathbb{E}[N_{\mathcal{R}}]$ (`\label{subsec:warranty}`). -/
noncomputable def regionExpectedClaims {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℕ) (R : Set (Fin 2 → ℕ)) : ℝ :=
  (∫⁻ ω, regionClaimsENNReal X R ω ∂P).toReal

/-- Definitional formula for `regionExpectedClaims`. -/
theorem regionExpectedClaims_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℕ) (R : Set (Fin 2 → ℕ)) :
    regionExpectedClaims P X R = (∫⁻ ω, regionClaimsENNReal X R ω ∂P).toReal := (rfl)

/-- Nonnegativity of `regionExpectedClaims`. -/
theorem regionExpectedClaims_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℕ) (R : Set (Fin 2 → ℕ)) :
    0 ≤ regionExpectedClaims P X R := ENNReal.toReal_nonneg

/-- Summability and series representation of `regionExpectedClaims` when the expected claim count
is finite (`\label{subsec:warranty}`). -/
theorem hasSum_regionExpectedClaims {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → Fin 2 → ℕ} (hX : ∀ n, AEMeasurable (X n) P)
    {R : Set (Fin 2 → ℕ)} (hfin : ∫⁻ ω, regionClaimsENNReal X R ω ∂P ≠ ⊤) :
    HasSum (fun n : ℕ ↦ P.real {ω | renewalEpoch X (n + 1) ω ∈ R})
      (regionExpectedClaims P X R) := by
  have hlin := lintegral_regionClaimsENNReal P hX R
  have hsum_ne_top : (∑' n : ℕ, P {ω | renewalEpoch X (n + 1) ω ∈ R}) ≠ ⊤ := hlin ▸ hfin
  have hs : Summable fun n : ℕ ↦ P.real {ω | renewalEpoch X (n + 1) ω ∈ R} := by
    simpa [measureReal_def] using ENNReal.summable_toReal hsum_ne_top
  have hval : ∑' n : ℕ, P.real {ω | renewalEpoch X (n + 1) ω ∈ R} =
      regionExpectedClaims P X R := by
    simp only [measureReal_def, regionExpectedClaims_def, hlin]
    exact (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P _).symm
  exact hval ▸ hs.hasSum

/-- Series formula $M_{\mathcal{R}} = \sum_{n \ge 1} \mathbb{P}(S_n \in \mathcal{R})$ when
$\mathbb{E}[N_{\mathcal{R}}] < \infty$ (`\label{subsec:warranty}`). -/
theorem regionExpectedClaims_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → Fin 2 → ℕ} (hX : ∀ n, AEMeasurable (X n) P)
    {R : Set (Fin 2 → ℕ)} (hfin : ∫⁻ ω, regionClaimsENNReal X R ω ∂P ≠ ⊤) :
    regionExpectedClaims P X R = ∑' n : ℕ, P.real {ω | renewalEpoch X (n + 1) ω ∈ R} :=
  (hasSum_regionExpectedClaims hX hfin).tsum_eq.symm

/-- Expected proportional warranty cost $C_{\mathcal{R}} = c\,M_{\mathcal{R}}$ for per-claim cost
$c$ (`\label{subsec:warranty}`). -/
def warrantyCost (c M_R : ℝ) : ℝ := c * M_R

/-- Definitional formula for `warrantyCost`. -/
theorem warrantyCost_def (c M_R : ℝ) : warrantyCost c M_R = c * M_R := (rfl)

/-- Nonnegativity of `warrantyCost` for nonnegative per-claim cost and expected claim count. -/
theorem warrantyCost_nonneg {c M_R : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M_R) :
    0 ≤ warrantyCost c M_R := mul_nonneg hc hM

private lemma measure_lt_one_of_measureReal_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (h : P.real s < 1) : P s < 1 := by
  refine lt_of_le_of_ne prob_le_one fun heq ↦ ?_
  rw [measureReal_def, heq, ENNReal.toReal_one] at h
  exact lt_irrefl _ h

private lemma measure_zero_lt_one_of_pmfSeq_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {Y : Ω → Fin d → ℕ}
    (h : pmfSeq P Y 0 < 1) : P {ω | Y ω = 0} < 1 :=
  measure_lt_one_of_measureReal_lt_one (by simpa [pmfSeq_apply] using h)

private lemma tsum_ite_of_antitone_eq_top {p : ℕ → Prop} [DecidablePred p] (hall : ∀ n, p n) :
    (∑' n : ℕ, if p n then (1 : ℝ≥0∞) else 0) = ⊤ := by
  simp_rw [ite_eq_left (hall _)]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

private lemma tsum_ite_of_antitone_eq_find {p : ℕ → Prop} [DecidablePred p]
    (hant : ∀ ⦃m n : ℕ⦄, m ≤ n → p n → p m) (hex : ∃ n, ¬ p n) :
    (∑' n : ℕ, if p n then (1 : ℝ≥0∞) else 0) = (Nat.find hex : ℝ≥0∞) := by
  let m := Nat.find hex
  have hm_not : ¬ p m := Nat.find_spec hex
  rw [tsum_eq_sum (s := Finset.range m) fun n hn ↦ ite_eq_right fun hpn ↦ hm_not ?_]
  · calc ∑ n ∈ Finset.range m, (if p n then (1 : ℝ≥0∞) else 0)
        = ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun n hn ↦
            ite_eq_left (not_not.mp (Nat.find_min hex (Finset.mem_range.mp hn)))
      _ = m := by simp
  · rw [Finset.mem_range, not_lt] at hn
    exact hant hn hpn

private lemma tsum_ite_or_eq_max {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∀ ⦃m n : ℕ⦄, m ≤ n → p n → p m) (hq : ∀ ⦃m n : ℕ⦄, m ≤ n → q n → q m) :
    (∑' n : ℕ, if p n ∨ q n then (1 : ℝ≥0∞) else 0) =
      max (∑' n : ℕ, if p n then 1 else 0) (∑' n : ℕ, if q n then 1 else 0) := by
  have hge : max (∑' n : ℕ, if p n then (1 : ℝ≥0∞) else 0)
      (∑' n : ℕ, if q n then 1 else 0) ≤ ∑' n : ℕ, if p n ∨ q n then 1 else 0 := by
    refine max_le (tsum_le_tsum fun n ↦ ?_) (tsum_le_tsum fun n ↦ ?_)
    · by_cases h : p n <;> simp [h]
    · by_cases h : q n <;> simp [h]
  refine le_antisymm ?_ hge
  by_cases hexP : ∃ n, ¬ p n
  · by_cases hexQ : ∃ n, ¬ q n
    · have hexPQ : ∃ n, ¬ (p n ∨ q n) := by
        obtain ⟨n₁, hn₁⟩ := hexP
        obtain ⟨n₂, hn₂⟩ := hexQ
        exact ⟨max n₁ n₂, fun hor ↦ hor.elim
          (fun h ↦ hn₁ (hp (le_max_left _ _) h)) (fun h ↦ hn₂ (hq (le_max_right _ _) h))⟩
      have hpq : ∀ ⦃m n : ℕ⦄, m ≤ n → p n ∨ q n → p m ∨ q m :=
        fun _ _ hmn hor ↦ hor.imp (hp hmn) (hq hmn)
      have hmax_cast : max (Nat.find hexP : ℝ≥0∞) (Nat.find hexQ : ℝ≥0∞) =
          ((max (Nat.find hexP) (Nat.find hexQ) : ℕ) : ℝ≥0∞) := by
        rcases le_total (Nat.find hexP) (Nat.find hexQ) with hle | hle
        · rw [max_eq_right hle, max_eq_right (Nat.cast_le.mpr hle)]
        · rw [max_eq_left hle, max_eq_left (Nat.cast_le.mpr hle)]
      rw [tsum_ite_of_antitone_eq_find hpq hexPQ, tsum_ite_of_antitone_eq_find hp hexP,
        tsum_ite_of_antitone_eq_find hq hexQ, hmax_cast, Nat.cast_le]
      refine Nat.find_min' hexPQ fun hor ↦ ?_
      rcases hor with h1 | h2
      · exact Nat.find_spec hexP (hp (le_max_left _ _) h1)
      · exact Nat.find_spec hexQ (hq (le_max_right _ _) h2)
    · push Not at hexQ
      rw [tsum_ite_of_antitone_eq_top hexQ, max_top_right]
      exact le_top
  · push Not at hexP
    rw [tsum_ite_of_antitone_eq_top hexP, max_top_left]
    exact le_top

private lemma tsum_ite_or_add_and (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    (∑' n : ℕ, if p n ∨ q n then (1 : ℝ≥0∞) else 0) +
      (∑' n : ℕ, if p n ∧ q n then 1 else 0) =
      (∑' n : ℕ, if p n then 1 else 0) + (∑' n : ℕ, if q n then 1 else 0) := by
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun n ↦ ?_
  by_cases hp : p n <;> by_cases hq : q n <;> simp [hp, hq]

private lemma lintegral_multiCountENNReal_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) :
    ∫⁻ ω, multiCountENNReal X k ω ∂P < ⊤ := by
  have heq : ∫⁻ ω, multiCountENNReal X k ω ∂P = ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P :=
    lintegral_congr_ae <| by
      filter_upwards [ae_natCast_multiCount hindep hid hzero] with ω hω
      exact (hω k).symm
  rw [heq]
  have hen : (fun ω ↦ ‖(multiCount X k ω : ℝ)‖ₑ) = fun ω ↦ (multiCount X k ω : ℝ≥0∞) := by
    ext ω; simp
  simpa [HasFiniteIntegral, hen] using (integrable_multiCount hindep hid hzero k).2

private lemma lintegral_multiCountENNReal_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) :
    (∫⁻ ω, multiCountENNReal X k ω ∂P).toReal = renewalFunc P X k := by
  have hXmeas : ∀ m, AEMeasurable (X m) P := fun m ↦ (hid m).aemeasurable_fst
  have heq : ∫⁻ ω, multiCountENNReal X k ω ∂P = ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P :=
    lintegral_congr_ae <| by
      filter_upwards [ae_natCast_multiCount hindep hid hzero] with ω hω
      exact (hω k).symm
  rw [heq, renewalFunc_apply]
  have hm : AEStronglyMeasurable (fun ω ↦ (multiCount X k ω : ℝ)) P :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hXmeas k)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hm]
  congr 1
  exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_natCast]

private lemma lintegral_coord_renewalCount_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hzero : P.real {ω | X 0 ω u = 0} < 1) (k : ℕ) :
    ∫⁻ ω, TauCeti.Probability.renewalCount (coordArr X u) (k : ℝ≥0) ω ∂P < ⊤ := by
  have := hindep.isProbabilityMeasure
  have hzu : P {ω | coordArr X u 0 ω = 0} < 1 := by
    simpa [coordArr_apply] using measure_lt_one_of_measureReal_lt_one hzero
  rw [TauCeti.Probability.lintegral_renewalCount (iIndepFun_coordArr hindep u)
    (identDistrib_coordArr hid u) (k : ℝ≥0)]
  have hprob : IsProbabilityMeasure (P.map (coordArr X u 0)) :=
    (Measure.isProbabilityMeasure_map_iff (identDistrib_coordArr hid u 0).aemeasurable_fst).mpr ‹_›
  refine Measure.renewalFunction_lt_top _ ?_ _
  rwa [Measure.map_apply_of_aemeasurable (identDistrib_coordArr hid u 0).aemeasurable_fst
    (measurableSet_singleton 0)]

/-- Integrability of the marginal count `marginalCount X u k` when $\mathbb{P}(X_0^{[u]} = 0) < 1$
(`\label{subsec:warranty}`). -/
theorem integrable_marginalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hzero : P.real {ω | X 0 ω u = 0} < 1) (k : ℕ) :
    Integrable (fun ω ↦ (marginalCount X u k ω : ℝ)) P := by
  have hm : AEMeasurable (marginalCount X u k) P := by
    simp only [funext (marginalCount_def X u k)]
    exact TauCeti.Probability.aemeasurable_renewalCountNat
      (fun n ↦ (identDistrib_coordArr hid u n).aemeasurable_fst) (k : ℝ≥0)
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hm).aestronglyMeasurable,
    ?_⟩
  have hlt : ∫⁻ ω, (marginalCount X u k ω : ℝ≥0∞) ∂P < ⊤ :=
    (lintegral_mono fun ω ↦ by
      rw [marginalCount_apply]
      exact TauCeti.Probability.natCast_renewalCountNat_le (coordArr X u) (k : ℝ≥0) ω).trans_lt
      (lintegral_coord_renewalCount_lt_top hindep hid hzero k)
  have hen : (fun ω ↦ ‖(marginalCount X u k ω : ℝ)‖ₑ) = fun ω ↦ (marginalCount X u k ω : ℝ≥0∞) := by
    ext ω; simp
  simpa [HasFiniteIntegral, hen] using hlt

private lemma lintegral_coord_renewalCount_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hzero : P.real {ω | X 0 ω u = 0} < 1) (k : ℕ) :
    (∫⁻ ω, TauCeti.Probability.renewalCount (coordArr X u) (k : ℝ≥0) ω ∂P).toReal =
      ∫ ω, (marginalCount X u k ω : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  have hzu : P {ω | coordArr X u 0 ω = 0} < 1 := by
    simpa [coordArr_apply] using measure_lt_one_of_measureReal_lt_one hzero
  have hae : ∀ᵐ ω ∂P,
      TauCeti.Probability.renewalCount (coordArr X u) (k : ℝ≥0) ω =
        (marginalCount X u k ω : ℝ≥0∞) := by
    filter_upwards [TauCeti.Probability.ae_natCast_renewalCountNat (iIndepFun_coordArr hindep u)
      (identDistrib_coordArr hid u) hzu] with ω hω
    rw [marginalCount_apply, hω (k : ℝ≥0)]
  rw [lintegral_congr_ae hae]
  have hm := (integrable_marginalCount hindep hid hzero k).1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hm]
  congr 1
  exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_natCast]

end WarrantyGeneral

section WarrantyPolicies

/-- Rectangular warranty coverage region
$\mathcal{R}_A(k_1, k_2) = \{0, \dots, k_1\} \times \{0, \dots, k_2\}$ under Policy A
(`\label{subsec:warranty}`). -/
def policyARegion (k₁ k₂ : ℕ) : Set (Fin 2 → ℕ) :=
  {x | x 0 ≤ k₁ ∧ x 1 ≤ k₂}

/-- Definitional formula for `policyARegion`. -/
theorem policyARegion_def (k₁ k₂ : ℕ) :
    policyARegion k₁ k₂ = {x | x 0 ≤ k₁ ∧ x 1 ≤ k₂} := (rfl)

@[simp]
theorem mem_policyARegion {k₁ k₂ : ℕ} {x : Fin 2 → ℕ} :
    x ∈ policyARegion k₁ k₂ ↔ x 0 ≤ k₁ ∧ x 1 ≤ k₂ := Iff.rfl

/-- Decidability of membership in `policyARegion`. -/
instance instDecidablePredMemPolicyARegion (k₁ k₂ : ℕ) :
    DecidablePred (· ∈ policyARegion k₁ k₂) :=
  fun x ↦ inferInstanceAs (Decidable (x 0 ≤ k₁ ∧ x 1 ≤ k₂))

private lemma mem_policyARegion_iff_le {k₁ k₂ : ℕ} {x : Fin 2 → ℕ} :
    x ∈ policyARegion k₁ k₂ ↔ x ≤ ![k₁, k₂] := by
  rw [mem_policyARegion, Pi.le_def, Fin.forall_fin_two]
  rfl

/-- Under Policy A, the covered claim count $N_{\mathcal{R}_A(k_1, k_2)}$ coincides pathwise with
the bivariate renewal counting process $N(k_1, k_2)$ (`\label{subsec:warranty}`, L2135). -/
theorem regionClaimsENNReal_policyA {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ) (k₁ k₂ : ℕ) (ω : Ω) :
    regionClaimsENNReal X (policyARegion k₁ k₂) ω = multiCountENNReal X ![k₁, k₂] ω := by
  rw [regionClaimsENNReal_eq_tsum_ite, multiCountENNReal_def]
  exact tsum_congr fun n ↦ if_congr mem_policyARegion_iff_le rfl rfl

/-- Under Policy A, expected covered claims satisfy $M_{\mathcal{R}_A(k_1, k_2)} = M(k_1, k_2)$
(`\label{subsec:warranty}`, L2135). -/
theorem regionExpectedClaims_policyA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1) (k₁ k₂ : ℕ) :
    regionExpectedClaims P X (policyARegion k₁ k₂) = renewalFunc P X ![k₁, k₂] := by
  have := hindep.isProbabilityMeasure
  have hz := measure_zero_lt_one_of_pmfSeq_zero_lt_one hzero
  rw [regionExpectedClaims_def]
  simp_rw [regionClaimsENNReal_policyA]
  exact lintegral_multiCountENNReal_toReal hindep hid hz ![k₁, k₂]

/-- Explicit convolutional representation
$M_{\mathcal{R}_A(k_1, k_2)} = ((e_0 - f)^{(-1)} * F)(k_1, k_2)$ under Policy A
(`\label{subsec:warranty}`, L2139). -/
theorem regionExpectedClaims_policyA_eq_convInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1) (k₁ k₂ : ℕ) :
    regionExpectedClaims P X (policyARegion k₁ k₂) =
      (convInv ((1 : MultiSeq 2) - pmfSeq P (X 0)) * cdfSeq P (X 0)) ![k₁, k₂] := by
  have := hindep.isProbabilityMeasure
  have hz := measure_zero_lt_one_of_pmfSeq_zero_lt_one hzero
  rw [regionExpectedClaims_policyA hindep hid hzero,
    renewalFunc_eq_convInv_mul_cdfSeq hindep hid hz]

/-- Expected warranty cost under Policy A: $C_A(k_1, k_2) = c\,M(k_1, k_2)$
(`\label{subsec:warranty}`, L2142). -/
theorem warrantyCost_policyA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1)
    (c : ℝ) (k₁ k₂ : ℕ) :
    warrantyCost c (regionExpectedClaims P X (policyARegion k₁ k₂)) =
      c * renewalFunc P X ![k₁, k₂] := by
  rw [warrantyCost_def, regionExpectedClaims_policyA hindep hid hzero]

/-- Coverage region
$\mathcal{R}_B(k_1, k_2) = (\{0, \dots, k_1\} \times \mathbb{N}) \cup
(\mathbb{N} \times \{0, \dots, k_2\})$ under Policy B (`\label{subsec:warranty}`, L2166--2169). -/
def policyBRegion (k₁ k₂ : ℕ) : Set (Fin 2 → ℕ) :=
  {x | x 0 ≤ k₁ ∨ x 1 ≤ k₂}

/-- Definitional formula for `policyBRegion`. -/
theorem policyBRegion_def (k₁ k₂ : ℕ) :
    policyBRegion k₁ k₂ = {x | x 0 ≤ k₁ ∨ x 1 ≤ k₂} := (rfl)

@[simp]
theorem mem_policyBRegion {k₁ k₂ : ℕ} {x : Fin 2 → ℕ} :
    x ∈ policyBRegion k₁ k₂ ↔ x 0 ≤ k₁ ∨ x 1 ≤ k₂ := Iff.rfl

/-- Decidability of membership in `policyBRegion`. -/
instance instDecidablePredMemPolicyBRegion (k₁ k₂ : ℕ) :
    DecidablePred (· ∈ policyBRegion k₁ k₂) :=
  fun x ↦ inferInstanceAs (Decidable (x 0 ≤ k₁ ∨ x 1 ≤ k₂))

/-- Pathwise maximum identity $N_B(k_1, k_2) = \max\{N^{[1]}(k_1), N^{[2]}(k_2)\}$ in `ℝ≥0∞`
under Policy B (`\label{subsec:warranty}`, L2178--2180). -/
theorem regionClaimsENNReal_policyB_eq_max {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (k₁ k₂ : ℕ) (ω : Ω) :
    regionClaimsENNReal X (policyBRegion k₁ k₂) ω =
      max (TauCeti.Probability.renewalCount (coordArr X 0) (k₁ : ℝ≥0) ω)
        (TauCeti.Probability.renewalCount (coordArr X 1) (k₂ : ℝ≥0) ω) := by
  rw [regionClaimsENNReal_eq_tsum_ite, TauCeti.Probability.renewalCount_def,
    TauCeti.Probability.renewalCount_def]
  simp only [mem_policyBRegion, arrival_coordArr, Nat.cast_le]
  exact tsum_ite_or_eq_max
    (fun m n hmn h ↦ (monotone_renewalEpoch X ω (Nat.succ_le_succ hmn) 0).trans h)
    (fun m n hmn h ↦ (monotone_renewalEpoch X ω (Nat.succ_le_succ hmn) 1).trans h)

/-- Pathwise inclusion--exclusion identity
$N_B(k_1, k_2) + N(k_1, k_2) = N^{[1]}(k_1) + N^{[2]}(k_2)$ in `ℝ≥0∞` under Policy B
(`\label{subsec:warranty}`, L2178--2182). -/
theorem regionClaimsENNReal_policyB_add {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (k₁ k₂ : ℕ) (ω : Ω) :
    regionClaimsENNReal X (policyBRegion k₁ k₂) ω + multiCountENNReal X ![k₁, k₂] ω =
      TauCeti.Probability.renewalCount (coordArr X 0) (k₁ : ℝ≥0) ω +
        TauCeti.Probability.renewalCount (coordArr X 1) (k₂ : ℝ≥0) ω := by
  rw [regionClaimsENNReal_eq_tsum_ite, multiCountENNReal_def, TauCeti.Probability.renewalCount_def,
    TauCeti.Probability.renewalCount_def]
  simp only [mem_policyBRegion, arrival_coordArr, Nat.cast_le]
  have hand : ∀ n : ℕ, (renewalEpoch X (n + 1) ω ≤ ![k₁, k₂]) ↔
      (renewalEpoch X (n + 1) ω 0 ≤ k₁ ∧ renewalEpoch X (n + 1) ω 1 ≤ k₂) :=
    fun n ↦ mem_policyARegion_iff_le.symm
  simp_rw [hand]
  exact tsum_ite_or_add_and _ _

/-- Expected covered claims under Policy B:
$M_B(k_1, k_2) = M^{[1]}(k_1) + M^{[2]}(k_2) - M(k_1, k_2)$
(`\label{subsec:warranty}`, L2188--2190). -/
theorem regionExpectedClaims_policyB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hz₀ : P.real {ω | X 0 ω 0 = 0} < 1) (hz₁ : P.real {ω | X 0 ω 1 = 0} < 1)
    (k₁ k₂ : ℕ) :
    regionExpectedClaims P X (policyBRegion k₁ k₂) =
      (∫ ω, (marginalCount X 0 k₁ ω : ℝ) ∂P) +
        (∫ ω, (marginalCount X 1 k₂ ω : ℝ) ∂P) - renewalFunc P X ![k₁, k₂] := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ n, AEMeasurable (X n) P := fun n ↦ (hid n).aemeasurable_fst
  have hz : P {ω | X 0 ω = 0} < 1 :=
    lt_of_le_of_lt (measure_mono fun ω hω ↦ congr_fun hω 0)
      (measure_lt_one_of_measureReal_lt_one hz₀)
  have hB_meas : AEMeasurable (regionClaimsENNReal X (policyBRegion k₁ k₂)) P :=
    aemeasurable_regionClaimsENNReal hXmeas _
  have h0_meas : AEMeasurable (TauCeti.Probability.renewalCount (coordArr X 0) (k₁ : ℝ≥0)) P := by
    have hmk : ∀ n, Measurable ((identDistrib_coordArr hid 0 n).aemeasurable_fst.mk
        (coordArr X 0 n)) := fun n ↦ (identDistrib_coordArr hid 0 n).aemeasurable_fst.measurable_mk
    refine (TauCeti.Probability.measurable_renewalCount hmk (k₁ : ℝ≥0)).aemeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr fun n ↦
      (identDistrib_coordArr hid 0 n).aemeasurable_fst.ae_eq_mk.symm] with ω hω
    simp only [TauCeti.Probability.renewalCount_def, TauCeti.Probability.arrival_def]
    exact tsum_congr fun n ↦ by rw [Finset.sum_congr rfl fun i _ ↦ hω i]
  have hlin : (∫⁻ ω, regionClaimsENNReal X (policyBRegion k₁ k₂) ω ∂P) +
      (∫⁻ ω, multiCountENNReal X ![k₁, k₂] ω ∂P) =
      (∫⁻ ω, TauCeti.Probability.renewalCount (coordArr X 0) (k₁ : ℝ≥0) ω ∂P) +
        (∫⁻ ω, TauCeti.Probability.renewalCount (coordArr X 1) (k₂ : ℝ≥0) ω ∂P) := by
    rw [← lintegral_add_left' hB_meas, ← lintegral_add_left' h0_meas]
    exact lintegral_congr fun ω ↦ regionClaimsENNReal_policyB_add X k₁ k₂ ω
  have h0_lt := lintegral_coord_renewalCount_lt_top hindep hid hz₀ k₁
  have h1_lt := lintegral_coord_renewalCount_lt_top hindep hid hz₁ k₂
  have hA_lt := lintegral_multiCountENNReal_lt_top hindep hid hz ![k₁, k₂]
  have hB_lt : ∫⁻ ω, regionClaimsENNReal X (policyBRegion k₁ k₂) ω ∂P < ⊤ :=
    lt_of_le_of_lt le_self_add (hlin ▸ ENNReal.add_lt_top.mpr ⟨h0_lt, h1_lt⟩)
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_add hB_lt.ne hA_lt.ne, ENNReal.toReal_add h0_lt.ne h1_lt.ne,
    lintegral_multiCountENNReal_toReal hindep hid hz ![k₁, k₂],
    lintegral_coord_renewalCount_toReal hindep hid hz₀ k₁,
    lintegral_coord_renewalCount_toReal hindep hid hz₁ k₂] at hreal
  rw [regionExpectedClaims_def]
  linarith

/-- Expected warranty cost under Policy B:
$C_B(k_1, k_2) = c\,(M^{[1]}(k_1) + M^{[2]}(k_2) - M(k_1, k_2))$
(`\label{subsec:warranty}`, L2192). -/
theorem warrantyCost_policyB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hz₀ : P.real {ω | X 0 ω 0 = 0} < 1) (hz₁ : P.real {ω | X 0 ω 1 = 0} < 1)
    (c : ℝ) (k₁ k₂ : ℕ) :
    warrantyCost c (regionExpectedClaims P X (policyBRegion k₁ k₂)) =
      c * ((∫ ω, (marginalCount X 0 k₁ ω : ℝ) ∂P) +
        (∫ ω, (marginalCount X 1 k₂ ω : ℝ) ∂P) - renewalFunc P X ![k₁, k₂]) := by
  rw [warrantyCost_def, regionExpectedClaims_policyB hindep hid hz₀ hz₁]

/-- Two-rectangle L-shaped warranty coverage region
$\mathcal{R}_C(k_1, k_2, \ell_1, \ell_2) =
\mathcal{R}_A(k_1, \ell_2) \cup \mathcal{R}_A(k_2, \ell_1)$ under Policy C
(`\label{subsec:warranty}`, L2218--2220). -/
def policyCRegion (k₁ k₂ ℓ₁ ℓ₂ : ℕ) : Set (Fin 2 → ℕ) :=
  policyARegion k₁ ℓ₂ ∪ policyARegion k₂ ℓ₁

/-- Definitional formula for `policyCRegion`. -/
theorem policyCRegion_def (k₁ k₂ ℓ₁ ℓ₂ : ℕ) :
    policyCRegion k₁ k₂ ℓ₁ ℓ₂ = policyARegion k₁ ℓ₂ ∪ policyARegion k₂ ℓ₁ := (rfl)

@[simp]
theorem mem_policyCRegion {k₁ k₂ ℓ₁ ℓ₂ : ℕ} {x : Fin 2 → ℕ} :
    x ∈ policyCRegion k₁ k₂ ℓ₁ ℓ₂ ↔
      (x 0 ≤ k₁ ∧ x 1 ≤ ℓ₂) ∨ (x 0 ≤ k₂ ∧ x 1 ≤ ℓ₁) := Iff.rfl

/-- Decidability of membership in `policyCRegion`. -/
instance instDecidablePredMemPolicyCRegion (k₁ k₂ ℓ₁ ℓ₂ : ℕ) :
    DecidablePred (· ∈ policyCRegion k₁ k₂ ℓ₁ ℓ₂) :=
  fun x ↦ inferInstanceAs (Decidable ((x 0 ≤ k₁ ∧ x 1 ≤ ℓ₂) ∨ (x 0 ≤ k₂ ∧ x 1 ≤ ℓ₁)))

/-- Intersection of the two Policy A rectangles equals $\mathcal{R}_A(k_1, \ell_1)$ whenever
$k_1 \le k_2$ and $\ell_1 \le \ell_2$ (`\label{subsec:warranty}`, L2224). -/
theorem policyARegion_inter_eq {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (hk : k₁ ≤ k₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    policyARegion k₁ ℓ₂ ∩ policyARegion k₂ ℓ₁ = policyARegion k₁ ℓ₁ := by
  ext x
  simp only [Set.mem_inter_iff, mem_policyARegion]
  omega

/-- Pathwise maximum identity $N_C = \max\{N(k_1, \ell_2), N(k_2, \ell_1)\}$ in `ℝ≥0∞` under
Policy C (`\label{subsec:warranty}`, L2227--2231). -/
theorem regionClaimsENNReal_policyC_eq_max {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    (k₁ k₂ ℓ₁ ℓ₂ : ℕ) (ω : Ω) :
    regionClaimsENNReal X (policyCRegion k₁ k₂ ℓ₁ ℓ₂) ω =
      max (multiCountENNReal X ![k₁, ℓ₂] ω) (multiCountENNReal X ![k₂, ℓ₁] ω) := by
  rw [regionClaimsENNReal_eq_tsum_ite, multiCountENNReal_def, multiCountENNReal_def]
  have hmem : ∀ n : ℕ, renewalEpoch X (n + 1) ω ∈ policyCRegion k₁ k₂ ℓ₁ ℓ₂ ↔
      renewalEpoch X (n + 1) ω ≤ ![k₁, ℓ₂] ∨ renewalEpoch X (n + 1) ω ≤ ![k₂, ℓ₁] := by
    intro n
    rw [policyCRegion_def, Set.mem_union, mem_policyARegion_iff_le, mem_policyARegion_iff_le]
  simp_rw [hmem]
  exact tsum_ite_or_eq_max
    (fun m n hmn h ↦ (monotone_renewalEpoch X ω (Nat.succ_le_succ hmn)).trans h)
    (fun m n hmn h ↦ (monotone_renewalEpoch X ω (Nat.succ_le_succ hmn)).trans h)

/-- Pathwise inclusion--exclusion identity
$N_C + N(k_1, \ell_1) = N(k_1, \ell_2) + N(k_2, \ell_1)$ in `ℝ≥0∞` for $k_1 \le k_2$ and
$\ell_1 \le \ell_2$ (`\label{subsec:warranty}`, L2227--2229). -/
theorem regionClaimsENNReal_policyC_add {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℕ)
    {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (hk : k₁ ≤ k₂) (hℓ : ℓ₁ ≤ ℓ₂) (ω : Ω) :
    regionClaimsENNReal X (policyCRegion k₁ k₂ ℓ₁ ℓ₂) ω + multiCountENNReal X ![k₁, ℓ₁] ω =
      multiCountENNReal X ![k₁, ℓ₂] ω + multiCountENNReal X ![k₂, ℓ₁] ω := by
  rw [regionClaimsENNReal_eq_tsum_ite, multiCountENNReal_def, multiCountENNReal_def,
    multiCountENNReal_def]
  have hor : ∀ n : ℕ, renewalEpoch X (n + 1) ω ∈ policyCRegion k₁ k₂ ℓ₁ ℓ₂ ↔
      renewalEpoch X (n + 1) ω ≤ ![k₁, ℓ₂] ∨ renewalEpoch X (n + 1) ω ≤ ![k₂, ℓ₁] := by
    intro n
    rw [policyCRegion_def, Set.mem_union, mem_policyARegion_iff_le, mem_policyARegion_iff_le]
  have hand : ∀ n : ℕ, renewalEpoch X (n + 1) ω ≤ ![k₁, ℓ₁] ↔
      renewalEpoch X (n + 1) ω ≤ ![k₁, ℓ₂] ∧ renewalEpoch X (n + 1) ω ≤ ![k₂, ℓ₁] := by
    intro n
    rw [← mem_policyARegion_iff_le, ← policyARegion_inter_eq hk hℓ, Set.mem_inter_iff,
      mem_policyARegion_iff_le, mem_policyARegion_iff_le]
  simp_rw [hor, hand]
  exact tsum_ite_or_add_and _ _

/-- Expected covered claims under Policy C:
$M_C = M(k_1, \ell_2) + M(k_2, \ell_1) - M(k_1, \ell_1)$ for $k_1 \le k_2$ and $\ell_1 \le \ell_2$
(`\label{subsec:warranty}`, L2237--2239). -/
theorem regionExpectedClaims_policyC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1)
    {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (hk : k₁ ≤ k₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    regionExpectedClaims P X (policyCRegion k₁ k₂ ℓ₁ ℓ₂) =
      renewalFunc P X ![k₁, ℓ₂] + renewalFunc P X ![k₂, ℓ₁] - renewalFunc P X ![k₁, ℓ₁] := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ n, AEMeasurable (X n) P := fun n ↦ (hid n).aemeasurable_fst
  have hz := measure_zero_lt_one_of_pmfSeq_zero_lt_one hzero
  have hC_meas : AEMeasurable (regionClaimsENNReal X (policyCRegion k₁ k₂ ℓ₁ ℓ₂)) P :=
    aemeasurable_regionClaimsENNReal hXmeas _
  have h12_meas : AEMeasurable (multiCountENNReal X ![k₁, ℓ₂]) P :=
    aemeasurable_multiCountENNReal hXmeas _
  have hlin : (∫⁻ ω, regionClaimsENNReal X (policyCRegion k₁ k₂ ℓ₁ ℓ₂) ω ∂P) +
      (∫⁻ ω, multiCountENNReal X ![k₁, ℓ₁] ω ∂P) =
      (∫⁻ ω, multiCountENNReal X ![k₁, ℓ₂] ω ∂P) +
        (∫⁻ ω, multiCountENNReal X ![k₂, ℓ₁] ω ∂P) := by
    rw [← lintegral_add_left' hC_meas, ← lintegral_add_left' h12_meas]
    exact lintegral_congr fun ω ↦ regionClaimsENNReal_policyC_add X hk hℓ ω
  have h12_lt := lintegral_multiCountENNReal_lt_top hindep hid hz ![k₁, ℓ₂]
  have h21_lt := lintegral_multiCountENNReal_lt_top hindep hid hz ![k₂, ℓ₁]
  have h11_lt := lintegral_multiCountENNReal_lt_top hindep hid hz ![k₁, ℓ₁]
  have hC_lt : ∫⁻ ω, regionClaimsENNReal X (policyCRegion k₁ k₂ ℓ₁ ℓ₂) ω ∂P < ⊤ :=
    lt_of_le_of_lt le_self_add (hlin ▸ ENNReal.add_lt_top.mpr ⟨h12_lt, h21_lt⟩)
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_add hC_lt.ne h11_lt.ne, ENNReal.toReal_add h12_lt.ne h21_lt.ne,
    lintegral_multiCountENNReal_toReal hindep hid hz ![k₁, ℓ₁],
    lintegral_multiCountENNReal_toReal hindep hid hz ![k₁, ℓ₂],
    lintegral_multiCountENNReal_toReal hindep hid hz ![k₂, ℓ₁]] at hreal
  rw [regionExpectedClaims_def]
  linarith

/-- Expected warranty cost under Policy C:
$C_C = c\,(M(k_1, \ell_2) + M(k_2, \ell_1) - M(k_1, \ell_1))$ (`\label{subsec:warranty}`, L2241). -/
theorem warrantyCost_policyC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1)
    {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (hk : k₁ ≤ k₂) (hℓ : ℓ₁ ≤ ℓ₂) (c : ℝ) :
    warrantyCost c (regionExpectedClaims P X (policyCRegion k₁ k₂ ℓ₁ ℓ₂)) =
      c * (renewalFunc P X ![k₁, ℓ₂] + renewalFunc P X ![k₂, ℓ₁] -
        renewalFunc P X ![k₁, ℓ₁]) := by
  rw [warrantyCost_def, regionExpectedClaims_policyC hindep hid hzero hk hℓ]

end WarrantyPolicies

section WarrantyValidationAndBDW

/-- Coordinatewise monotonicity of the multi-time renewal function $M$ (`\label{subsec:warranty}`,
L2268--2270). -/
theorem monotone_renewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : pmfSeq P (X 0) 0 < 1) :
    Monotone (renewalFunc P X) := by
  have := hindep.isProbabilityMeasure
  have hz := measure_zero_lt_one_of_pmfSeq_zero_lt_one hzero
  intro k k' hkk'
  rw [renewalFunc_apply, renewalFunc_apply]
  refine integral_mono_ae (integrable_multiCount hindep hid hz k)
    (integrable_multiCount hindep hid hz k') ?_
  filter_upwards [ae_exists_not_renewalEpoch_le hindep hid hz] with ω hω
  exact Nat.cast_le.mpr (monotone_multiCount hω hkk')

/-- Exact multiply-back identity $(e_0 - f) * (e_0 - f)^{(-1)} = e_0$ whenever $f(0_d) < 1$
(`\eqref{eq:inverse-check-residual}`, `\label{subsec:warranty}`, L2267--2268). -/
theorem one_sub_mul_convInv_one_sub {d : ℕ} {f : MultiSeq d} (hf : f 0 < 1) :
    (1 - f) * convInv (1 - f) = 1 :=
  mul_convInv (by simp [sub_ne_zero.mpr hf.ne.symm])

private lemma fin2_zero_eq_vec : (0 : Fin 2 → ℕ) = ![0, 0] := by
  ext i; fin_cases i <;> rfl

private lemma warrantyBDWPMF_apply_eq (k : Fin 2 → ℕ) :
    warrantyBDWPMF k = ENNReal.ofReal (bdwPMFCandidate 0.2 0.3 1 2 0.7 k) := (rfl)

private lemma bdwPMFCandidate_def_local (q₁ q₂ beta₁ beta₂ theta : ℝ) (k : Fin 2 → ℕ) :
    bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k =
      bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0) (k 1) -
        bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0 + 1) (k 1) -
        bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0) (k 1 + 1) +
        bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0 + 1) (k 1 + 1) := (rfl)

/-- Exact zero-vector mass $(f(0, 0) = 0.542 < 1)$ of the warranty bivariate discrete Weibull
distribution `warrantyBDWPMF` (`\label{subsec:warranty}`, L2129). -/
theorem warrantyBDWPMF_apply_zero_lt_one : warrantyBDWPMF 0 < 1 := by
  rw [fin2_zero_eq_vec, warrantyBDWPMF_apply_eq,
    bdwPMFCandidate_zero_zero 0.2 0.3 (by norm_num) (by norm_num) 0.7]
  have hval : (1 - 0.2 - 0.3 + 0.2 * 0.3 * 0.7 : ℝ) = 0.542 := by norm_num
  rw [hval, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Each coordinate of `warrantyBDWPMF` assigns strictly positive probability mass to $\{X^{[i]} >
0\}$ (`\label{subsec:warranty}`). -/
theorem measureReal_pos_coord_warrantyBDW (i : Fin 2) :
    0 < (canonicalRenewalMeasure warrantyBDWPMF).real {ω | 0 < ω 0 i} := by
  have hcand11 : 0 < bdwPMFCandidate 0.2 0.3 1 2 0.7 ![1, 1] := by
    rw [bdwPMFCandidate_def_local, bdwSurvival_def, bdwSurvival_def, bdwSurvival_def,
      bdwSurvival_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hsing : (canonicalRenewalMeasure warrantyBDWPMF).real {ω | ω 0 = ![1, 1]} =
      bdwPMFCandidate 0.2 0.3 1 2 0.7 ![1, 1] := by
    have hmap := pmfSeq_canonicalRenewal warrantyBDWPMF
    have happ := congrArg (fun g : MultiSeq 2 ↦ g ![1, 1]) hmap
    simpa [pmfSeq_apply, pmfToMultiSeq_apply, warrantyBDWPMF_apply_eq,
      ENNReal.toReal_ofReal hcand11.le] using happ
  have hsub : {ω : ℕ → Fin 2 → ℕ | ω 0 = ![1, 1]} ⊆ {ω | 0 < ω 0 i} := fun ω hω ↦ by
    change 0 < ω 0 i
    rw [hω]
    fin_cases i <;> simp
  exact hcand11.trans_le (hsing ▸ measureReal_mono hsub)

/-- Each coordinate of `warrantyBDWPMF` satisfies $\mathbb{P}(X^{[i]} = 0) < 1$
(`\label{subsec:warranty}`). -/
theorem measureReal_zero_coord_lt_one_warrantyBDW (i : Fin 2) :
    (canonicalRenewalMeasure warrantyBDWPMF).real {ω | ω 0 i = 0} < 1 := by
  have hcompl : ({ω : ℕ → Fin 2 → ℕ | ω 0 i = 0} : Set _) = {ω | 0 < ω 0 i}ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  have hm : MeasurableSet {ω : ℕ → Fin 2 → ℕ | 0 < ω 0 i} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_pi_apply (0 : ℕ)))
  rw [hcompl, probReal_compl_eq_one_sub hm]
  linarith [measureReal_pos_coord_warrantyBDW i]

/-- Multiply-back validation check $(e_0 - f) * (e_0 - f)^{(-1)} = e_0$ instantiated on
`warrantyBDWPMF` (`\label{subsec:warranty}`, L2267--2268). -/
theorem one_sub_mul_convInv_warrantyBDW :
    (1 - pmfToMultiSeq warrantyBDWPMF) * convInv (1 - pmfToMultiSeq warrantyBDWPMF) = 1 :=
  one_sub_mul_convInv_one_sub
    ((pmfToMultiSeq_zero_lt_one_iff warrantyBDWPMF).mpr warrantyBDWPMF_apply_zero_lt_one)

/-- Coordinatewise monotonicity of the bivariate renewal function instantiated on `warrantyBDWPMF`
(`\label{subsec:warranty}`, L2268--2270). -/
theorem monotone_renewalFunc_warrantyBDW :
    Monotone (renewalFunc (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n)) := by
  refine monotone_renewalFunc (iIndepFun_canonicalRenewal warrantyBDWPMF)
    (identDistrib_canonicalRenewal warrantyBDWPMF) ?_
  rw [pmfSeq_canonicalRenewal, pmfToMultiSeq_zero_lt_one_iff]
  exact warrantyBDWPMF_apply_zero_lt_one

/-- Policy A expected claims and explicit convolutional formula instantiated on `warrantyBDWPMF`
(`\label{subsec:warranty}`, Table `\label{tab:warrantyA}`). -/
theorem regionExpectedClaims_policyA_warrantyBDW (k₁ k₂ : ℕ) :
    regionExpectedClaims (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n)
        (policyARegion k₁ k₂) =
      (convInv ((1 : MultiSeq 2) - pmfToMultiSeq warrantyBDWPMF) *
        pmfCDF warrantyBDWPMF) ![k₁, k₂] := by
  have hz : pmfSeq (canonicalRenewalMeasure warrantyBDWPMF) (fun ω ↦ ω 0) 0 < 1 := by
    rw [pmfSeq_canonicalRenewal, pmfToMultiSeq_zero_lt_one_iff]
    exact warrantyBDWPMF_apply_zero_lt_one
  rw [regionExpectedClaims_policyA_eq_convInv (iIndepFun_canonicalRenewal warrantyBDWPMF)
    (identDistrib_canonicalRenewal warrantyBDWPMF) hz,
    pmfSeq_canonicalRenewal, cdfSeq_canonicalRenewal]

/-- Policy B expected claims instantiated on `warrantyBDWPMF`
(`\label{subsec:warranty}`, Table `\label{tab:warrantyB}`). -/
theorem regionExpectedClaims_policyB_warrantyBDW (k₁ k₂ : ℕ) :
    regionExpectedClaims (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n)
        (policyBRegion k₁ k₂) =
      (∫ ω, (marginalCount (fun n ω ↦ ω n) 0 k₁ ω : ℝ) ∂canonicalRenewalMeasure warrantyBDWPMF) +
        (∫ ω, (marginalCount (fun n ω ↦ ω n) 1 k₂ ω : ℝ) ∂canonicalRenewalMeasure warrantyBDWPMF) -
        renewalFunc (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n) ![k₁, k₂] :=
  regionExpectedClaims_policyB (iIndepFun_canonicalRenewal warrantyBDWPMF)
    (identDistrib_canonicalRenewal warrantyBDWPMF)
    (measureReal_zero_coord_lt_one_warrantyBDW 0)
    (measureReal_zero_coord_lt_one_warrantyBDW 1) k₁ k₂

/-- Policy C expected claims instantiated on `warrantyBDWPMF`
(`\label{subsec:warranty}`, Table `\label{tab:warrantyC}`). -/
theorem regionExpectedClaims_policyC_warrantyBDW {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    regionExpectedClaims (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n)
        (policyCRegion k₁ k₂ ℓ₁ ℓ₂) =
      renewalFunc (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n) ![k₁, ℓ₂] +
        renewalFunc (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n) ![k₂, ℓ₁] -
        renewalFunc (canonicalRenewalMeasure warrantyBDWPMF) (fun n ω ↦ ω n) ![k₁, ℓ₁] := by
  have hz : pmfSeq (canonicalRenewalMeasure warrantyBDWPMF) (fun ω ↦ ω 0) 0 < 1 := by
    rw [pmfSeq_canonicalRenewal, pmfToMultiSeq_zero_lt_one_iff]
    exact warrantyBDWPMF_apply_zero_lt_one
  exact regionExpectedClaims_policyC (iIndepFun_canonicalRenewal warrantyBDWPMF)
    (identDistrib_canonicalRenewal warrantyBDWPMF) hz hk hℓ

end WarrantyValidationAndBDW

section AlternatingRenewal

/-- Completed cycle duration sequence $C_n(\omega) = U_n(\omega) + D_n(\omega)$ on $\mathbb{N}^2$
(using 0-based cycle index $n \ge 0$, `\label{subsec:alt-renewal}`, L2287). -/
def cycleDur {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) : ℕ → Ω → Fin 2 → ℕ :=
  fun n ω ↦ U n ω + D n ω

/-- Definitional formula for `cycleDur`. -/
theorem cycleDur_def {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) :
    cycleDur U D = fun n ω ↦ U n ω + D n ω := (rfl)

@[simp]
theorem cycleDur_apply {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) (n : ℕ) (ω : Ω) :
    cycleDur U D n ω = U n ω + D n ω := (rfl)

/-- Measurability of `cycleDur U D n`. -/
@[fun_prop]
theorem measurable_cycleDur {Ω : Type*} [MeasurableSpace Ω]
    {U D : ℕ → Ω → Fin 2 → ℕ} (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (n : ℕ) : Measurable (cycleDur U D n) :=
  (measurable_of_countable fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ p.1 + p.2).comp
    ((hU n).prodMk (hD n))

/-- Identical distribution of cycle durations induced by identical distribution of $(U_n, D_n)$. -/
theorem identDistrib_cycleDur {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℕ}
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P) (n : ℕ) :
    IdentDistrib (cycleDur U D n) (cycleDur U D 0) P P :=
  (hid n).comp (measurable_of_countable fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ p.1 + p.2)

/-- Event $\{S_n \le_2 k <_2 S_n + U_n\}$ that the system is operational at bivariate exposure $k$
during cycle $n$ (`\label{subsec:alt-renewal}`, L2302; `U n` corresponds to the $(n+1)$-th cycle
up-time in 1-based paper indexing). -/
def operationalEvent {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) (n : ℕ) : Set Ω :=
  {ω | renewalEpoch (cycleDur U D) n ω ≤ k ∧
    ∀ i : Fin 2, k i < renewalEpoch (cycleDur U D) n ω i + U n ω i}

/-- Definitional formula for `operationalEvent`. -/
theorem operationalEvent_def {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) (n : ℕ) :
    operationalEvent U D k n =
      {ω | renewalEpoch (cycleDur U D) n ω ≤ k ∧
        ∀ i : Fin 2, k i < renewalEpoch (cycleDur U D) n ω i + U n ω i} := (rfl)

@[simp]
theorem mem_operationalEvent {Ω : Type*} {U D : ℕ → Ω → Fin 2 → ℕ} {k : Fin 2 → ℕ} {n : ℕ}
    {ω : Ω} :
    ω ∈ operationalEvent U D k n ↔
      renewalEpoch (cycleDur U D) n ω ≤ k ∧
        ∀ i : Fin 2, k i < renewalEpoch (cycleDur U D) n ω i + U n ω i := Iff.rfl

@[simp]
theorem operationalEvent_zero {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    operationalEvent U D k 0 = {ω | ∀ i : Fin 2, k i < U 0 ω i} := by
  have h0 : (0 : Fin 2 → ℕ) ≤ k := fun _ ↦ Nat.zero_le _
  ext ω
  simp [mem_operationalEvent, h0]

/-- Measurability of `operationalEvent U D k n`. -/
theorem measurableSet_operationalEvent {Ω : Type*} [MeasurableSpace Ω]
    {U D : ℕ → Ω → Fin 2 → ℕ} (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (k : Fin 2 → ℕ) (n : ℕ) :
    MeasurableSet (operationalEvent U D k n) := by
  have hm : Measurable (fun ω ↦ (renewalEpoch (cycleDur U D) n ω, U n ω)) :=
    (measurable_renewalEpoch (measurable_cycleDur hU hD) n).prodMk (hU n)
  exact hm (MeasurableSet.of_discrete (s := {p : (Fin 2 → ℕ) × (Fin 2 → ℕ) |
    p.1 ≤ k ∧ ∀ i : Fin 2, k i < p.1 i + p.2 i}))

/-- Operational events across distinct cycles are pairwise disjoint (`\label{subsec:alt-renewal}`,
`\eqref{eq:availability-def}`). -/
theorem pairwise_disjoint_operationalEvent {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ)
    (k : Fin 2 → ℕ) :
    Pairwise (Disjoint on operationalEvent U D k) := by
  have hlt : ∀ {n m : ℕ}, n < m →
      Disjoint (operationalEvent U D k n) (operationalEvent U D k m) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun ω hn hm ↦ ?_
    have h1 : k 0 < renewalEpoch (cycleDur U D) n ω 0 + U n ω 0 := hn.2 0
    have h2 : renewalEpoch (cycleDur U D) (n + 1) ω 0 ≤ renewalEpoch (cycleDur U D) m ω 0 :=
      monotone_renewalEpoch (cycleDur U D) ω (Nat.succ_le_of_lt hnm) 0
    have h3 : renewalEpoch (cycleDur U D) m ω 0 ≤ k 0 := hm.1 0
    have hsucc : renewalEpoch (cycleDur U D) (n + 1) ω 0 =
        renewalEpoch (cycleDur U D) n ω 0 + (U n ω 0 + D n ω 0) := by
      simpa [cycleDur_apply] using congr_fun (renewalEpoch_succ (cycleDur U D) n ω) 0
    omega
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Point availability sequence
$A(k) = \mathbb{P}\bigl(\bigcup_{n=0}^{\infty} \{S_n \le_2 k <_2 S_n + U_{n+1}\}\bigr)$ on
$\mathbb{N}^2$ (`\eqref{eq:availability-def}`). -/
noncomputable def pointAvailability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℕ) : MultiSeq 2 where
  toFun k := P.real (⋃ n : ℕ, operationalEvent U D k n)

/-- Definitional formula for `pointAvailability`. -/
theorem pointAvailability_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℕ) :
    pointAvailability P U D = ⟨fun k ↦ P.real (⋃ n : ℕ, operationalEvent U D k n)⟩ := (rfl)

@[simp]
theorem pointAvailability_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    pointAvailability P U D k = P.real (⋃ n : ℕ, operationalEvent U D k n) := (rfl)

/-- Nonnegativity of `pointAvailability`. -/
theorem pointAvailability_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    0 ≤ pointAvailability P U D k := measureReal_nonneg

/-- Upper bound `pointAvailability P U D k ≤ 1` for a probability measure `P`. -/
theorem pointAvailability_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U D : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    pointAvailability P U D k ≤ 1 := by simp [pointAvailability_apply]

/-- Equation `\eqref{eq:availability-def}`: unconditional series expansion
$A(k) = \sum_{n=0}^{\infty} \mathbb{P}(S_n \le_2 k <_2 S_n + U_{n+1})$. -/
theorem hasSum_pointAvailability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℕ}
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) (k : Fin 2 → ℕ) :
    HasSum (fun n : ℕ ↦ P.real (operationalEvent U D k n)) (pointAvailability P U D k) := by
  have hm : ∀ n, MeasurableSet (operationalEvent U D k n) :=
    measurableSet_operationalEvent hU hD k
  have hdisj := pairwise_disjoint_operationalEvent U D k
  have hunion : P (⋃ n : ℕ, operationalEvent U D k n) =
      ∑' n : ℕ, P (operationalEvent U D k n) := measure_iUnion hdisj hm
  have hne : (∑' n : ℕ, P (operationalEvent U D k n)) ≠ ⊤ :=
    hunion ▸ measure_ne_top P _
  have hs : Summable fun n : ℕ ↦ P.real (operationalEvent U D k n) := by
    simpa [measureReal_def] using ENNReal.summable_toReal hne
  have hval : ∑' n : ℕ, P.real (operationalEvent U D k n) = pointAvailability P U D k := by
    simp only [measureReal_def, pointAvailability_apply, hunion]
    exact (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P _).symm
  exact hval ▸ hs.hasSum

/-- Series formula $A(k) = \sum_{n=0}^{\infty} \mathbb{P}(S_n \le_2 k <_2 S_n + U_{n+1})$
(`\eqref{eq:availability-def}`). -/
theorem pointAvailability_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℕ}
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) (k : Fin 2 → ℕ) :
    pointAvailability P U D k = ∑' n : ℕ, P.real (operationalEvent U D k n) :=
  (hasSum_pointAvailability hU hD k).tsum_eq.symm

/-- Almost sure linear growth $|S_n|_1 \ge n$ when $\mathbb{P}(C_0 = 0_2) = 0$
(`\label{subsec:alt-renewal}`, L2317). -/
theorem ae_n_le_l1Norm_renewalEpoch_of_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℕ}
    (hid : ∀ n, IdentDistrib (cycleDur U D n) (cycleDur U D 0) P P)
    (hzero : P.real {ω | cycleDur U D 0 ω = 0} = 0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, n ≤ l1Norm (renewalEpoch (cycleDur U D) n ω) := by
  have hz0 : P {ω | cycleDur U D 0 ω = 0} = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp hzero
  have hne : ∀ᵐ ω ∂P, ∀ j : ℕ, cycleDur U D j ω ≠ 0 := by
    rw [ae_all_iff]; intro j
    have hj : P {ω | cycleDur U D j ω = 0} = 0 := by
      change P (cycleDur U D j ⁻¹' {0}) = 0
      rw [(hid j).measure_mem_eq (measurableSet_singleton 0)]; exact hz0
    exact ae_iff.mpr (by simpa using hj)
  filter_upwards [hne] with ω hω n
  rw [l1Norm_renewalEpoch]
  have hge : ∀ j : ℕ, 1 ≤ l1Norm (cycleDur U D j ω) := fun j ↦
    Nat.pos_of_ne_zero fun h0 ↦ hω j (l1Norm_eq_zero_iff.mp h0)
  calc n = ∑ _j ∈ Finset.range n, 1 := by simp
    _ ≤ ∑ j ∈ Finset.range n, l1Norm (cycleDur U D j ω) :=
        Finset.sum_le_sum fun j _ ↦ hge j

/-- Finite-truncation availability formula
$A(k) = \sum_{n=0}^{|k|_1} \mathbb{P}(S_n \le_2 k <_2 S_n + U_{n+1})$ when
$\mathbb{P}(C_0 = 0_2) = 0$ (`\label{subsec:alt-renewal}`, L2317--2319). -/
theorem pointAvailability_eq_finset_sum_of_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℕ}
    (hid : ∀ n, IdentDistrib (cycleDur U D n) (cycleDur U D 0) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (hzero : P.real {ω | cycleDur U D 0 ω = 0} = 0) (k : Fin 2 → ℕ) :
    pointAvailability P U D k =
      ∑ n ∈ Finset.range (l1Norm k + 1), P.real (operationalEvent U D k n) := by
  rw [pointAvailability_eq_tsum hU hD k]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  have hsub : operationalEvent U D k n ⊆
      {ω | ¬ (∀ m : ℕ, m ≤ l1Norm (renewalEpoch (cycleDur U D) m ω))} := by
    intro ω hω hall
    have h1 := hall n
    have h2 : l1Norm (renewalEpoch (cycleDur U D) n ω) ≤ l1Norm k :=
      Finset.sum_le_sum fun u _ ↦ hω.1 u
    omega
  have hnull : P {ω | ¬ (∀ m : ℕ, m ≤ l1Norm (renewalEpoch (cycleDur U D) m ω))} = 0 :=
    ae_iff.mp (ae_n_le_l1Norm_renewalEpoch_of_zero hid hzero)
  have hPn : P (operationalEvent U D k n) = 0 := measure_mono_null hsub hnull
  simp [measureReal_def, hPn]

/-- Bivariate survival-on-the-grid sequence of the up-time
$S_U(k) = \mathbb{P}(U_1 >_2 k) = \mathbb{P}(U_1^{[1]} > k_1, U_1^{[2]} > k_2)$
(`\eqref{eq:SU-def}`). -/
noncomputable def upSurvivalSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℕ) : MultiSeq 2 where
  toFun k := P.real {ω | ∀ i : Fin 2, k i < U 0 ω i}

/-- Definitional formula for `upSurvivalSeq`. -/
theorem upSurvivalSeq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℕ) :
    upSurvivalSeq P U = ⟨fun k ↦ P.real {ω | ∀ i : Fin 2, k i < U 0 ω i}⟩ := (rfl)

@[simp]
theorem upSurvivalSeq_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    upSurvivalSeq P U k = P.real {ω | ∀ i : Fin 2, k i < U 0 ω i} := (rfl)

/-- Nonnegativity of `upSurvivalSeq`. -/
theorem upSurvivalSeq_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    0 ≤ upSurvivalSeq P U k := measureReal_nonneg

/-- Upper bound `upSurvivalSeq P U k ≤ 1` for a probability measure `P`. -/
theorem upSurvivalSeq_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → Fin 2 → ℕ) (k : Fin 2 → ℕ) :
    upSurvivalSeq P U k ≤ 1 := by simp [upSurvivalSeq_apply]

/-- When $U_0$ and $D_0$ are independent, the cycle-duration pmf satisfies $f_C = f_U * f_D$ in
the multi-index convolution sense (`\label{subsec:alt-renewal}`, L2322). -/
theorem pmfSeq_cycleDur_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℕ}
    (hind : IndepFun (U 0) (D 0) P) (hU : Measurable (U 0)) (hD : Measurable (D 0)) :
    pmfSeq P (cycleDur U D 0) = pmfSeq P (U 0) * pmfSeq P (D 0) := by
  refine MultiSeq.ext (funext fun k ↦ ?_)
  rw [pmfSeq_apply, mul_apply]
  have hset : {ω | cycleDur U D 0 ω = k} =
      ⋃ ℓ ∈ boxIic k, ({ω | U 0 ω = ℓ} ∩ {ω | D 0 ω = k - ℓ}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_boxIic, cycleDur_apply]
    refine ⟨fun h ↦ ⟨U 0 ω, fun u ↦ ?_, rfl, funext fun u ↦ ?_⟩, ?_⟩
    · have hu : U 0 ω u + D 0 ω u = k u := congr_fun h u
      exact hu ▸ Nat.le_add_right _ _
    · have hu : U 0 ω u + D 0 ω u = k u := congr_fun h u
      exact Nat.eq_sub_of_add_eq' hu
    · rintro ⟨ℓ, hℓ, rfl, hsub⟩; rw [hsub]; ext u
      simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hℓ u)
  have hdisj : Set.PairwiseDisjoint (boxIic k : Set (Fin 2 → ℕ))
      (fun ℓ ↦ {ω | U 0 ω = ℓ} ∩ {ω | D 0 ω = k - ℓ}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.1.symm.trans hb.1)
  have hm : ∀ ℓ ∈ boxIic k, MeasurableSet ({ω | U 0 ω = ℓ} ∩ {ω | D 0 ω = k - ℓ}) :=
    fun ℓ _ ↦ (hU (measurableSet_singleton ℓ)).inter (hD (measurableSet_singleton (k - ℓ)))
  rw [hset, measureReal_biUnion_finset hdisj hm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hprod : P ({ω | U 0 ω = ℓ} ∩ {ω | D 0 ω = k - ℓ}) =
      P {ω | U 0 ω = ℓ} * P {ω | D 0 ω = k - ℓ} :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp hind {ℓ} {k - ℓ}
      (measurableSet_singleton ℓ) (measurableSet_singleton (k - ℓ))
  rw [measureReal_def, hprod, ENNReal.toReal_mul]
  simp only [pmfSeq_apply, measureReal_def]

private lemma operationalEvent_succ_decomp {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℕ)
    (k : Fin 2 → ℕ) (n : ℕ) :
    operationalEvent U D k (n + 1) =
      ⋃ ℓ ∈ boxIic k, ({ω | cycleDur U D 0 ω = ℓ} ∩
        operationalEvent (fun m ω ↦ U (m + 1) ω) (fun m ω ↦ D (m + 1) ω) (k - ℓ) n) := by
  let S' := renewalEpoch (cycleDur (fun m ω ↦ U (m + 1) ω) (fun m ω ↦ D (m + 1) ω)) n
  have hS : ∀ ω, renewalEpoch (cycleDur U D) (n + 1) ω = cycleDur U D 0 ω + S' ω := by
    intro ω
    have hadd := renewalEpoch_add (cycleDur U D) 1 n ω
    have hshift : (fun i ↦ cycleDur U D (1 + i)) =
        cycleDur (fun m ω ↦ U (m + 1) ω) (fun m ω ↦ D (m + 1) ω) := by
      ext i ω'; simp [Nat.add_comm 1 i]
    simpa [S', Nat.add_comm 1 n, hshift] using hadd
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_boxIic, Set.mem_ofPred_eq,
    mem_operationalEvent, hS ω]
  refine ⟨fun ⟨hle, hlt⟩ ↦ ⟨cycleDur U D 0 ω, fun i ↦ (Nat.le_add_right _ _).trans (hle i),
    rfl, fun i ↦ Nat.le_sub_of_add_le' (hle i), fun i ↦ ?_⟩, ?_⟩
  · have hle_i : cycleDur U D 0 ω i + S' ω i ≤ k i := hle i
    have hi : k i < (cycleDur U D 0 ω i + S' ω i) + U (n + 1) ω i := hlt i
    change k i - cycleDur U D 0 ω i < S' ω i + U (n + 1) ω i
    omega
  · rintro ⟨ℓ, hℓ, rfl, hS', hlt'⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hℓi : cycleDur U D 0 ω i ≤ k i := hℓ i
      have hi : S' ω i ≤ k i - cycleDur U D 0 ω i := hS' i
      change cycleDur U D 0 ω i + S' ω i ≤ k i
      omega
    · have hℓi : cycleDur U D 0 ω i ≤ k i := hℓ i
      have hi : k i - cycleDur U D 0 ω i < S' ω i + U (n + 1) ω i := hlt' i
      change k i < (cycleDur U D 0 ω i + S' ω i) + U (n + 1) ω i
      omega

/-- Bivariate renewal equation $A = S_U + f_C * A$ for point availability in a discrete
alternating renewal system (`\eqref{eq:availability-renewal-eq}`). -/
theorem pointAvailability_eq_renewalEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℕ}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) :
    pointAvailability P U D =
      upSurvivalSeq P U + pmfSeq P (cycleDur U D 0) * pointAvailability P U D := by
  have := hindep.isProbabilityMeasure
  let Z : ℕ → Ω → (Fin 2 → ℕ) × (Fin 2 → ℕ) := fun n ω ↦ (U n ω, D n ω)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ (hU n).prodMk (hD n)
  let U' : ℕ → Ω → Fin 2 → ℕ := fun m ω ↦ U (m + 1) ω
  let D' : ℕ → Ω → Fin 2 → ℕ := fun m ω ↦ D (m + 1) ω
  have hU' : ∀ m, Measurable (U' m) := fun m ↦ hU (m + 1)
  have hD' : ∀ m, Measurable (D' m) := fun m ↦ hD (m + 1)
  have hstep : ∀ (k : Fin 2 → ℕ) (n : ℕ),
      P.real (operationalEvent U D k (n + 1)) =
        ∑ ℓ ∈ boxIic k,
          pmfSeq P (cycleDur U D 0) ℓ * P.real (operationalEvent U D (k - ℓ) n) := by
    intro k n
    let T : Finset ℕ := Finset.Icc 1 (n + 1)
    have hdisj_ST : Disjoint ({0} : Finset ℕ) T := by
      simp [T, Finset.disjoint_singleton_left]
    have hind_ST := iIndepFun.indepFun_finset ({0} : Finset ℕ) T hdisj_ST hindep hZ_meas
    let projS : (({0} : Finset ℕ) → (Fin 2 → ℕ) × (Fin 2 → ℕ)) → (Fin 2 → ℕ) :=
      fun v ↦ (v ⟨0, Finset.mem_singleton_self 0⟩).1 + (v ⟨0, Finset.mem_singleton_self 0⟩).2
    let projT : (T → (Fin 2 → ℕ) × (Fin 2 → ℕ)) → (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
      fun w ↦ (∑ j : Fin n,
        (let idx : T := ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
         (w idx).1 + (w idx).2),
        (w ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩).1)
    have hcompS : projS ∘ (fun ω (i : ({0} : Finset ℕ)) ↦ Z i ω) = cycleDur U D 0 := rfl
    have hcompT : projT ∘ (fun ω (i : T) ↦ Z i ω) =
        fun ω ↦ (renewalEpoch (cycleDur U' D') n ω, U' n ω) := by
      funext ω
      simp only [Function.comp_apply, projT, renewalEpoch_def, cycleDur_apply, U', D', Z,
        ← Fin.sum_univ_eq_sum_range]
    have hind_pair : IndepFun (cycleDur U D 0)
        (fun ω ↦ (renewalEpoch (cycleDur U' D') n ω, U' n ω)) P := by
      rw [← hcompS, ← hcompT]
      exact hind_ST.comp (measurable_of_countable projS) (measurable_of_countable projT)
    have hid_shift_tuple : IdentDistrib
        (fun ω (j : Fin (n + 1)) ↦ Z (j.1 + 1) ω)
        (fun ω (j : Fin (n + 1)) ↦ Z j.1 ω) P P := by
      have hind1 : iIndepFun (fun (j : Fin (n + 1)) ω ↦ Z (j.1 + 1) ω) P :=
        hindep.precomp fun i j hij ↦ Fin.ext (Nat.succ.inj hij)
      have hind0 : iIndepFun (fun (j : Fin (n + 1)) ω ↦ Z j.1 ω) P :=
        hindep.precomp Fin.val_injective
      exact ProbabilityTheory.IdentDistrib.pi
        (fun j ↦ (hid (j.1 + 1)).trans (hid j.1).symm) hind1 hind0
    let evalTuple : (Fin (n + 1) → (Fin 2 → ℕ) × (Fin 2 → ℕ)) → (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
      fun w ↦ (∑ j : Fin n, ((w j.castSucc).1 + (w j.castSucc).2), (w (Fin.last n)).1)
    have heval1 : evalTuple ∘ (fun ω (j : Fin (n + 1)) ↦ Z (j.1 + 1) ω) =
        fun ω ↦ (renewalEpoch (cycleDur U' D') n ω, U' n ω) := by
      funext ω
      simp only [Function.comp_apply, evalTuple, renewalEpoch_def, cycleDur_apply,
        Fin.val_castSucc, Fin.last, Z, U', D', ← Fin.sum_univ_eq_sum_range]
    have heval0 : evalTuple ∘ (fun ω (j : Fin (n + 1)) ↦ Z j.1 ω) =
        fun ω ↦ (renewalEpoch (cycleDur U D) n ω, U n ω) := by
      funext ω
      simp only [Function.comp_apply, evalTuple, renewalEpoch_def, cycleDur_apply,
        Fin.val_castSucc, Fin.last, Z, ← Fin.sum_univ_eq_sum_range]
    have hid_pair : IdentDistrib
        (fun ω ↦ (renewalEpoch (cycleDur U' D') n ω, U' n ω))
        (fun ω ↦ (renewalEpoch (cycleDur U D) n ω, U n ω)) P P := by
      rw [← heval1, ← heval0]
      exact hid_shift_tuple.comp (measurable_of_countable evalTuple)
    have hdisj_box : Set.PairwiseDisjoint (boxIic k : Set (Fin 2 → ℕ))
        (fun ℓ ↦ {ω | cycleDur U D 0 ω = ℓ} ∩ operationalEvent U' D' (k - ℓ) n) :=
      fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.1.symm.trans hb.1)
    have hm_box : ∀ ℓ ∈ boxIic k,
        MeasurableSet ({ω | cycleDur U D 0 ω = ℓ} ∩ operationalEvent U' D' (k - ℓ) n) :=
      fun ℓ _ ↦ (measurable_cycleDur hU hD 0 (measurableSet_singleton ℓ)).inter
        (measurableSet_operationalEvent hU' hD' (k - ℓ) n)
    rw [operationalEvent_succ_decomp U D k n, measureReal_biUnion_finset hdisj_box hm_box]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    let E : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
      {p | p.1 ≤ k - ℓ ∧ ∀ i : Fin 2, (k - ℓ) i < p.1 i + p.2 i}
    have hE_meas : MeasurableSet E := .of_discrete
    have hmul : P ({ω | cycleDur U D 0 ω = ℓ} ∩ operationalEvent U' D' (k - ℓ) n) =
        P {ω | cycleDur U D 0 ω = ℓ} * P (operationalEvent U' D' (k - ℓ) n) :=
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_pair {ℓ} E
        (measurableSet_singleton ℓ) hE_meas
    have heq_shift : P (operationalEvent U' D' (k - ℓ) n) = P (operationalEvent U D (k - ℓ) n) :=
      hid_pair.measure_mem_eq hE_meas
    rw [measureReal_def, hmul, heq_shift, ENNReal.toReal_mul]
    simp only [pmfSeq_apply, measureReal_def]
  refine MultiSeq.ext (funext fun k ↦ ?_)
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_pointAvailability (P := P) hU hD k)
  simp only [Finset.sum_range_one, operationalEvent_zero] at hshift
  have htail : HasSum (fun n : ℕ ↦ P.real (operationalEvent U D k (n + 1)))
      ((pmfSeq P (cycleDur U D 0) * pointAvailability P U D) k) := by
    simp_rw [hstep k, mul_apply]
    exact hasSum_sum fun ℓ _ ↦ (hasSum_pointAvailability (P := P) hU hD (k - ℓ)).mul_left _
  have heq := hshift.unique htail
  rw [add_apply, upSurvivalSeq_apply]
  linarith

/-- `IsRenewalEq` formulation of the availability renewal equation
(`\eqref{eq:availability-renewal-eq}`). -/
theorem isRenewalEq_pointAvailability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℕ}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) :
    IsRenewalEq (pmfSeq P (cycleDur U D 0)) (upSurvivalSeq P U) (pointAvailability P U D) :=
  (isRenewalEq_iff _ _ _).mpr (pointAvailability_eq_renewalEq hindep hid hU hD)

/-- Explicit convolutional-inverse solution $A = (e_0 - f_C)^{(-1)} * S_U$ for point availability
when $f_C(0_2) < 1$ (`\eqref{eq:availability-solution}`). -/
theorem pointAvailability_eq_convInv_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℕ}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (hzero : pmfSeq P (cycleDur U D 0) 0 < 1) :
    pointAvailability P U D =
      convInv (1 - pmfSeq P (cycleDur U D 0)) * upSurvivalSeq P U :=
  (isRenewalEq_iff_eq_convInv_mul hzero.ne).mp (isRenewalEq_pointAvailability hindep hid hU hD)

/-- Explicit convolutional-inverse solution $A = (e_0 - f_U * f_D)^{(-1)} * S_U$ when $U_0$ and
$D_0$ are independent (`\eqref{eq:availability-solution}`). -/
theorem pointAvailability_eq_convInv_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℕ}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (hindUD : IndepFun (U 0) (D 0) P) (hzero : pmfSeq P (cycleDur U D 0) 0 < 1) :
    pointAvailability P U D =
      convInv (1 - pmfSeq P (U 0) * pmfSeq P (D 0)) * upSurvivalSeq P U := by
  have := hindep.isProbabilityMeasure
  rw [pointAvailability_eq_convInv_mul hindep hid hU hD hzero,
    pmfSeq_cycleDur_eq_mul hindUD (hU 0) (hD 0)]

end AlternatingRenewal

section AlternatingRenewalBDW

/-- Canonical infinite-product probability space realizing independent i.i.d.\ up-time and
down-time sequences with laws `fU, fD : PMF (Fin 2 → ℕ)` (`\label{subsec:alt-renewal}`). -/
noncomputable def canonicalAltRenewalMeasure (fU fD : PMF (Fin 2 → ℕ)) :
    Measure (ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  Measure.infinitePi fun _ : ℕ ↦ fU.toMeasure.prod fD.toMeasure

/-- Definitional formula for `canonicalAltRenewalMeasure`. -/
theorem canonicalAltRenewalMeasure_def (fU fD : PMF (Fin 2 → ℕ)) :
    canonicalAltRenewalMeasure fU fD =
      Measure.infinitePi fun _ : ℕ ↦ fU.toMeasure.prod fD.toMeasure := (rfl)

/-- Probability-measure instance on `canonicalAltRenewalMeasure fU fD`. -/
instance instIsProbabilityMeasureCanonicalAltRenewalMeasure (fU fD : PMF (Fin 2 → ℕ)) :
    IsProbabilityMeasure (canonicalAltRenewalMeasure fU fD) := by
  rw [canonicalAltRenewalMeasure_def]; infer_instance

@[simp]
theorem canonicalAltRenewalMeasure_map_eval (fU fD : PMF (Fin 2 → ℕ)) (n : ℕ) :
    (canonicalAltRenewalMeasure fU fD).map (fun ω ↦ ω n) = fU.toMeasure.prod fD.toMeasure := by
  rw [canonicalAltRenewalMeasure_def, Measure.infinitePi_map_eval]

@[simp]
theorem canonicalAltRenewalMeasure_map_fst (fU fD : PMF (Fin 2 → ℕ)) (n : ℕ) :
    (canonicalAltRenewalMeasure fU fD).map (fun ω ↦ (ω n).1) = fU.toMeasure := by
  have hpi : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ ω n) := measurable_pi_apply n
  have hUn : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).1) :=
    measurable_fst.comp hpi
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hUn hs]
  have hpre : ((fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).1) ⁻¹' s) =
      (fun ω ↦ ω n) ⁻¹' (s ×ˢ Set.univ) := by ext ω; simp
  rw [hpre, ← Measure.map_apply hpi (hs.prod MeasurableSet.univ),
    canonicalAltRenewalMeasure_map_eval, Measure.prod_prod, measure_univ, mul_one]

@[simp]
theorem canonicalAltRenewalMeasure_map_snd (fU fD : PMF (Fin 2 → ℕ)) (n : ℕ) :
    (canonicalAltRenewalMeasure fU fD).map (fun ω ↦ (ω n).2) = fD.toMeasure := by
  have hpi : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ ω n) := measurable_pi_apply n
  have hDn : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).2) :=
    measurable_snd.comp hpi
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.map_apply hDn ht]
  have hpre : ((fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).2) ⁻¹' t) =
      (fun ω ↦ ω n) ⁻¹' (Set.univ ×ˢ t) := by ext ω; simp
  rw [hpre, ← Measure.map_apply hpi (MeasurableSet.univ.prod ht),
    canonicalAltRenewalMeasure_map_eval, Measure.prod_prod, measure_univ, one_mul]

/-- Independence across cycles under `canonicalAltRenewalMeasure`. -/
theorem iIndepFun_canonicalAltRenewal (fU fD : PMF (Fin 2 → ℕ)) :
    iIndepFun (fun n (ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ)) ↦ ω n)
      (canonicalAltRenewalMeasure fU fD) := by
  rw [canonicalAltRenewalMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Identical cycle distribution under `canonicalAltRenewalMeasure`. -/
theorem identDistrib_canonicalAltRenewal (fU fD : PMF (Fin 2 → ℕ)) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ ω n) (fun ω ↦ ω 0)
      (canonicalAltRenewalMeasure fU fD) (canonicalAltRenewalMeasure fU fD) := by
  rw [canonicalAltRenewalMeasure_def]
  exact Measure.identDistrib_eval_infinitePi (fU.toMeasure.prod fD.toMeasure) n 0

/-- Independence between $U_0$ and $D_0$ under `canonicalAltRenewalMeasure`. -/
theorem indepFun_up_down_canonicalAltRenewal (fU fD : PMF (Fin 2 → ℕ)) :
    IndepFun (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).1)
      (fun ω ↦ (ω 0).2) (canonicalAltRenewalMeasure fU fD) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hpi0 : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ ω 0) :=
    measurable_pi_apply (0 : ℕ)
  have hU0 : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).1) :=
    measurable_fst.comp hpi0
  have hD0 : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).2) :=
    measurable_snd.comp hpi0
  have h1 : canonicalAltRenewalMeasure fU fD
      ((fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).1) ⁻¹' s ∩
        (fun ω ↦ (ω 0).2) ⁻¹' t) = (fU.toMeasure.prod fD.toMeasure) (s ×ˢ t) := by
    change canonicalAltRenewalMeasure fU fD ((fun ω ↦ ω 0) ⁻¹' (s ×ˢ t)) = _
    rw [← Measure.map_apply hpi0 (hs.prod ht), canonicalAltRenewalMeasure_map_eval]
  have hU_eq : canonicalAltRenewalMeasure fU fD
      ((fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).1) ⁻¹' s) = fU.toMeasure s := by
    rw [← Measure.map_apply hU0 hs, canonicalAltRenewalMeasure_map_fst]
  have hD_eq : canonicalAltRenewalMeasure fU fD
      ((fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).2) ⁻¹' t) = fD.toMeasure t := by
    rw [← Measure.map_apply hD0 ht, canonicalAltRenewalMeasure_map_snd]
  rw [h1, hU_eq, hD_eq, Measure.prod_prod]

/-- Up-time pmf sequence under `canonicalAltRenewalMeasure` equals `pmfToMultiSeq fU`. -/
theorem pmfSeq_up_canonicalAltRenewal (fU fD : PMF (Fin 2 → ℕ)) :
    pmfSeq (canonicalAltRenewalMeasure fU fD) (fun ω ↦ (ω 0).1) = pmfToMultiSeq fU :=
  pmfSeq_eq_pmfToMultiSeq (measurable_fst.comp (measurable_pi_apply (0 : ℕ))).aemeasurable
    (canonicalAltRenewalMeasure_map_fst fU fD 0)

/-- Down-time pmf sequence under `canonicalAltRenewalMeasure` equals `pmfToMultiSeq fD`. -/
theorem pmfSeq_down_canonicalAltRenewal (fU fD : PMF (Fin 2 → ℕ)) :
    pmfSeq (canonicalAltRenewalMeasure fU fD) (fun ω ↦ (ω 0).2) = pmfToMultiSeq fD :=
  pmfSeq_eq_pmfToMultiSeq (measurable_snd.comp (measurable_pi_apply (0 : ℕ))).aemeasurable
    (canonicalAltRenewalMeasure_map_snd fU fD 0)

/-- Under `canonicalAltRenewalMeasure`, `upSurvivalSeq` at `k` agrees with
`bivariateSurvival fU (k 0 + 1) (k 1 + 1)` (`\eqref{eq:SU-def}`). -/
theorem upSurvivalSeq_canonicalAltRenewal_eq_bivariateSurvival (fU fD : PMF (Fin 2 → ℕ))
    (k : Fin 2 → ℕ) :
    upSurvivalSeq (canonicalAltRenewalMeasure fU fD) (fun n ω ↦ (ω n).1) k =
      bivariateSurvival fU (k 0 + 1) (k 1 + 1) := by
  have hU0 : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply (0 : ℕ))
  let S : Set (Fin 2 → ℕ) := {m | k 0 + 1 ≤ m 0 ∧ k 1 + 1 ≤ m 1}
  have hpre : {ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) | ∀ i : Fin 2, k i < (ω 0).1 i} =
      (fun ω ↦ (ω 0).1) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Fin.forall_fin_two]
    omega
  rw [upSurvivalSeq_apply, hpre, measureReal_def, ← Measure.map_apply hU0 .of_discrete,
    canonicalAltRenewalMeasure_map_fst, PMF.toMeasure_apply fU .of_discrete, bivariateSurvival_def]
  rw [ENNReal.tsum_toReal_eq fun m ↦ ?_]
  · refine tsum_congr fun m ↦ ?_
    by_cases hm : k 0 + 1 ≤ m 0 ∧ k 1 + 1 ≤ m 1
    · rw [Set.indicator_of_mem hm, ite_eq_left hm]
    · rw [Set.indicator_of_notMem hm, ite_eq_right hm, ENNReal.toReal_zero]
  · by_cases hm : m ∈ S
    · rw [Set.indicator_of_mem hm]; exact fU.apply_ne_top m
    · rw [Set.indicator_of_notMem hm]; exact ENNReal.zero_ne_top

private lemma altRenewalUpBDWPMF_apply_eq (k : Fin 2 → ℕ) :
    altRenewalUpBDWPMF k = ENNReal.ofReal (bdwPMFCandidate 0.8 0.75 1 1 0.95 k) := (rfl)

private lemma altRenewalDownBDWPMF_apply_eq (k : Fin 2 → ℕ) :
    altRenewalDownBDWPMF k = ENNReal.ofReal (bdwPMFCandidate 0.7 0.6 1 1 0.8 k) := (rfl)

/-- Zero-vector probability $f_U(0_2) = 0.02 < 1$ for `altRenewalUpBDWPMF`
(`\label{subsec:alt-renewal}`, L2359--2363). -/
theorem altRenewalUpBDWPMF_apply_zero_lt_one : altRenewalUpBDWPMF 0 < 1 := by
  rw [fin2_zero_eq_vec, altRenewalUpBDWPMF_apply_eq,
    bdwPMFCandidate_zero_zero 0.8 0.75 zero_lt_one zero_lt_one 0.95]
  have hval : (1 - 0.8 - 0.75 + 0.8 * 0.75 * 0.95 : ℝ) = 0.02 := by norm_num
  rw [hval, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Zero-vector probability $f_D(0_2) = 0.036 < 1$ for `altRenewalDownBDWPMF`
(`\label{subsec:alt-renewal}`, L2365--2369). -/
theorem altRenewalDownBDWPMF_apply_zero_lt_one : altRenewalDownBDWPMF 0 < 1 := by
  rw [fin2_zero_eq_vec, altRenewalDownBDWPMF_apply_eq,
    bdwPMFCandidate_zero_zero 0.7 0.6 zero_lt_one zero_lt_one 0.8]
  have hval : (1 - 0.7 - 0.6 + 0.7 * 0.6 * 0.8 : ℝ) = 0.036 := by norm_num
  rw [hval, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Cycle zero-vector probability $f_C(0_2) < 1$ for the alternating-renewal bivariate discrete
Weibull model (`\label{subsec:alt-renewal}`, L2355--2370). -/
theorem pmfSeq_cycleDur_altRenewalBDW_zero_lt_one :
    pmfSeq (canonicalAltRenewalMeasure altRenewalUpBDWPMF altRenewalDownBDWPMF)
      (cycleDur (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0) 0 < 1 := by
  rw [pmfSeq_cycleDur_eq_mul
    (indepFun_up_down_canonicalAltRenewal altRenewalUpBDWPMF altRenewalDownBDWPMF)
    (measurable_fst.comp (measurable_pi_apply (0 : ℕ)))
    (measurable_snd.comp (measurable_pi_apply (0 : ℕ))),
    pmfSeq_up_canonicalAltRenewal, pmfSeq_down_canonicalAltRenewal]
  have h00 : (0 : Fin 2 → ℕ) - 0 = 0 := by ext i; rfl
  rw [mul_apply, boxIic_zero, Finset.sum_singleton, h00]
  have hU1 : pmfToMultiSeq altRenewalUpBDWPMF 0 < 1 :=
    (pmfToMultiSeq_zero_lt_one_iff altRenewalUpBDWPMF).mpr altRenewalUpBDWPMF_apply_zero_lt_one
  have hD1 : pmfToMultiSeq altRenewalDownBDWPMF 0 ≤ 1 :=
    pmfToMultiSeq_le_one altRenewalDownBDWPMF 0
  have hU0 : 0 ≤ pmfToMultiSeq altRenewalUpBDWPMF 0 :=
    pmfToMultiSeq_nonneg altRenewalUpBDWPMF 0
  exact lt_of_le_of_lt (mul_le_of_le_one_right hU0 hD1) hU1

/-- Explicit convolutional availability formula instantiated on the bivariate discrete Weibull
alternating-renewal model (`\label{subsec:alt-renewal}`, `\eqref{eq:availability-solution}`,
Table `\label{tab:avail-discrete-weibull}`). -/
theorem pointAvailability_altRenewalBDW :
    pointAvailability (canonicalAltRenewalMeasure altRenewalUpBDWPMF altRenewalDownBDWPMF)
        (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) =
      convInv (1 - pmfToMultiSeq altRenewalUpBDWPMF * pmfToMultiSeq altRenewalDownBDWPMF) *
        upSurvivalSeq (canonicalAltRenewalMeasure altRenewalUpBDWPMF altRenewalDownBDWPMF)
          (fun n ω ↦ (ω n).1) := by
  have hU : ∀ n, Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).1) :=
    fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hD : ∀ n, Measurable (fun ω : ℕ → (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (ω n).2) :=
    fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  rw [pointAvailability_eq_convInv_mul_of_indep
    (iIndepFun_canonicalAltRenewal altRenewalUpBDWPMF altRenewalDownBDWPMF)
    (identDistrib_canonicalAltRenewal altRenewalUpBDWPMF altRenewalDownBDWPMF) hU hD
    (indepFun_up_down_canonicalAltRenewal altRenewalUpBDWPMF altRenewalDownBDWPMF)
    pmfSeq_cycleDur_altRenewalBDW_zero_lt_one,
    pmfSeq_up_canonicalAltRenewal, pmfSeq_down_canonicalAltRenewal]

end AlternatingRenewalBDW

end Papers.arxiv_2606_31455
