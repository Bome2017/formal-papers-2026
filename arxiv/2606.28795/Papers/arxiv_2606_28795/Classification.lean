module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chun Zhang, Siu-Ming Tam, Luis
   Sanguiao-Sande, Wesley Yung, Anders Holmberg, "On design-unbiased algorithmic Machine
   Learning", arXiv:2606.28795 (v1), https://arxiv.org/abs/2606.28795v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_28795.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Design-Based Classification Accuracy and Randomized Classifiers

This module formalizes Section 4, Appendix A.6–A.7, the Section 5 Rao-Blackwellized
accuracy indicator, and Example 3 of Zhang et al. (`arXiv:2606.28795v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2606_28795.randomizedHitProb`: Conditional hit probability
  `Pr(y = decide (u ≤ p))` for `u ~ Unif(0, 1)`.
- `Papers.arxiv_2606_28795.integral_Icc_unit_randomizedHit`: Exact representation of
  `randomizedHitProb` as an integral over `[0, 1]` with respect to Lebesgue measure.
- `Papers.arxiv_2606_28795.expect_unit_randomizedClassifier_pred_eq`: Unbiasedness of the
  stratum-level predicted class proportion under randomized classification.
- `Papers.arxiv_2606_28795.expect_unit_randomizedClassifier_accuracy_eq`: Exact expected
  stratum-level accuracy `P_x ^ 2 + (1 - P_x) ^ 2` of the randomized classifier.
- `Papers.arxiv_2606_28795.IsExchangeableSplitDesign`: Exchangeable Monte Carlo split family
  whose conditional split expectations match the underlying `pq`-design.
- `Papers.arxiv_2606_28795.mcSRBPredictor_unbiased_of_representative`: Representative-training
  invariance `\eqref{unbiasMC}` for the Monte Carlo SRB probability `\eqref{OOB-SRB}`.
- `Papers.arxiv_2606_28795.SatisfiesConditionM`: Regularity condition `(M)` for unit-specific
  classification accuracy.
- `randomizedClassifier_satisfiesConditionM`: First half of Lemma 2: the randomized classifier
  satisfies condition `(M)` for every `pq`-design.
- `Papers.arxiv_2606_28795.deterministicClassifier_not_satisfiesConditionM`: Second half of
  Lemma 2: for any threshold `ψ ∈ (0, 1)`, the deterministic threshold
  classifier violates condition `(M)` on a representative-training `pq`-design on `Fin 3`.
- `Papers.arxiv_2606_28795.oobAccuracyEstimator_isPQUnbiased`: Proposition 3:
  `pq`-unbiasedness of the Horvitz-Thompson OOB classification accuracy estimator `\eqref{cls-est}`.
- `Papers.arxiv_2606_28795.raoBlackwellAccuracyIndicator`: Rao-Blackwellized accuracy
  indicator `p_i` replacing the noisy Bernoulli draw `1(y_i = 1(u_i ≤ ηRing))`.
- `Papers.arxiv_2606_28795.example_truncation_accuracy_drop`: Example 3 calculation showing
  invariance under in-bounds shifts and accuracy loss from `[0, 1]` truncation.

## Source correspondence

- `arXiv:2606.28795v1`, Section 4 (`\label{sec:classification}`, `\eqref{cls1}`,
  `\eqref{OOB-SRB}`, `\eqref{unbiasMC}`, `\eqref{cls}`, `\eqref{M-pq}`, `\eqref{cls-est}`),
  Section 5 (`\label{sec:application}`, Example 3),
  and Appendix A (`\label{app:proof}`, proofs of Lemma 2 and Proposition 3).

## Formalization Notes

- In Section 4.1, the stratum identity for the randomized classifier `1(u_i ≤ P_x)` gives
  expected predicted proportion `P_x = (1 / N_x) ∑_{i : x_i = x} y_i`, whereas the expected
  correct classification rate is `P_x ^ 2 + (1 - P_x) ^ 2`. Both identities are proved below.
- In Proposition 3, equating `E_{pq}[1(y_i = ŷ_i) | i ∈ s]` with
  `E_{pq}[1(y_i = ŷ_i) | i ∈ s_2]` requires the conditional OOB inclusion probability
  `q_{2i}(s) = Pr(i ∈ s_2 | s)` to be constant across samples `s ∋ i` with `p(s) > 0` (as in
  SRS-`q`, Bernoulli-`q`, or `L`-folding), or more generally uncorrelated with accuracy given
  `i ∈ s`.
-/

public section

open Finset MeasureTheory

namespace Papers.arxiv_2606_28795

/-! ### 1. Unit-level randomized classifier unbiasedness -/

/-- Conditional probability `Pr(y = decide (u ≤ p))` for `u ~ Unif(0, 1)` and `p ∈ [0, 1]`. -/
@[expose] def randomizedHitProb (y : Bool) (p : ℝ) : ℝ :=
  if y then p else 1 - p

/-- Definitional unfolding of `randomizedHitProb`. -/
theorem randomizedHitProb_def (y : Bool) (p : ℝ) :
    randomizedHitProb y p = if y then p else 1 - p := rfl

@[simp]
theorem randomizedHitProb_true (p : ℝ) : randomizedHitProb true p = p := rfl

@[simp]
theorem randomizedHitProb_false (p : ℝ) : randomizedHitProb false p = 1 - p := rfl

/-- For `p ∈ [0, 1]`, the Lebesgue integral of `1(y = decide (u ≤ p))` over `[0, 1]` equals
`randomizedHitProb y p`. -/
theorem integral_Icc_unit_randomizedHit (y : Bool) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∫ u in Set.Icc (0 : ℝ) 1, if y = decide (u ≤ p) then (1 : ℝ) else 0) =
      randomizedHitProb y p := by
  cases y
  · have hfun : (fun u : ℝ ↦ if false = decide (u ≤ p) then (1 : ℝ) else 0) =
        (Set.Ioi p).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      by_cases hup : u ≤ p
      · simp [hup]
      · have hgt : p < u := lt_of_not_ge hup
        simp [hup, hgt]
    have hinter : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨hpu, _, hu1⟩
        exact ⟨hpu, hu1⟩
      · rintro ⟨hpu, hu1⟩
        exact ⟨hpu, le_trans hp₀ (le_of_lt hpu), hu1⟩
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, hinter,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁), randomizedHitProb_false]
  · have hfun : (fun u : ℝ ↦ if true = decide (u ≤ p) then (1 : ℝ) else 0) =
        (Set.Iic p).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      by_cases hup : u ≤ p <;> simp [hup]
    have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      constructor
      · rintro ⟨hup, hu0, _⟩
        exact ⟨hu0, hup⟩
      · rintro ⟨hu0, hup⟩
        exact ⟨hup, hu0, le_trans hup hp₁⟩
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iic, hinter,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp₀), sub_zero, randomizedHitProb_true]

/-- Stratum-level predicted class proportion unbiasedness (`designUnbiasML.tex:336-339`):
for a nonempty stratum `S` with binary outcomes `y` and stratum proportion
`P_x = (1 / #S) ∑_{i ∈ S} 1(y_i = true)`, the expected predicted proportion under
`u_i ~ Unif(0, 1)` equals `P_x`. -/
theorem expect_unit_randomizedClassifier_pred_eq {U : Type*} (S : Finset U) (hS : S.Nonempty)
    (y : U → Bool) :
    let P_x : ℝ := (1 / (S.card : ℝ)) * ∑ i ∈ S, if y i then (1 : ℝ) else 0
    (1 / (S.card : ℝ)) *
        ∑ _i ∈ S, (∫ u in Set.Icc (0 : ℝ) 1, if u ≤ P_x then (1 : ℝ) else 0) =
      P_x := by
  intro P_x
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, if y i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hsum_le : (∑ i ∈ S, if y i then (1 : ℝ) else 0) ≤ S.card := by
    calc
      (∑ i ∈ S, if y i then (1 : ℝ) else 0) ≤ ∑ _i ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = S.card := by simp
  have hP0 : 0 ≤ P_x := mul_nonneg (one_div_nonneg.mpr (le_of_lt hcard_pos)) hsum_nonneg
  have hP1 : P_x ≤ 1 := by
    dsimp [P_x]
    rw [one_div, inv_mul_le_iff₀ hcard_pos]
    linarith
  have hint : ∀ i ∈ S,
      (∫ u in Set.Icc (0 : ℝ) 1, if u ≤ P_x then (1 : ℝ) else 0) = P_x := by
    intro i _
    have h1 := integral_Icc_unit_randomizedHit true hP0 hP1
    rw [randomizedHitProb_true] at h1
    have hcongr : (fun u : ℝ ↦ if u ≤ P_x then (1 : ℝ) else 0) =
        (fun u : ℝ ↦ if true = decide (u ≤ P_x) then (1 : ℝ) else 0) := by
      ext u
      simp
    rw [hcongr, h1]
  rw [Finset.sum_congr rfl hint, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_ne]

/-- Exact stratum-level expected classification accuracy of the randomized classifier
`decide (u_i ≤ P_x)` (`designUnbiasML.tex:336-339`): averaging `randomizedHitProb (y i) P_x`
over a nonempty stratum `S` with proportion `P_x` yields `P_x ^ 2 + (1 - P_x) ^ 2`. -/
theorem expect_unit_randomizedClassifier_accuracy_eq {U : Type*} (S : Finset U) (hS : S.Nonempty)
    (y : U → Bool) :
    let P_x : ℝ := (1 / (S.card : ℝ)) * ∑ i ∈ S, if y i then (1 : ℝ) else 0
    (1 / (S.card : ℝ)) * ∑ i ∈ S, randomizedHitProb (y i) P_x =
      P_x ^ 2 + (1 - P_x) ^ 2 := by
  intro P_x
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hS)
  have hterm : ∀ i ∈ S, randomizedHitProb (y i) P_x =
      (if y i then (1 : ℝ) else 0) * P_x +
        (1 - if y i then (1 : ℝ) else 0) * (1 - P_x) := by
    intro i _
    cases y i <;> simp [randomizedHitProb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum : (∑ i ∈ S, if y i then (1 : ℝ) else 0) = (S.card : ℝ) * P_x := by
    dsimp [P_x]
    field_simp [hcard_ne]
  rw [hsum]
  field_simp [hcard_ne]

/-! ### 2. Monte Carlo SRB probability unbiasedness `\eqref{unbiasMC}` -/

section MonteCarloSRB

/-- When `i ∉ s` and every split satisfies `splits t ⊆ s`, the count `T_i` of splits excluding
`i` equals `T` (`designUnbiasML.tex:347`). -/
theorem card_splits_not_mem_eq_of_not_mem {U : Type*} [DecidableEq U] {T : ℕ}
    {splits : Fin T → Finset U} {s : Finset U} {i : U} (hi : i ∉ s)
    (hsub : ∀ t : Fin T, splits t ⊆ s) :
    (Finset.univ.filter (fun t : Fin T ↦ i ∉ splits t)).card = T := by
  have hfilter : Finset.univ.filter (fun t : Fin T ↦ i ∉ splits t) = Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ hmem ↦ hi (hsub t hmem)⟩
  rw [hfilter, Finset.card_fin]

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- A finite Monte Carlo split design on sample space `Ω` with probability weights `w : Ω → ℝ`
and `T`-split schedules `splits : Ω → Finset U → Fin T → Finset U` whose conditional split
expectations match the underlying `PQDesign d`. -/
structure IsExchangeableSplitDesign (d : PQDesign U) (x : U → X) (μ : X → Finset U → ℝ)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {T : ℕ}
    (splits : Ω → Finset U → Fin T → Finset U) : Prop where
  /-- Nonnegativity of Monte Carlo weights. -/
  w_nonneg : ∀ ω, 0 ≤ w ω
  /-- Total Monte Carlo probability weight equals `1`. -/
  sum_w_eq_one : ∑ ω : Ω, w ω = 1
  /-- Every generated training split is a subset of `s` whenever `w ω * d.p s > 0`. -/
  splits_subset : ∀ ω s t, 0 < w ω * d.p s → splits ω s t ⊆ s
  /-- Every unit `i` is out of at least one training split whenever `w ω * d.p s > 0`. -/
  count_not_mem_pos : ∀ ω s i, 0 < w ω * d.p s →
    0 < (Finset.univ.filter (fun t : Fin T ↦ i ∉ splits ω s t)).card
  /-- Expected OOB-weighted Monte Carlo SRB prediction given `s` matches the exact `q`-design
  OOB conditional sum for every `i ∈ s` with `d.p s > 0`. -/
  expect_oob_eq : ∀ i s, i ∈ s → 0 < d.p s →
    (∑ ω : Ω, w ω * (d.condInclusionOOBGivenS i s *
      mcSRBPredictor (splits ω s) μ i (x i))) =
      ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0
  /-- Expected Monte Carlo SRB prediction given `s` matches the exact SRB predictor for every
  out-of-sample unit `i ∉ s` with `d.p s > 0`. -/
  expect_out_eq : ∀ i s, i ∉ s → 0 < d.p s →
    (∑ ω : Ω, w ω * mcSRBPredictor (splits ω s) μ i (x i)) =
      srbPredictor d μ (x i) s

/-- Exact finite-split enumeration special case (`designUnbiasML.tex:343`): if `q(· | s)` is
uniform on a nonempty family `𝒮 s ⊆ s.powerset` enumerated bijectively by `splits s`, then
`(d, x, μ)` satisfies the exact OOB and out-of-sample split identities. -/
theorem isExchangeableSplitDesign_of_uniform_enumeration (d : PQDesign U) (x : U → X)
    (μ : X → Finset U → ℝ) (𝒮 : Finset U → Finset (Finset U))
    (h𝒮_sub : ∀ s, 0 < d.p s → 𝒮 s ⊆ s.powerset)
    (h𝒮_nonempty : ∀ s, 0 < d.p s → (𝒮 s).Nonempty)
    (hq_unif : ∀ s s₁, 0 < d.p s → s₁ ∈ s.powerset →
      d.q s s₁ = if s₁ ∈ 𝒮 s then 1 / ((𝒮 s).card : ℝ) else 0)
    (splits : ∀ s, Fin (𝒮 s).card → Finset U)
    (hsplits_mem : ∀ s (t : Fin (𝒮 s).card), splits s t ∈ 𝒮 s)
    (hsplits_inj : ∀ s, Function.Injective (splits s))
    (hcount_pos : ∀ s i, 0 < d.p s →
      0 < (Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card) :
    ∀ s, 0 < d.p s →
      (∀ i, i ∈ s →
        d.condInclusionOOBGivenS i s * mcSRBPredictor (splits s) μ i (x i) =
          ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0) ∧
      (∀ i, i ∉ s → mcSRBPredictor (splits s) μ i (x i) = srbPredictor d μ (x i) s) := by
  intro s hps
  have himg : Finset.univ.image (splits s) = 𝒮 s := by
    apply Finset.eq_of_subset_of_card_le
    · intro s₁ hs₁
      rcases Finset.mem_image.mp hs₁ with ⟨t, _, rfl⟩
      exact hsplits_mem s t
    · rw [Finset.card_image_of_injective _ (hsplits_inj s), Finset.card_fin]
  have hcard_pos : (0 : ℝ) < (𝒮 s).card := Nat.cast_pos.mpr (h𝒮_nonempty s hps).card_pos
  have hcard_ne : ((𝒮 s).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_img : ∀ g : Finset U → ℝ,
      (∑ t : Fin (𝒮 s).card, g (splits s t)) = ∑ s₁ ∈ s.powerset,
        if s₁ ∈ 𝒮 s then g s₁ else 0 := by
    intro g
    have h1 : (∑ t : Fin (𝒮 s).card, g (splits s t)) =
        ∑ s₁ ∈ Finset.univ.image (splits s), g s₁ :=
      (Finset.sum_image (fun a _ b _ hab ↦ hsplits_inj s hab)).symm
    rw [himg] at h1
    rw [h1, ← Finset.sum_subset (h𝒮_sub s hps)]
    · apply Finset.sum_congr rfl
      intro s₁ hs₁
      simp [hs₁]
    · intro s₁ _ hnot
      simp [hnot]
  constructor
  · intro i his
    have hTi_pos :
        (0 : ℝ) < (Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card :=
      Nat.cast_pos.mpr (hcount_pos s i hps)
    have hTi_ne :
        ((Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card : ℝ) ≠ 0 :=
      ne_of_gt hTi_pos
    have hTi_eq :
        ((Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card : ℝ) =
        ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then (if s₁ ∈ 𝒮 s then (1 : ℝ) else 0) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      have hite : ∀ t : Fin (𝒮 s).card,
          ((if i ∉ splits s t then 1 else 0 : ℕ) : ℝ) =
            if i ∉ splits s t then (1 : ℝ) else 0 := fun t ↦ by split_ifs <;> simp
      simp_rw [hite]
      rw [hsum_img (fun s₁ ↦ if i ∉ s₁ then (1 : ℝ) else 0)]
      apply Finset.sum_congr rfl
      intro s₁ _
      by_cases hi1 : i ∈ s₁
      · have hnot : ¬ i ∈ s \ s₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hi1
        simp [hi1, hnot]
      · have hmem' : i ∈ s \ s₁ := Finset.mem_sdiff.mpr ⟨his, hi1⟩
        simp [hi1, hmem']
    have hq2 : d.condInclusionOOBGivenS i s =
        ((Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card : ℝ) /
          ((𝒮 s).card : ℝ) := by
      rw [PQDesign.condInclusionOOBGivenS_def, hTi_eq, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s₁ hs₁
      by_cases hmem : i ∈ s \ s₁
      · simp only [hmem, ↓reduceIte, hq_unif s s₁ hps hs₁]
        split_ifs <;> ring
      · simp [hmem]
    rw [hq2, mcSRBPredictor_def]
    have hnum : (∑ t : Fin (𝒮 s).card, if i ∉ splits s t then μ (x i) (splits s t) else 0) =
        ∑ s₁ ∈ s.powerset,
          if i ∈ s \ s₁ then (if s₁ ∈ 𝒮 s then μ (x i) s₁ else 0) else 0 := by
      rw [hsum_img (fun s₁ ↦ if i ∉ s₁ then μ (x i) s₁ else 0)]
      apply Finset.sum_congr rfl
      intro s₁ _
      by_cases hi1 : i ∈ s₁
      · have hnot : ¬ i ∈ s \ s₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hi1
        simp [hi1, hnot]
      · have hmem' : i ∈ s \ s₁ := Finset.mem_sdiff.mpr ⟨his, hi1⟩
        simp [hi1, hmem']
    rw [hnum]
    calc
      (((Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card : ℝ) /
          ((𝒮 s).card : ℝ)) *
          ((1 / ((Finset.univ.filter (fun t : Fin (𝒮 s).card ↦ i ∉ splits s t)).card : ℝ)) *
            ∑ s₁ ∈ s.powerset,
              if i ∈ s \ s₁ then (if s₁ ∈ 𝒮 s then μ (x i) s₁ else 0) else 0) =
        (1 / ((𝒮 s).card : ℝ)) *
          ∑ s₁ ∈ s.powerset,
            if i ∈ s \ s₁ then (if s₁ ∈ 𝒮 s then μ (x i) s₁ else 0) else 0 := by
          field_simp [hTi_ne, hcard_ne]
      _ = ∑ s₁ ∈ s.powerset,
            (1 / ((𝒮 s).card : ℝ)) *
              (if i ∈ s \ s₁ then (if s₁ ∈ 𝒮 s then μ (x i) s₁ else 0) else 0) := by
          rw [Finset.mul_sum]
      _ = ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0 := by
          apply Finset.sum_congr rfl
          intro s₁ hs₁
          by_cases hmem : i ∈ s \ s₁
          · simp only [hmem, ↓reduceIte, hq_unif s s₁ hps hs₁]
            split_ifs <;> ring
          · simp [hmem]
  · intro i hnot_s
    have hsub_t : ∀ t : Fin (𝒮 s).card, splits s t ⊆ s := fun t ↦
      Finset.mem_powerset.mp (h𝒮_sub s hps (hsplits_mem s t))
    rw [mcSRBPredictor_def, card_splits_not_mem_eq_of_not_mem hnot_s hsub_t]
    have hnot_t : ∀ t : Fin (𝒮 s).card, i ∉ splits s t := fun t hmem ↦ hnot_s (hsub_t t hmem)
    have hsum_t : (∑ t : Fin (𝒮 s).card, if i ∉ splits s t then μ (x i) (splits s t) else 0) =
        ∑ t : Fin (𝒮 s).card, μ (x i) (splits s t) :=
      Finset.sum_congr rfl fun t _ ↦ ite_eq_left_iff.mpr fun hmem ↦ absurd (hnot_t t) hmem
    rw [hsum_t, hsum_img (fun s₁ ↦ μ (x i) s₁), srbPredictor_def, PQDesign.condExpectQGivenS_def,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s₁ hs₁
    simp only [hq_unif s s₁ hps hs₁]
    split_ifs <;> ring

/-- Monte Carlo SRB probability unbiasedness `\eqref{unbiasMC}` (`designUnbiasML.tex:352-355`):
given representative training `\eqref{RT}` and an exchangeable Monte Carlo split family,
the expected Monte Carlo SRB predictor conditional on `i ∈ s₂` equals its expectation
conditional on `i ∉ s` (and both equal `E_{pq}[μ(x_i, s₁) | i ∉ s]`). -/
theorem mcSRBPredictor_unbiased_of_representative (d : PQDesign U) (x : U → X)
    (μ : X → Finset U → ℝ) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {T : ℕ}
    (splits : Ω → Finset U → Fin T → Finset U)
    (hexch : IsExchangeableSplitDesign d x μ w splits)
    (hrep : IsRepresentativeTraining d x μ) (i : U) :
    (∑ ω : Ω, w ω *
        d.condExpectPQGivenOOB i (fun _ s ↦ mcSRBPredictor (splits ω s) μ i (x i))) =
      ∑ ω : Ω, w ω *
        d.condExpectPQGivenOut i (fun _ s ↦ mcSRBPredictor (splits ω s) μ i (x i)) := by
  have hoob :
      (∑ ω : Ω, w ω *
          d.condExpectPQGivenOOB i (fun _ s ↦ mcSRBPredictor (splits ω s) μ i (x i))) =
        d.condExpectPQGivenOOB i (fun s₁ _ ↦ μ (x i) s₁) := by
    simp_rw [PQDesign.condExpectPQGivenOOB_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hps : 0 < d.p s
    · by_cases his : i ∈ s
      · have hinner : ∀ ω : Ω,
            w ω * (∑ s₁ ∈ s.powerset,
              if i ∈ s \ s₁ then
                d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
              else 0) =
            d.p s * (w ω * (d.condInclusionOOBGivenS i s *
              mcSRBPredictor (splits ω s) μ i (x i))) := by
          intro ω
          have hsum_eq :
              (∑ s₁ ∈ s.powerset,
                if i ∈ s \ s₁ then
                  d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
                else 0) =
              d.p s * (d.condInclusionOOBGivenS i s *
                mcSRBPredictor (splits ω s) μ i (x i)) := by
            rw [PQDesign.condInclusionOOBGivenS_def, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s₁ _
            by_cases hmem : i ∈ s \ s₁
            · simp only [hmem, ↓reduceIte, PQDesign.jointProb_def]
              ring
            · simp [hmem]
          rw [hsum_eq]
          ring
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun ω _ ↦ hinner ω, ← Finset.mul_sum,
          hexch.expect_oob_eq i s his hps, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s₁ _
        by_cases hmem : i ∈ s \ s₁
        · simp only [hmem, ↓reduceIte, PQDesign.jointProb_def]
          ring
        · simp [hmem]
      · have hnot : ∀ s₁ ∈ s.powerset, ¬ i ∈ s \ s₁ := fun s₁ _ hmem ↦
          his (Finset.mem_sdiff.mp hmem).1
        have hlhs : ∀ ω : Ω,
            w ω * (∑ s₁ ∈ s.powerset,
              if i ∈ s \ s₁ then
                d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
              else 0) = 0 := by
          intro ω
          have hz :
              (∑ s₁ ∈ s.powerset,
                if i ∈ s \ s₁ then
                  d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
                else 0) = 0 :=
            Finset.sum_eq_zero fun s₁ hs₁ ↦
              ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (hnot s₁ hs₁)
          rw [hz, mul_zero]
        have hrhs :
            (∑ s₁ ∈ s.powerset,
              if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0) = 0 :=
          Finset.sum_eq_zero fun s₁ hs₁ ↦
            ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (hnot s₁ hs₁)
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun ω _ ↦ hlhs ω, Finset.sum_const_zero, hrhs]
    · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
      have hj0 : ∀ s₁, d.jointProb s₁ s = 0 := fun s₁ ↦ by
        rw [PQDesign.jointProb_def, hp0, mul_zero]
      simp_rw [hj0]
      simp
  have hout :
      (∑ ω : Ω, w ω *
          d.condExpectPQGivenOut i (fun _ s ↦ mcSRBPredictor (splits ω s) μ i (x i))) =
        d.condExpectPQGivenOut i (fun s₁ _ ↦ μ (x i) s₁) := by
    simp_rw [PQDesign.condExpectPQGivenOut_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hnot_s : i ∉ s
    · by_cases hps : 0 < d.p s
      · have hq1 := d.sum_q_eq_one s hps
        have hinner : ∀ ω : Ω,
            w ω * (∑ s₁ ∈ s.powerset,
              if i ∉ s then
                d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
              else 0) =
            d.p s * (w ω * mcSRBPredictor (splits ω s) μ i (x i)) := by
          intro ω
          have hsum_eq :
              (∑ s₁ ∈ s.powerset,
                if i ∉ s then
                  d.jointProb s₁ s * mcSRBPredictor (splits ω s) μ i (x i)
                else 0) =
                d.p s * mcSRBPredictor (splits ω s) μ i (x i) := by
            simp_rw [hnot_s, not_false_eq_true, PQDesign.jointProb_def]
            simp only [↓reduceIte]
            rw [← Finset.sum_mul, ← Finset.sum_mul, hq1, one_mul, mul_comm]
          rw [hsum_eq]
          ring
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun ω _ ↦ hinner ω, ← Finset.mul_sum,
          hexch.expect_out_eq i s hnot_s hps]
        rw [srbPredictor_def, PQDesign.condExpectQGivenS_def, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s₁ _
        simp only [hnot_s, not_false_eq_true, ↓reduceIte, PQDesign.jointProb_def]
        ring
      · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
        have hj0 : ∀ s₁, d.jointProb s₁ s = 0 := fun s₁ ↦ by
          rw [PQDesign.jointProb_def, hp0, mul_zero]
        simp_rw [hj0]
        simp
    · simp [hnot_s]
  rw [hoob, hout, hrep i]

end MonteCarloSRB

/-! ### 3. Condition (M), Lemma 2, and Proposition 3 -/

section ConditionMAndOOBAccuracy

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- Conditional expectation `E_{pq}[g(s₁, s) | i ∉ s₁]` under the joint `pq`-design. -/
@[expose] noncomputable def condExpectPQGivenNotS1 (d : PQDesign U) (i : U)
    (g : Finset U → Finset U → ℝ) : ℝ :=
  (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s₁ then d.jointProb s₁ s * g s₁ s else 0) /
    d.probNotS1 i

/-- Definitional unfolding of `condExpectPQGivenNotS1`. -/
theorem condExpectPQGivenNotS1_def (d : PQDesign U) (i : U)
    (g : Finset U → Finset U → ℝ) :
    condExpectPQGivenNotS1 d i g =
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s₁ then d.jointProb s₁ s * g s₁ s else 0) /
        d.probNotS1 i := rfl

private lemma probNotS1_eq_sum_powerset (d : PQDesign U) (i : U) :
    d.probNotS1 i =
      ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s₁ then d.jointProb s₁ s else 0 := by
  rw [PQDesign.probNotS1_def]
  simp_rw [PQDesign.marginalF_def]
  rw [Finset.sum_filter]
  have hmove :
      (∑ s₁ : Finset U, if i ∉ s₁ then ∑ s : Finset U, d.jointProb s₁ s else 0) =
        ∑ s₁ : Finset U, ∑ s : Finset U, if i ∉ s₁ then d.jointProb s₁ s else 0 :=
    Finset.sum_congr rfl fun s₁ _ ↦ by split_ifs <;> simp
  rw [hmove, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_subset (Finset.subset_univ s.powerset)]
  intro s₁ _ hnot_pow
  have hnot_sub : ¬ s₁ ⊆ s := fun hsub ↦ hnot_pow (Finset.mem_powerset.mpr hsub)
  by_cases hi1 : i ∉ s₁
  · simp [hi1, d.jointProb_eq_zero_of_not_subset hnot_sub]
  · simp [hi1]

private lemma probNotS1_pos (d : PQDesign U) (i : U) : 0 < d.probNotS1 i := by
  rw [probNotS1_eq_sum_powerset]
  refine lt_of_lt_of_le (d.probOOB_pos' i) ?_
  rw [PQDesign.probOOB_def]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s₁ _ ↦ ?_
  by_cases hmem : i ∈ s \ s₁
  · have hnot : i ∉ s₁ := (Finset.mem_sdiff.mp hmem).2
    simp [hmem, hnot]
  · by_cases hnot : i ∉ s₁
    · simp [hmem, hnot, d.jointProb_nonneg s₁ s]
    · simp [hmem, hnot]

private lemma probNotS_eq_sum_powerset (d : PQDesign U) (i : U) :
    d.probNotS i =
      ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s then d.jointProb s₁ s else 0 := by
  rw [PQDesign.probNotS_def, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hnot : i ∉ s
  · by_cases hps : 0 < d.p s
    · simp only [hnot, not_false_eq_true, ↓reduceIte, PQDesign.jointProb_def, ← Finset.sum_mul,
        d.sum_q_eq_one s hps, one_mul]
    · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
      simp [PQDesign.jointProb_def, hp0]
  · simp [hnot]

private lemma condExpectPQGivenNotS1_const (d : PQDesign U) (i : U) (c : ℝ) :
    condExpectPQGivenNotS1 d i (fun _ _ ↦ c) = c := by
  rw [condExpectPQGivenNotS1_def]
  have hnum :
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s₁ then d.jointProb s₁ s * c else 0) =
        d.probNotS1 i * c := by
    rw [probNotS1_eq_sum_powerset, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s₁ _
    split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt (probNotS1_pos d i))]

private lemma condExpectPQGivenNotS1_sub (d : PQDesign U) (i : U)
    (g₁ g₂ : Finset U → Finset U → ℝ) :
    condExpectPQGivenNotS1 d i (fun s₁ s ↦ g₁ s₁ s - g₂ s₁ s) =
      condExpectPQGivenNotS1 d i g₁ - condExpectPQGivenNotS1 d i g₂ := by
  simp only [condExpectPQGivenNotS1_def, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s₁ _
  split_ifs <;> ring

private lemma condExpectPQGivenOOB_const (d : PQDesign U) (i : U) (c : ℝ) :
    d.condExpectPQGivenOOB i (fun _ _ ↦ c) = c := by
  rw [PQDesign.condExpectPQGivenOOB_def]
  have hnum :
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * c else 0) =
        d.probOOB i * c := by
    rw [PQDesign.probOOB_def, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s₁ _
    split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt (d.probOOB_pos' i))]

private lemma condExpectPQGivenOOB_sub (d : PQDesign U) (i : U)
    (g₁ g₂ : Finset U → Finset U → ℝ) :
    d.condExpectPQGivenOOB i (fun s₁ s ↦ g₁ s₁ s - g₂ s₁ s) =
      d.condExpectPQGivenOOB i g₁ - d.condExpectPQGivenOOB i g₂ := by
  simp only [PQDesign.condExpectPQGivenOOB_def, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s₁ _
  split_ifs <;> ring

private lemma condExpectPQGivenOut_const (d : PQDesign U) (i : U) (c : ℝ) :
    d.condExpectPQGivenOut i (fun _ _ ↦ c) = c := by
  rw [PQDesign.condExpectPQGivenOut_def]
  have hnum :
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s then d.jointProb s₁ s * c else 0) =
        d.probNotS i * c := by
    rw [probNotS_eq_sum_powerset, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s₁ _
    split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt (d.probNotS_pos i))]

private lemma condExpectPQGivenOut_sub (d : PQDesign U) (i : U)
    (g₁ g₂ : Finset U → Finset U → ℝ) :
    d.condExpectPQGivenOut i (fun s₁ s ↦ g₁ s₁ s - g₂ s₁ s) =
      d.condExpectPQGivenOut i g₁ - d.condExpectPQGivenOut i g₂ := by
  simp only [PQDesign.condExpectPQGivenOut_def, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s₁ _
  split_ifs <;> ring

/-- Regularity condition `(M)` (`designUnbiasML.tex:372-375`): for every unit `i ∈ U`, there is
a function `m_i` such that the conditional classification accuracy `α i s` given `i ∉ s₁`,
`i ∈ s₂`, and `i ∉ s` is `m_i(y_i, x_i, E_{pq}[μRing i s | ·])`. -/
@[expose] def SatisfiesConditionM (d : PQDesign U) (x : U → X) (y : U → Bool)
    (μRing : U → Finset U → ℝ) (α : U → Finset U → ℝ) : Prop :=
  ∀ i : U, ∃ m : Bool → X → ℝ → ℝ,
    condExpectPQGivenNotS1 d i (fun _ s ↦ α i s) =
      m (y i) (x i) (condExpectPQGivenNotS1 d i (fun _ s ↦ μRing i s)) ∧
    d.condExpectPQGivenOOB i (fun _ s ↦ α i s) =
      m (y i) (x i) (d.condExpectPQGivenOOB i (fun _ s ↦ μRing i s)) ∧
    d.condExpectPQGivenOut i (fun _ s ↦ α i s) =
      m (y i) (x i) (d.condExpectPQGivenOut i (fun _ s ↦ μRing i s))

/-- Definitional unfolding of `SatisfiesConditionM`. -/
theorem satisfiesConditionM_def (d : PQDesign U) (x : U → X) (y : U → Bool)
    (μRing : U → Finset U → ℝ) (α : U → Finset U → ℝ) :
    SatisfiesConditionM d x y μRing α =
      (∀ i : U, ∃ m : Bool → X → ℝ → ℝ,
        condExpectPQGivenNotS1 d i (fun _ s ↦ α i s) =
          m (y i) (x i) (condExpectPQGivenNotS1 d i (fun _ s ↦ μRing i s)) ∧
        d.condExpectPQGivenOOB i (fun _ s ↦ α i s) =
          m (y i) (x i) (d.condExpectPQGivenOOB i (fun _ s ↦ μRing i s)) ∧
        d.condExpectPQGivenOut i (fun _ s ↦ α i s) =
          m (y i) (x i) (d.condExpectPQGivenOut i (fun _ s ↦ μRing i s))) := rfl

/-- Equality `\eqref{M-pq}` (`designUnbiasML.tex:380-383`): under condition `(M)` and
`\eqref{unbiasMC}`, the expected classification accuracy conditional on `i ∈ s₂` equals
that conditional on `i ∉ s`. -/
theorem condExpect_eq_of_conditionM {d : PQDesign U} {x : U → X} {y : U → Bool}
    {μRing α : U → Finset U → ℝ} (hM : SatisfiesConditionM d x y μRing α)
    (hrep : ∀ i : U,
      d.condExpectPQGivenOOB i (fun _ s ↦ μRing i s) =
        d.condExpectPQGivenOut i (fun _ s ↦ μRing i s)) (i : U) :
    d.condExpectPQGivenOOB i (fun _ s ↦ α i s) =
      d.condExpectPQGivenOut i (fun _ s ↦ α i s) := by
  rcases hM i with ⟨m, _, hoob, hout⟩
  rw [hoob, hout, hrep i]

/-- Lemma 2 (`\label{lem:2}`, first part, `designUnbiasML.tex:388-390, 597-607`):
the randomized classifier `ŷ_i(s, u) = decide (u_i ≤ μRing i s)` with `u_i ~ Unif(0, 1)`,
whose conditional accuracy is `α i s = randomizedHitProb (y i) (μRing i s)`, satisfies
condition `(M)` for every `PQDesign d` and every predictor `μRing`. -/
theorem randomizedClassifier_satisfiesConditionM (d : PQDesign U) (x : U → X) (y : U → Bool)
    (μRing : U → Finset U → ℝ) :
    SatisfiesConditionM d x y μRing (fun i s ↦ randomizedHitProb (y i) (μRing i s)) := by
  intro i
  refine ⟨fun b _ p ↦ randomizedHitProb b p, ?_, ?_, ?_⟩
  · cases hy : y i
    · simp only [hy, randomizedHitProb_false, condExpectPQGivenNotS1_sub,
        condExpectPQGivenNotS1_const]
    · simp only [hy, randomizedHitProb_true]
  · cases hy : y i
    · simp only [hy, randomizedHitProb_false, condExpectPQGivenOOB_sub, condExpectPQGivenOOB_const]
    · simp only [hy, randomizedHitProb_true]
  · cases hy : y i
    · simp only [hy, randomizedHitProb_false, condExpectPQGivenOut_sub, condExpectPQGivenOut_const]
    · simp only [hy, randomizedHitProb_true]

/-- Corollary of Lemma 2 directly for the `Unif(0, 1)` Lebesgue integral accuracy when
`μRing i s ∈ [0, 1]`. -/
theorem integral_randomizedClassifier_satisfiesConditionM (d : PQDesign U) (x : U → X)
    (y : U → Bool) (μRing : U → Finset U → ℝ)
    (hbounds : ∀ i s, μRing i s ∈ Set.Icc (0 : ℝ) 1) :
    SatisfiesConditionM d x y μRing
      (fun i s ↦ ∫ u in Set.Icc (0 : ℝ) 1,
        if y i = decide (u ≤ μRing i s) then (1 : ℝ) else 0) := by
  have hfun :
      (fun i s ↦ ∫ u in Set.Icc (0 : ℝ) 1,
        if y i = decide (u ≤ μRing i s) then (1 : ℝ) else 0) =
      (fun i s ↦ randomizedHitProb (y i) (μRing i s)) := by
    ext i s
    exact integral_Icc_unit_randomizedHit (y i) (hbounds i s).1 (hbounds i s).2
  rw [hfun]
  exact randomizedClassifier_satisfiesConditionM d x y μRing

/-! #### Explicit counterexample on `Fin 3` for the second half of Lemma 2 -/

private noncomputable def srsThreeTwoP (s : Finset (Fin 3)) : ℝ :=
  if s.card = 2 then 1 / 3 else 0

private noncomputable def srsThreeTwoQ (s s₁ : Finset (Fin 3)) : ℝ :=
  if s.card = 2 ∧ s₁ ⊆ s ∧ s₁.card = 1 then 1 / 2 else 0

private lemma finset_fin3_eq_cases (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨
      s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ s <;>
  by_cases h1 : (1 : Fin 3) ∈ s <;>
  by_cases h2 : (2 : Fin 3) ∈ s
  · right; right; right; right; right; right; right
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · left
    ext x; fin_cases x <;> simp [h0, h1, h2]

private lemma sum_finset_fin3 (g : Finset (Fin 3) → ℝ) :
    (∑ s : Finset (Fin 3), g s) =
      g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finset_fin3_eq_cases s
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma sum_powerset_fin3 (s : Finset (Fin 3)) (f : Finset (Fin 3) → ℝ) :
    (∑ s₁ ∈ s.powerset, f s₁) =
      ∑ s₁ : Finset (Fin 3), if s₁ ⊆ s then f s₁ else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ s.powerset)]
  · apply Finset.sum_congr rfl
    intro s₁ hs₁
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_powerset.mp hs₁) hnot).symm
  · intro s₁ _ hnot
    have hnot_sub : ¬ s₁ ⊆ s := fun hsub ↦ hnot (Finset.mem_powerset.mpr hsub)
    exact ite_eq_right_iff.mpr fun hsub ↦ absurd hsub hnot_sub

private noncomputable def srsThreeTwoDesign : PQDesign (Fin 3) where
  p := srsThreeTwoP
  q := srsThreeTwoQ
  p_nonneg s := by
    dsimp [srsThreeTwoP]
    split_ifs <;> norm_num
  sum_p_eq_one := by
    rw [sum_finset_fin3]
    norm_num [srsThreeTwoP]
  q_nonneg s s₁ := by
    dsimp [srsThreeTwoQ]
    split_ifs <;> norm_num
  q_eq_zero_of_not_subset s s₁ hnot := by
    dsimp [srsThreeTwoQ]
    simp [hnot]
  sum_q_eq_one s hps := by
    dsimp [srsThreeTwoP] at hps
    have hcard : s.card = 2 := by
      by_contra hne
      simp [hne] at hps
    rcases finset_fin3_eq_cases s with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at hcard
    · rw [sum_powerset_fin3, sum_finset_fin3]
      norm_num [srsThreeTwoQ]
    · rw [sum_powerset_fin3, sum_finset_fin3]
      norm_num [srsThreeTwoQ]
    · rw [sum_powerset_fin3, sum_finset_fin3]
      norm_num [srsThreeTwoQ]
  pi_pos i := by
    fin_cases i <;>
    · rw [Finset.sum_filter, sum_finset_fin3]
      norm_num [srsThreeTwoP]
  pi_lt_one i := by
    fin_cases i <;>
    · rw [Finset.sum_filter, sum_finset_fin3]
      norm_num [srsThreeTwoP]
  probOOB_pos i := by
    fin_cases i <;>
    · rw [sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      norm_num [srsThreeTwoP, srsThreeTwoQ]

/-- Lemma 2 (`\label{lem:2}`, second part, `designUnbiasML.tex:389-390, 609-619`):
for any threshold `ψ ∈ (0, 1)`, there exists an explicit `PQDesign` (SRS(2) / SRS(1) on
`Fin 3`) and a predictor `μRing` satisfying representative training `\eqref{unbiasMC}` for
every unit `i`, such that the deterministic threshold classifier
`ŷ_i(s) = decide (ψ ≤ μRing i s)` fails condition `(M)`. -/
theorem deterministicClassifier_not_satisfiesConditionM {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (d : PQDesign (Fin 3)) (x : Fin 3 → Unit) (y : Fin 3 → Bool)
      (μRing : Fin 3 → Finset (Fin 3) → ℝ),
      (∀ i : Fin 3,
        d.condExpectPQGivenOOB i (fun _ s ↦ μRing i s) =
          d.condExpectPQGivenOut i (fun _ s ↦ μRing i s)) ∧
      ¬ SatisfiesConditionM d x y μRing
          (fun i s ↦ if y i = decide (ψ ≤ μRing i s) then (1 : ℝ) else 0) := by
  let δ : ℝ := (1 / 2 : ℝ) * min ψ (1 - ψ)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have hmin : 0 < min ψ (1 - ψ) := lt_min hψ.1 (sub_pos.mpr hψ.2)
    linarith
  have h02_01 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h12_01 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h12_02 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  let μ₀ : Finset (Fin 3) → ℝ := fun s ↦
    if s = {0, 1} then ψ - δ else if s = {0, 2} then ψ + δ else ψ
  let μRing : Fin 3 → Finset (Fin 3) → ℝ := fun i s ↦ if i = 0 then μ₀ s else ψ
  refine ⟨srsThreeTwoDesign, fun _ ↦ (), fun _ ↦ true, μRing, ?_, ?_⟩
  · intro i
    fin_cases i
    · change srsThreeTwoDesign.condExpectPQGivenOOB 0 (fun _ s ↦ μRing 0 s) =
          srsThreeTwoDesign.condExpectPQGivenOut 0 (fun _ s ↦ μRing 0 s)
      have hoob :
          srsThreeTwoDesign.condExpectPQGivenOOB 0 (fun _ s ↦ μRing 0 s) = ψ := by
        rw [PQDesign.condExpectPQGivenOOB_def, PQDesign.probOOB_def]
        dsimp [srsThreeTwoDesign]
        rw [sum_finset_fin3, sum_finset_fin3]
        simp_rw [sum_powerset_fin3, sum_finset_fin3]
        simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
          h02_01, h12_01, h12_02]
        norm_num
        linarith
      have hout :
          srsThreeTwoDesign.condExpectPQGivenOut 0 (fun _ s ↦ μRing 0 s) = ψ := by
        rw [PQDesign.condExpectPQGivenOut_def, PQDesign.probNotS_def]
        dsimp [srsThreeTwoDesign]
        rw [Finset.sum_filter, sum_finset_fin3, sum_finset_fin3]
        simp_rw [sum_powerset_fin3, sum_finset_fin3]
        simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
          h02_01, h12_01, h12_02]
        norm_num
        linarith
      rw [hoob, hout]
    · rw [PQDesign.condExpectPQGivenOOB_def, PQDesign.probOOB_def,
        PQDesign.condExpectPQGivenOut_def, PQDesign.probNotS_def]
      dsimp [srsThreeTwoDesign]
      rw [Finset.sum_filter, sum_finset_fin3, sum_finset_fin3, sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing]
      norm_num
    · rw [PQDesign.condExpectPQGivenOOB_def, PQDesign.probOOB_def,
        PQDesign.condExpectPQGivenOut_def, PQDesign.probNotS_def]
      dsimp [srsThreeTwoDesign]
      rw [Finset.sum_filter, sum_finset_fin3, sum_finset_fin3, sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing]
      norm_num
  · intro hM
    rcases hM 0 with ⟨m, _, hoob, hout⟩
    have hmu_oob :
        srsThreeTwoDesign.condExpectPQGivenOOB 0 (fun _ s ↦ μRing 0 s) = ψ := by
      rw [PQDesign.condExpectPQGivenOOB_def, PQDesign.probOOB_def]
      dsimp [srsThreeTwoDesign]
      rw [sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
        h02_01, h12_01, h12_02]
      norm_num
      linarith
    have hmu_out :
        srsThreeTwoDesign.condExpectPQGivenOut 0 (fun _ s ↦ μRing 0 s) = ψ := by
      rw [PQDesign.condExpectPQGivenOut_def, PQDesign.probNotS_def]
      dsimp [srsThreeTwoDesign]
      rw [Finset.sum_filter, sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
        h02_01, h12_01, h12_02]
      norm_num
      linarith
    have hlt : ¬ ψ ≤ ψ - δ := by linarith
    have hge1 : ψ ≤ ψ + δ := by linarith
    have hge2 : ψ ≤ ψ := le_refl ψ
    have halpha_oob :
        srsThreeTwoDesign.condExpectPQGivenOOB 0
          (fun _ s ↦ if true = decide (ψ ≤ μRing 0 s) then (1 : ℝ) else 0) = 1 / 2 := by
      rw [PQDesign.condExpectPQGivenOOB_def, PQDesign.probOOB_def]
      dsimp [srsThreeTwoDesign]
      rw [sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
        h02_01, h12_01, h12_02]
      norm_num [hlt, hge1, hge2]
    have halpha_out :
        srsThreeTwoDesign.condExpectPQGivenOut 0
          (fun _ s ↦ if true = decide (ψ ≤ μRing 0 s) then (1 : ℝ) else 0) = 1 := by
      rw [PQDesign.condExpectPQGivenOut_def, PQDesign.probNotS_def]
      dsimp [srsThreeTwoDesign]
      rw [Finset.sum_filter, sum_finset_fin3, sum_finset_fin3]
      simp_rw [sum_powerset_fin3, sum_finset_fin3]
      simp only [srsThreeTwoP, srsThreeTwoQ, PQDesign.jointProb_def, μRing, μ₀,
        h02_01, h12_01, h12_02]
      norm_num [hlt, hge1, hge2]
    rw [halpha_oob, hmu_oob] at hoob
    rw [halpha_out, hmu_out] at hout
    linarith

/-- Proposition 3 (`\label{OOB-cls}`, `designUnbiasML.tex:393-398, 623-636`):
when `q_{2i}(s) = Pr(i ∈ s₂ | s)` is invariant across samples `s ∋ i` with `p(s) > 0`
(so `E_p[α_i(s) | i ∈ s] = E_{pq}[α_i(s) | i ∈ s₂]`) and
`E_{pq}[α_i(s) | i ∈ s₂] = E_{pq}[α_i(s) | i ∉ s]`, the Horvitz-Thompson OOB accuracy
estimator `\eqref{cls-est}` is `pq`-unbiased for the out-of-sample accuracy count `\eqref{cls}`. -/
theorem oobAccuracyEstimator_isPQUnbiased (d : PQDesign U) (α : U → Finset U → ℝ)
    (hq2_const : ∀ i : U, ∃ c : ℝ, ∀ s : Finset U,
      i ∈ s → 0 < d.p s → d.condInclusionOOBGivenS i s = c)
    (hrep_alpha : ∀ i : U,
      d.condExpectPQGivenOOB i (fun _ s ↦ α i s) =
        d.condExpectPQGivenOut i (fun _ s ↦ α i s)) :
    d.expectP (fun s ↦ ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * α i s) =
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, α i s) := by
  have hlhs :
      d.expectP (fun s ↦ ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * α i s) =
        ∑ i : U, (1 - d.inclusionProbP i) * d.condExpectPQGivenOOB i (fun _ s ↦ α i s) := by
    rw [PQDesign.expectP_def]
    have hrew : ∀ s : Finset U,
        d.p s * (∑ i ∈ s, (1 / d.inclusionProbP i - 1) * α i s) =
          ∑ i : U, if i ∈ s then d.p s * ((1 / d.inclusionProbP i - 1) * α i s) else 0 := by
      intro s
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hnot
        simp [hnot]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rcases hq2_const i with ⟨c, hc⟩
    have hoob_den : d.probOOB i = c * d.inclusionProbP i := by
      rw [PQDesign.probOOB_def, PQDesign.inclusionProbP_def, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases his : i ∈ s
      · simp only [his]
        by_cases hps : 0 < d.p s
        · have hq2 : d.condInclusionOOBGivenS i s = c := hc s his hps
          have hsum :
              (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) =
                d.p s * d.condInclusionOOBGivenS i s := by
            rw [PQDesign.condInclusionOOBGivenS_def, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s₁ _
            by_cases hmem : i ∈ s \ s₁
            · simp only [hmem, ↓reduceIte, PQDesign.jointProb_def]
              ring
            · simp [hmem]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd trivial h), hsum, hq2]
          ring
        · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
          simp [PQDesign.jointProb_def, hp0]
      · have hnot : ∀ s₁ ∈ s.powerset, ¬ i ∈ s \ s₁ := fun s₁ _ hmem ↦
          his (Finset.mem_sdiff.mp hmem).1
        have hsum0 : (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) = 0 :=
          Finset.sum_eq_zero fun s₁ hs₁ ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (hnot s₁ hs₁)
        simp only [his, ↓reduceIte, hsum0, mul_zero]
    have hc_pos : 0 < c := by
      have hpos_prod : 0 < c * d.inclusionProbP i := hoob_den ▸ d.probOOB_pos' i
      exact pos_of_mul_pos_left hpos_prod (le_of_lt (d.inclusionProbP_pos i))
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hpi_ne : d.inclusionProbP i ≠ 0 := ne_of_gt (d.inclusionProbP_pos i)
    have hoob_num :
        (∑ s : Finset U, ∑ s₁ ∈ s.powerset,
          if i ∈ s \ s₁ then d.jointProb s₁ s * α i s else 0) =
          c * ∑ s : Finset U, if i ∈ s then d.p s * α i s else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases his : i ∈ s
      · simp only [his]
        by_cases hps : 0 < d.p s
        · have hq2 : d.condInclusionOOBGivenS i s = c := hc s his hps
          have hsum :
              (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * α i s else 0) =
                d.p s * d.condInclusionOOBGivenS i s * α i s := by
            rw [PQDesign.condInclusionOOBGivenS_def, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro s₁ _
            by_cases hmem : i ∈ s \ s₁
            · simp only [hmem, ↓reduceIte, PQDesign.jointProb_def]
              ring
            · simp [hmem]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd trivial h), hsum, hq2]
          ring
        · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
          simp [PQDesign.jointProb_def, hp0]
      · have hnot : ∀ s₁ ∈ s.powerset, ¬ i ∈ s \ s₁ := fun s₁ _ hmem ↦
          his (Finset.mem_sdiff.mp hmem).1
        have hsum0 :
            (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * α i s else 0) = 0 :=
          Finset.sum_eq_zero fun s₁ hs₁ ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (hnot s₁ hs₁)
        simp only [his, ↓reduceIte, hsum0, mul_zero]
    rw [PQDesign.condExpectPQGivenOOB_def, hoob_num, hoob_den]
    have hfactor :
        (∑ s : Finset U, if i ∈ s then d.p s * ((1 / d.inclusionProbP i - 1) * α i s) else 0) =
          (1 / d.inclusionProbP i - 1) *
            ∑ s : Finset U, if i ∈ s then d.p s * α i s else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring
    rw [hfactor]
    field_simp [hc_ne, hpi_ne]
  have hrhs :
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, α i s) =
        ∑ i : U, (1 - d.inclusionProbP i) * d.condExpectPQGivenOut i (fun _ s ↦ α i s) := by
    rw [PQDesign.expectP_def]
    have hrew : ∀ s : Finset U,
        d.p s * (∑ i ∈ Finset.univ \ s, α i s) =
          ∑ i : U, if i ∉ s then d.p s * α i s else 0 := by
      intro s
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ s))]
      · apply Finset.sum_congr rfl
        intro i hi
        have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
        simp [hnot]
      · intro i _ hnot_diff
        have his : i ∈ s := by
          by_contra hnot
          exact hnot_diff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
        simp [his]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hnot_ne : d.probNotS i ≠ 0 := ne_of_gt (d.probNotS_pos i)
    have hout_num :
        (∑ s : Finset U, ∑ s₁ ∈ s.powerset,
          if i ∉ s then d.jointProb s₁ s * α i s else 0) =
          ∑ s : Finset U, if i ∉ s then d.p s * α i s else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hnot : i ∉ s
      · by_cases hps : 0 < d.p s
        · simp_rw [hnot, not_false_eq_true, PQDesign.jointProb_def]
          simp only [↓reduceIte]
          rw [← Finset.sum_mul, ← Finset.sum_mul, d.sum_q_eq_one s hps, one_mul, mul_comm]
        · have hp0 : d.p s = 0 := le_antisymm (not_lt.mp hps) (d.p_nonneg s)
          simp [PQDesign.jointProb_def, hp0]
      · simp [hnot]
    rw [PQDesign.condExpectPQGivenOut_def, hout_num, ← d.probNotS_eq_one_sub i,
      mul_div_cancel₀ (∑ s : Finset U, if i ∉ s then d.p s * α i s else 0) hnot_ne]
  rw [hlhs, hrhs]
  apply Finset.sum_congr rfl
  intro i _
  rw [hrep_alpha i]

/-- Proposition 3 stated directly for a classifier `yHat : U → Finset U → Bool`
in terms of `oobAccuracyEstimator` and `outOfSampleAccuracyCount`. -/
theorem oobAccuracyEstimator_isPQUnbiased_classifier (d : PQDesign U) (y : U → Bool)
    (yHat : U → Finset U → Bool)
    (hq2_const : ∀ i : U, ∃ c : ℝ, ∀ s : Finset U,
      i ∈ s → 0 < d.p s → d.condInclusionOOBGivenS i s = c)
    (hrep_cls : ∀ i : U,
      d.condExpectPQGivenOOB i (fun _ s ↦ if y i = yHat i s then (1 : ℝ) else 0) =
        d.condExpectPQGivenOut i (fun _ s ↦ if y i = yHat i s then (1 : ℝ) else 0)) :
    d.expectP (fun s ↦ oobAccuracyEstimator d y (fun i ↦ yHat i s) s) =
      d.expectP (fun s ↦ outOfSampleAccuracyCount y (fun i ↦ yHat i s) s) := by
  simpa only [oobAccuracyEstimator_def, outOfSampleAccuracyCount_def] using
    oobAccuracyEstimator_isPQUnbiased d (fun i s ↦ if y i = yHat i s then (1 : ℝ) else 0)
      hq2_const hrep_cls

/-- Proposition 3 combined with condition `(M)` and `\eqref{unbiasMC}`
(`designUnbiasML.tex:393-398`). -/
theorem oobAccuracyEstimator_isPQUnbiased_of_conditionM (d : PQDesign U) (x : U → X)
    (y : U → Bool) (μRing α : U → Finset U → ℝ)
    (hq2_const : ∀ i : U, ∃ c : ℝ, ∀ s : Finset U,
      i ∈ s → 0 < d.p s → d.condInclusionOOBGivenS i s = c)
    (hM : SatisfiesConditionM d x y μRing α)
    (hrep : ∀ i : U,
      d.condExpectPQGivenOOB i (fun _ s ↦ μRing i s) =
        d.condExpectPQGivenOut i (fun _ s ↦ μRing i s)) :
    d.expectP (fun s ↦ ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * α i s) =
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, α i s) :=
  oobAccuracyEstimator_isPQUnbiased d α hq2_const (condExpect_eq_of_conditionM hM hrep)

end ConditionMAndOOBAccuracy

/-! ### 4. Section 5 Rao-Blackwellized accuracy indicator and Example 3 -/

/-- Rao-Blackwellized classification accuracy indicator `p_i` (`designUnbiasML.tex:437`):
`p_i = 1(y_i = 1) * ηRing + 1(y_i = 0) * (1 - ηRing)`. -/
@[expose] def raoBlackwellAccuracyIndicator (y : Bool) (ηRing : ℝ) : ℝ :=
  (if y then (1 : ℝ) else 0) * ηRing + (if ¬y then (1 : ℝ) else 0) * (1 - ηRing)

/-- Definitional unfolding of `raoBlackwellAccuracyIndicator`. -/
theorem raoBlackwellAccuracyIndicator_def (y : Bool) (ηRing : ℝ) :
    raoBlackwellAccuracyIndicator y ηRing =
      (if y then (1 : ℝ) else 0) * ηRing + (if ¬y then (1 : ℝ) else 0) * (1 - ηRing) := rfl

@[simp]
theorem raoBlackwellAccuracyIndicator_eq_randomizedHitProb (y : Bool) (ηRing : ℝ) :
    raoBlackwellAccuracyIndicator y ηRing = randomizedHitProb y ηRing := by
  cases y <;> simp [raoBlackwellAccuracyIndicator, randomizedHitProb]

/-- The Rao-Blackwellized indicator `p_i` equals the conditional expectation of
`1(y_i = decide (u_i ≤ ηRing))` over `u_i ~ Unif(0, 1)` whenever `ηRing ∈ [0, 1]`
(`designUnbiasML.tex:436-439`). -/
theorem raoBlackwellAccuracyIndicator_eq_expect (y : Bool) {ηRing : ℝ}
    (hη₀ : 0 ≤ ηRing) (hη₁ : ηRing ≤ 1) :
    raoBlackwellAccuracyIndicator y ηRing =
      ∫ u in Set.Icc (0 : ℝ) 1, (if y = decide (u ≤ ηRing) then (1 : ℝ) else 0) := by
  rw [raoBlackwellAccuracyIndicator_eq_randomizedHitProb,
    integral_Icc_unit_randomizedHit y hη₀ hη₁]

/-- Truncation (clamping) of a predicted probability to `[0, 1]`. -/
@[expose] def clampUnit (p : ℝ) : ℝ :=
  max 0 (min 1 p)

/-- Definitional unfolding of `clampUnit`. -/
theorem clampUnit_def (p : ℝ) : clampUnit p = max 0 (min 1 p) := rfl

/-- Example 3 (`designUnbiasML.tex:501-502`), first part: for `(y₁, y₂) = (true, false)` and
`(μ₁, μ₂) = (0.95, 0.07)`, any shift `(0.95 + ε, 0.07 + ε)` preserves the average randomized
classification accuracy `0.94`. -/
theorem example_inBounds_shift_accuracy_preserved (ε : ℝ) :
    (1 / 2 : ℝ) *
        (randomizedHitProb true (0.95 + ε) + randomizedHitProb false (0.07 + ε)) =
      0.94 := by
  simp only [randomizedHitProb_true, randomizedHitProb_false]
  ring

/-- Example 3 (`designUnbiasML.tex:501-502`), second part: when tuning produces out-of-bounds
probabilities `(1.04, 0.16)` and truncation to `[0, 1]` yields `(1, 0.16)`, the average
randomized classification accuracy drops from `0.94` to `0.92`. -/
theorem example_truncation_accuracy_drop :
    (1 / 2 : ℝ) *
        (randomizedHitProb true (clampUnit 1.04) + randomizedHitProb false (clampUnit 0.16)) =
      0.92 ∧
      (0.92 : ℝ) < 0.94 := by
  simp only [clampUnit, randomizedHitProb_true, randomizedHitProb_false]
  norm_num

end Papers.arxiv_2606_28795
