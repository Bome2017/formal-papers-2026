module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Stringology Based
   Cryptology", arXiv:2604.16669, https://arxiv.org/abs/2604.16669. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16669.Defs
public import Papers.arxiv_2604_16669.PatternAnalysis

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threat Model, Distinguishing Advantage, and Deviation Metric (`arXiv:2604.16669`)

Formal analysis of the SBC distinguishing threat model (§IV, `main.tex:201–213`, Equation (3)),
the feature-extraction pipeline (§V, Equations (4) and (6)), and the `L¹` pattern deviation metric
(Equation (7), `main.tex:384–386`).

## Main results

- `challengeWinProb_sub_half_abs`: exact equivalence `|Pr[win] - 1/2| = Adv_A / 2` between the
  challenge-oracle guessing game (§IV, `main.tex:204–207`) and distinguishing advantage (Eq. (3)).
- `deviationMetric_nonneg`, `deviationMetric_symm`, `deviationMetric_triangle`,
  `deviationMetric_eq_zero_iff`, `pmfDeviation_le_two`: metric axioms and `[0, 2]` range of the
  deviation metric `D` (Equation (7)).
- `distinguishingAdv_le_half_pmfDeviation`, `distinguishingAdv_bayesDistinguisher`: sharp
  total-variation upper bound `Adv_A(μc, μr) ≤ D(μc, μr) / 2` with equality achieved by the
  optimal Bayes distinguisher `bayesDistinguisher`.
- `pmfDeviation_map_le`, `distinguishingAdv_comp_featureMap_le`: data-processing inequality for
  SBC feature extraction maps `Φ` (Equation (4)).
- `windowPatternMarginal`, `windowPatternMarginal_uniform`, `sbcWindowDistinguisher`,
  `distinguishingAdv_sbcWindowDistinguisher`, `pmfDeviation_windowPatternMarginal_le`: explicit
  randomized SBC window distinguisher converting any expected length-`m` pattern deviation
  `D(E_c[f̂], u_m)` into exact distinguishing advantage `D(E_c[f̂], u_m) / 2 ≤ D(μc, U_n) / 2`.
-/

public section

namespace Papers.arxiv_2604_16669

open scoped BigOperators

/-! ### Finite `PMF` real-mass properties and `acceptProb` -/

/-- The real masses of a `PMF` on a finite type sum to `1`. -/
theorem sum_toReal_pmf {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have htsum : ∑ x : α, μ x = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x), htsum, ENNReal.toReal_one]

/-- Every `PMF` on a finite type induces a real probability distribution `IsProbDist`. -/
theorem isProbDist_pmf {α : Type*} [Fintype α] (μ : PMF α) :
    IsProbDist (fun x ↦ (μ x).toReal) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal_pmf μ⟩

/-- Finite-sum formula for `acceptProb μ A` on a finite domain `α`. -/
theorem acceptProb_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (A : α → PMF Bool) :
    acceptProb μ A = ∑ x : α, (μ x).toReal * (A x true).toReal := by
  rw [acceptProb_eq_toReal_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x) ((A x).apply_ne_top true))]
  refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg {α : Type*} (μ : PMF α) (A : α → PMF Bool) :
    0 ≤ acceptProb μ A := by
  rw [acceptProb_eq_toReal_bind]
  exact ENNReal.toReal_nonneg

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one {α : Type*} (μ : PMF α) (A : α → PMF Bool) :
    acceptProb μ A ≤ 1 := by
  rw [acceptProb_eq_toReal_bind]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (μ.bind A).coe_le_one true)

/-! ### Distinguishing advantage and challenge-oracle game (Equation (3), §IV) -/

/-- Distinguishing advantage is nonnegative. -/
theorem distinguishingAdv_nonneg {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    0 ≤ distinguishingAdv μc μr A := by
  rw [distinguishingAdv_eq_abs]
  exact abs_nonneg _

/-- Distinguishing advantage lies in `[0, 1]`. -/
theorem distinguishingAdv_le_one {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    distinguishingAdv μc μr A ≤ 1 := by
  rw [distinguishingAdv_eq_abs, abs_le]
  constructor <;> linarith [acceptProb_nonneg μc A, acceptProb_le_one μc A,
    acceptProb_nonneg μr A, acceptProb_le_one μr A]

/-- Distinguishing advantage is symmetric in the two distributions. -/
theorem distinguishingAdv_symm {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    distinguishingAdv μc μr A = distinguishingAdv μr μc A := by
  rw [distinguishingAdv_eq_abs, distinguishingAdv_eq_abs, abs_sub_comm]

/-- Identical distributions have zero distinguishing advantage against every adversary. -/
theorem distinguishingAdv_self {α : Type*} (μ : PMF α) (A : α → PMF Bool) :
    distinguishingAdv μ μ A = 0 := by
  simp [distinguishingAdv_eq_abs]

/-- Equivalence between the challenge-oracle winning probability (`main.tex:204–207`) and the
distinguishing advantage `Adv_A` (Equation (3), `main.tex:208–210`):
`|Pr[win] - 1/2| = Adv_A / 2`. -/
theorem challengeWinProb_sub_half_abs {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    |challengeWinProb μc μr A - 1 / 2| = distinguishingAdv μc μr A / 2 := by
  rw [challengeWinProb_eq, distinguishingAdv_eq_abs]
  have h : (acceptProb μc A + (1 - acceptProb μr A)) / 2 - 1 / 2 =
      (acceptProb μc A - acceptProb μr A) / 2 := by ring
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h, abs_div, h2]

/-! ### Metric properties of the deviation metric `D` (Equation (7)) -/

/-- The deviation metric `D` is nonnegative. -/
theorem deviationMetric_nonneg {α : Type*} [Fintype α] (fc fr : α → ℝ) :
    0 ≤ deviationMetric fc fr := by
  rw [deviationMetric_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The deviation metric `D` is symmetric. -/
theorem deviationMetric_symm {α : Type*} [Fintype α] (fc fr : α → ℝ) :
    deviationMetric fc fr = deviationMetric fr fc := by
  simp only [deviationMetric_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- The deviation of a distribution from itself is `0`. -/
theorem deviationMetric_self {α : Type*} [Fintype α] (f : α → ℝ) :
    deviationMetric f f = 0 := by
  simp [deviationMetric_eq_sum]

/-- The deviation metric `D` satisfies the triangle inequality. -/
theorem deviationMetric_triangle {α : Type*} [Fintype α] (f g h : α → ℝ) :
    deviationMetric f h ≤ deviationMetric f g + deviationMetric g h := by
  simp only [deviationMetric_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le (f x) (g x) (h x)

/-- The deviation metric `D(f_c, f_r)` vanishes if and only if `f_c = f_r`. -/
theorem deviationMetric_eq_zero_iff {α : Type*} [Fintype α] {fc fr : α → ℝ} :
    deviationMetric fc fr = 0 ↔ fc = fr := by
  rw [deviationMetric_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    funext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  · intro h x _
    simp [h]

/-- For any two probability distributions, `D(p, q) ≤ 2`. -/
theorem deviationMetric_le_two_of_isProbDist {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    deviationMetric p q ≤ 2 := by
  rw [deviationMetric_eq_sum]
  calc ∑ x : α, |p x - q x|
      ≤ ∑ x : α, (p x + q x) := Finset.sum_le_sum fun x _ ↦ by
        have h1 : |p x - q x| ≤ |p x| + |q x| := by
          simpa [sub_eq_add_neg] using abs_add_le (p x) (-q x)
        rwa [abs_of_nonneg (hp.nonneg x), abs_of_nonneg (hq.nonneg x)] at h1
    _ = (∑ x : α, p x) + ∑ x : α, q x := Finset.sum_add_distrib
    _ = 2 := by rw [hp.sum_eq_one, hq.sum_eq_one]; norm_num

private lemma pmfDeviation_eq_deviationMetric {α : Type*} [Fintype α] (μ ν : PMF α) :
    pmfDeviation μ ν = deviationMetric (fun x ↦ (μ x).toReal) (fun x ↦ (ν x).toReal) := by
  rw [pmfDeviation_eq_sum, deviationMetric_eq_sum]

/-- The `L¹` deviation between any two `PMF`s on a finite alphabet is at most `2`. -/
theorem pmfDeviation_le_two {α : Type*} [Fintype α] (μ ν : PMF α) :
    pmfDeviation μ ν ≤ 2 := by
  rw [pmfDeviation_eq_deviationMetric]
  exact deviationMetric_le_two_of_isProbDist (isProbDist_pmf μ) (isProbDist_pmf ν)

/-! ### Sharp total-variation bound and Bayes optimality (Equations (3) and (7)) -/

private lemma sum_pos_part_eq_half_deviation {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∑ x : α, p x = 1) (hq : ∑ x : α, q x = 1) :
    ∑ x ∈ Finset.univ.filter (fun x : α ↦ q x ≤ p x), (p x - q x) =
      deviationMetric p q / 2 := by
  classical
  set Ppos := Finset.univ.filter (fun x : α ↦ q x ≤ p x)
  set Pneg := Finset.univ.filter (fun x : α ↦ ¬ q x ≤ p x)
  have hzero : ∑ x : α, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hsplit_sub :
      ∑ x ∈ Ppos, (p x - q x) + ∑ x ∈ Pneg, (p x - q x) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hzero]
  have hsplit_abs :
      ∑ x ∈ Ppos, |p x - q x| + ∑ x ∈ Pneg, |p x - q x| = deviationMetric p q := by
    rw [deviationMetric_eq_sum, Finset.sum_filter_add_sum_filter_not]
  have hpos_eq : ∑ x ∈ Ppos, |p x - q x| = ∑ x ∈ Ppos, (p x - q x) :=
    Finset.sum_congr rfl fun x hx ↦
      abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
  have hneg_eq : ∑ x ∈ Pneg, |p x - q x| = - ∑ x ∈ Pneg, (p x - q x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : p x < q x := not_le.mp (Finset.mem_filter.mp hx).2
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  linarith

/-- Sharp total-variation bound linking Equation (3) and Equation (7): every probabilistic
adversary `A` has distinguishing advantage at most half the `L¹` deviation `D(μc, μr) / 2`. -/
theorem distinguishingAdv_le_half_pmfDeviation {α : Type*} [Fintype α]
    (μc μr : PMF α) (A : α → PMF Bool) :
    distinguishingAdv μc μr A ≤ pmfDeviation μc μr / 2 := by
  classical
  set p : α → ℝ := fun x ↦ (μc x).toReal
  set q : α → ℝ := fun x ↦ (μr x).toReal
  set w : α → ℝ := fun x ↦ (A x true).toReal
  have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ ENNReal.toReal_nonneg
  have hw1 : ∀ x, w x ≤ 1 := fun x ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (A x).coe_le_one true)
  have hdiff : acceptProb μc A - acceptProb μr A = ∑ x : α, (p x - q x) * w x := by
    rw [acceptProb_eq_sum, acceptProb_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  set Ppos := Finset.univ.filter (fun x : α ↦ q x ≤ p x)
  set Pneg := Finset.univ.filter (fun x : α ↦ ¬ q x ≤ p x)
  have hpos_half : ∑ x ∈ Ppos, (p x - q x) = pmfDeviation μc μr / 2 := by
    rw [pmfDeviation_eq_deviationMetric]
    exact sum_pos_part_eq_half_deviation (sum_toReal_pmf μc) (sum_toReal_pmf μr)
  have hzero : ∑ x ∈ Ppos, (p x - q x) + ∑ x ∈ Pneg, (p x - q x) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib,
      sum_toReal_pmf μc, sum_toReal_pmf μr, sub_self]
  have hneg_half : ∑ x ∈ Pneg, (p x - q x) = - (pmfDeviation μc μr / 2) := by linarith
  have hsplit :
      ∑ x : α, (p x - q x) * w x =
        ∑ x ∈ Ppos, (p x - q x) * w x + ∑ x ∈ Pneg, (p x - q x) * w x :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [distinguishingAdv_eq_abs, hdiff, hsplit, abs_le]
  constructor
  · have h1 : 0 ≤ ∑ x ∈ Ppos, (p x - q x) * w x :=
      Finset.sum_nonneg fun x hx ↦
        mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2) (hw0 x)
    have h2 : ∑ x ∈ Pneg, (p x - q x) ≤ ∑ x ∈ Pneg, (p x - q x) * w x :=
      Finset.sum_le_sum fun x hx ↦ by
        have hlt : p x - q x ≤ 0 := le_of_lt (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hx).2))
        nlinarith [hw1 x]
    linarith
  · have h1 : ∑ x ∈ Ppos, (p x - q x) * w x ≤ ∑ x ∈ Ppos, (p x - q x) :=
      Finset.sum_le_sum fun x hx ↦ by
        have hge : 0 ≤ p x - q x := sub_nonneg.mpr (Finset.mem_filter.mp hx).2
        nlinarith [hw1 x]
    have h2 : ∑ x ∈ Pneg, (p x - q x) * w x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦
        mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hx).2))) (hw0 x)
    linarith

/-- The optimal Bayes distinguisher `bayesDistinguisher μc μr` attains the exact upper bound
`Adv_{A*}(μc, μr) = D(μc, μr) / 2`. -/
theorem distinguishingAdv_bayesDistinguisher {α : Type*} [Fintype α]
    (μc μr : PMF α) :
    distinguishingAdv μc μr (bayesDistinguisher μc μr) = pmfDeviation μc μr / 2 := by
  classical
  have hdiff : acceptProb μc (bayesDistinguisher μc μr) -
      acceptProb μr (bayesDistinguisher μc μr) =
      ∑ x ∈ Finset.univ.filter (fun x : α ↦ (μr x).toReal ≤ (μc x).toReal),
        ((μc x).toReal - (μr x).toReal) := by
    rw [acceptProb_eq_sum, acceptProb_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [bayesDistinguisher_apply_true]
    have hiff : μr x ≤ μc x ↔ (μr x).toReal ≤ (μc x).toReal :=
      (ENNReal.toReal_le_toReal (μr.apply_ne_top x) (μc.apply_ne_top x)).symm
    by_cases h : (μr x).toReal ≤ (μc x).toReal
    · have h' : μr x ≤ μc x := hiff.mpr h
      simp [h, h']
    · have h' : ¬ μr x ≤ μc x := fun hc ↦ h (hiff.mp hc)
      simp [h, h']
  rw [distinguishingAdv_eq_abs, hdiff,
    sum_pos_part_eq_half_deviation (sum_toReal_pmf μc) (sum_toReal_pmf μr),
    abs_of_nonneg (div_nonneg (deviationMetric_nonneg _ _) zero_le_two),
    pmfDeviation_eq_deviationMetric]

/-! ### Data-processing inequality for SBC feature maps (Equation (4)) -/

/-- Pushforward of a `PMF` along any map `Φ` never increases the `L¹` deviation metric `D`. -/
theorem pmfDeviation_map_le {α β : Type*} [Fintype α] [Fintype β]
    (μc μr : PMF α) (Φ : α → β) :
    pmfDeviation (pmfMap Φ μc) (pmfMap Φ μr) ≤ pmfDeviation μc μr := by
  classical
  have hmap : ∀ (μ : PMF α) (y : β),
      ((pmfMap Φ μ) y).toReal = ∑ x ∈ Finset.univ.filter (fun x : α ↦ Φ x = y), (μ x).toReal := by
    intro μ y
    rw [pmfMap_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        split_ifs
        · exact μ.apply_ne_top x
        · exact ENNReal.zero_ne_top),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : Φ x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [pmfDeviation_eq_sum, pmfDeviation_eq_sum]
  calc ∑ y : β, |((pmfMap Φ μc) y).toReal - ((pmfMap Φ μr) y).toReal|
      = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x : α ↦ Φ x = y),
          ((μc x).toReal - (μr x).toReal)| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hmap μc y, hmap μr y, Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x : α ↦ Φ x = y),
          |(μc x).toReal - (μr x).toReal| :=
        Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |(μc x).toReal - (μr x).toReal| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Acceptance probability of a feature-based adversary `B ∘ Φ` equals acceptance probability of
`B` on the pushed-forward feature distribution `pmfMap Φ μ`. -/
theorem acceptProb_comp_featureMap {α β : Type*} (μ : PMF α) (Φ : α → β) (B : β → PMF Bool) :
    acceptProb μ (fun x ↦ B (Φ x)) = acceptProb (pmfMap Φ μ) B := by
  rw [acceptProb_eq_toReal_bind, acceptProb_eq_toReal_bind, pmfMap_bind]

/-- Distinguishing advantage of a feature-based adversary `B ∘ Φ` equals the distinguishing
advantage of `B` on the feature distributions `pmfMap Φ μc` and `pmfMap Φ μr`. -/
theorem distinguishingAdv_comp_featureMap_eq {α β : Type*} (μc μr : PMF α) (Φ : α → β)
    (B : β → PMF Bool) :
    distinguishingAdv μc μr (fun x ↦ B (Φ x)) =
      distinguishingAdv (pmfMap Φ μc) (pmfMap Φ μr) B := by
  rw [distinguishingAdv_eq_abs, distinguishingAdv_eq_abs,
    acceptProb_comp_featureMap μc Φ B, acceptProb_comp_featureMap μr Φ B]

/-- Data-processing chain for an SBC feature extractor `Φ : α → β` (Equation (4)): any adversary
operating only through `Φ` has advantage bounded by half the feature-level deviation, which is at
most half the sequence-level deviation. -/
theorem distinguishingAdv_comp_featureMap_le {α β : Type*} [Fintype α] [Fintype β]
    (μc μr : PMF α) (Φ : α → β) (B : β → PMF Bool) :
    distinguishingAdv μc μr (fun x ↦ B (Φ x)) ≤ pmfDeviation (pmfMap Φ μc) (pmfMap Φ μr) / 2 ∧
      pmfDeviation (pmfMap Φ μc) (pmfMap Φ μr) / 2 ≤ pmfDeviation μc μr / 2 := by
  refine ⟨?_, by linarith [pmfDeviation_map_le μc μr Φ]⟩
  rw [distinguishingAdv_comp_featureMap_eq]
  exact distinguishingAdv_le_half_pmfDeviation (pmfMap Φ μc) (pmfMap Φ μr) B

/-- For any keystream generator `G(K, N) → S` (Equation (1)) and any feature mapping
`Φ : {0, 1}^n → ℝ^d` (Equation (4)), every feature-based adversary `B` has distinguishing
advantage at most `D(G(K, N), U_n) / 2`. -/
theorem keystream_featureMap_distinguishingAdv_le {K N : Type*} {n d : ℕ}
    (G : K → N → BitSeq n) (μKN : PMF (K × N)) (Φ : FeatureMap n d)
    (B : (Fin d → ℝ) → PMF Bool) :
    distinguishingAdv (keystreamDist G μKN) (uniformBitSeqPMF n) (fun S ↦ B (Φ S)) ≤
      pmfDeviation (keystreamDist G μKN) (uniformBitSeqPMF n) / 2 :=
  distinguishingAdv_le_half_pmfDeviation (keystreamDist G μKN) (uniformBitSeqPMF n)
    (fun S ↦ B (Φ S))

/-! ### SBC single-window marginal distribution and constructive pattern distinguisher -/

/-- Marginal distribution on length-`m` patterns obtained by sampling `S ~ μ` and drawing a
uniformly random sliding window `S_{i : i+m-1}` (`i : Fin (n - m + 1)`). -/
noncomputable def windowPatternMarginal {n m : ℕ} (hm : m ≤ n) (μ : PMF (BitSeq n)) :
    PMF (BitSeq m) :=
  μ.bind fun S ↦ empiricalPatternPMF hm S

/-- The mass of `windowPatternMarginal hm μ` on pattern `P` is the exact expected normalized
pattern frequency `E_{S ~ μ}[f(P, S) / (n - m + 1)]`. -/
theorem toReal_windowPatternMarginal_apply {n m : ℕ} (hm : m ≤ n) (μ : PMF (BitSeq n))
    (P : BitSeq m) :
    (windowPatternMarginal hm μ P).toReal =
      ∑ S : BitSeq n, (μ S).toReal * normalizedPatternFreq hm S P := by
  rw [windowPatternMarginal, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun S _ ↦
      ENNReal.mul_ne_top (μ.apply_ne_top S) ((empiricalPatternPMF hm S).apply_ne_top P))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_empiricalPatternPMF]

/-- Under the uniform sequence distribution `U_n`, the random-window pattern marginal is exact
uniform `U_m` (`main.tex:147`). -/
theorem windowPatternMarginal_uniform {n m : ℕ} (hm : m ≤ n) :
    windowPatternMarginal hm (uniformBitSeqPMF n) = uniformBitSeqPMF m := by
  ext P
  have h1 : (windowPatternMarginal hm (uniformBitSeqPMF n) P).toReal =
      (uniformBitSeqPMF m P).toReal := by
    rw [toReal_windowPatternMarginal_apply, expected_normalizedPatternFreq_uniform hm P,
      toReal_uniformBitSeqPMF_apply]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((windowPatternMarginal hm (uniformBitSeqPMF n)).apply_ne_top P)
    ((uniformBitSeqPMF m).apply_ne_top P)).mp h1

/-- Expected pattern-distribution deviation never exceeds the full sequence-level deviation
`D(μc, μr)`. -/
theorem pmfDeviation_windowPatternMarginal_le {n m : ℕ} (hm : m ≤ n)
    (μc μr : PMF (BitSeq n)) :
    pmfDeviation (windowPatternMarginal hm μc) (windowPatternMarginal hm μr) ≤
      pmfDeviation μc μr := by
  rw [pmfDeviation_eq_sum, pmfDeviation_eq_sum]
  calc ∑ P : BitSeq m,
        |(windowPatternMarginal hm μc P).toReal - (windowPatternMarginal hm μr P).toReal|
      = ∑ P : BitSeq m,
          |∑ S : BitSeq n, ((μc S).toReal - (μr S).toReal) * normalizedPatternFreq hm S P| := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [toReal_windowPatternMarginal_apply, toReal_windowPatternMarginal_apply,
          ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun S _ ↦ by ring
    _ ≤ ∑ P : BitSeq m,
          ∑ S : BitSeq n,
            |((μc S).toReal - (μr S).toReal) * normalizedPatternFreq hm S P| :=
        Finset.sum_le_sum fun P _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S : BitSeq n,
          ∑ P : BitSeq m,
            |(μc S).toReal - (μr S).toReal| * normalizedPatternFreq hm S P := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (normalizedPatternFreq_nonneg hm S P)]
    _ = ∑ S : BitSeq n, |(μc S).toReal - (μr S).toReal| := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.mul_sum, sum_normalizedPatternFreq_eq_one hm S, mul_one]

/-- Constructive SBC pattern-based distinguisher: given a sequence `S ∈ {0, 1}^n`, sample a pattern
`P` from `empiricalPatternPMF hm S` (equivalently a uniform sliding window of `S`) and apply the
optimal Bayes test between the cipher pattern marginal and uniform `U_m`. -/
noncomputable def sbcWindowDistinguisher {n m : ℕ} (hm : m ≤ n) (μc : PMF (BitSeq n)) :
    BitSeq n → PMF Bool :=
  fun S ↦ (empiricalPatternPMF hm S).bind
    (bayesDistinguisher (windowPatternMarginal hm μc) (uniformBitSeqPMF m))

/-- The constructive SBC window distinguisher achieves exact distinguishing advantage equal to
half the expected length-`m` pattern deviation `D(E_c[f̂], U_m) / 2`. -/
theorem distinguishingAdv_sbcWindowDistinguisher {n m : ℕ} (hm : m ≤ n) (μc : PMF (BitSeq n)) :
    distinguishingAdv μc (uniformBitSeqPMF n) (sbcWindowDistinguisher hm μc) =
      pmfDeviation (windowPatternMarginal hm μc) (uniformBitSeqPMF m) / 2 := by
  have hbind : ∀ μ : PMF (BitSeq n),
      acceptProb μ (sbcWindowDistinguisher hm μc) =
        acceptProb (windowPatternMarginal hm μ)
          (bayesDistinguisher (windowPatternMarginal hm μc) (uniformBitSeqPMF m)) := by
    intro μ
    rw [acceptProb_eq_toReal_bind, acceptProb_eq_toReal_bind]
    dsimp only [sbcWindowDistinguisher, windowPatternMarginal]
    rw [PMF.bind_bind]
    rfl
  rw [distinguishingAdv_eq_abs, hbind μc, hbind (uniformBitSeqPMF n),
    windowPatternMarginal_uniform hm, ← distinguishingAdv_eq_abs]
  exact distinguishingAdv_bayesDistinguisher (windowPatternMarginal hm μc) (uniformBitSeqPMF m)

end Papers.arxiv_2604_16669
