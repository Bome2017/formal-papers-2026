module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV-B: The Binary Erasure Channel (BEC)

Formalizes Section IV-B of Hamdi Joudeh and Vincent Y. F. Tan, *"On the
Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity"*
(`arXiv:2610.05791v1`).

## Main declarations

- Column maxima, order-infinity Rényi capacity $C_\infty(W)$, optimal output distribution $Q^\star$,
  and maximum-likelihood output sets $\mathcal{Y}_x$ for the binary erasure channel:
  - `Papers.arxiv_2610_05791.colMax_binaryErasureChannel_some`,
    `Papers.arxiv_2610_05791.colMax_binaryErasureChannel_none`
  - `Papers.arxiv_2610_05791.sumColMax_binaryErasureChannel`,
    `Papers.arxiv_2610_05791.renyiCapacityInf_binaryErasureChannel`
  - `Papers.arxiv_2610_05791.toReal_optimalOutputPMF_binaryErasureChannel_some`,
    `Papers.arxiv_2610_05791.toReal_optimalOutputPMF_binaryErasureChannel_none`
  - `Papers.arxiv_2610_05791.mlOutputs_binaryErasureChannel`
- Direct failure of the equal-mass maximum-likelihood map condition:
  - `Papers.arxiv_2610_05791.isMLMap_binaryErasureChannel_some`
  - `Papers.arxiv_2610_05791.sum_indicator_colMax_binaryErasureChannel_of_isMLMap`
  - `Papers.arxiv_2610_05791.not_hasEqualMassMLMap_binaryErasureChannel`
- Complete parameterization of the endpoint-line minimizer set $\mathcal{M}$ by $\beta \in [0, 1]$
  and exact critical and threshold rates $R_\star < R^\star < \log 2$:
  - `Papers.arxiv_2610_05791.becMLInputPMF`, `Papers.arxiv_2610_05791.becMLChannel`
  - `Papers.arxiv_2610_05791.becMLPair_mem_mlMinimizerSet`,
    `Papers.arxiv_2610_05791.mem_mlMinimizerSet_binaryErasureChannel_iff`
  - `Papers.arxiv_2610_05791.channelMutualInfoNat_becMLPair_half`,
    `Papers.arxiv_2610_05791.channelMutualInfoNat_becMLPair_one`,
    `Papers.arxiv_2610_05791.channelMutualInfoNat_becMLPair_zero`
  - `Papers.arxiv_2610_05791.channelMutualInfoNat_becMLPair_bounds`
  - `Papers.arxiv_2610_05791.lowerCriticalRate_binaryErasureChannel`,
    `Papers.arxiv_2610_05791.upperThresholdRate_binaryErasureChannel`
  - `Papers.arxiv_2610_05791.lowerCriticalRate_lt_upperThresholdRate_binaryErasureChannel`,
    `Papers.arxiv_2610_05791.upperThresholdRate_binaryErasureChannel_lt_log_two`
- Exact Omura strong converse exponent and strictly positive gap at $R = \log 2$:
  - `Papers.arxiv_2610_05791.omuraExponent_binaryErasureChannel_log_two`,
    `Papers.arxiv_2610_05791.omuraExponentReal_binaryErasureChannel_log_two`
  - `Papers.arxiv_2610_05791.omura_dueckKorner_gap_binaryErasureChannel_log_two`,
    `Papers.arxiv_2610_05791.omura_dueckKorner_gap_binaryErasureChannel_log_two_pos`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

private lemma pmf_ext_toReal {α : Type*} {p q : PMF α}
    (h : ∀ x, (p x).toReal = (q x).toReal) : p = q := by
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp (h x)

private lemma sum_option_bool {M : Type*} [AddCommMonoid M] (f : Option Bool → M) :
    (∑ y : Option Bool, f y) = f none + f (some false) + f (some true) := by
  rw [Fintype.sum_option, Fintype.sum_bool, add_comm (f (some true)), add_assoc]

/-! ### Part 1: Column maxima, $C_\infty(W)$, $Q^\star$, and $\mathcal{Y}_x$ -/

/-- For the binary erasure channel with erasure probability $\epsilon \in [0, 1]$, the column
maximum at each non-erasure output `some b` is $1 - \epsilon$ (Section IV-B, line 554). -/
@[simp, grind =]
theorem colMax_binaryErasureChannel_some
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) :
    colMax (binaryErasureChannel ε hε0 hε1) (some b) = 1 - ε := by
  obtain ⟨x, hx⟩ := exists_toReal_apply_eq_colMax (binaryErasureChannel ε hε0 hε1) (some b)
  have hle : 1 - ε ≤ colMax (binaryErasureChannel ε hε0 hε1) (some b) := by
    have h1 := toReal_apply_le_colMax (binaryErasureChannel ε hε0 hε1) b (some b)
    rw [toReal_binaryErasureChannel_apply_some] at h1
    simpa using h1
  have hge : colMax (binaryErasureChannel ε hε0 hε1) (some b) ≤ 1 - ε := by
    rw [← hx, toReal_binaryErasureChannel_apply_some]
    split_ifs <;> linarith
  linarith

/-- For the binary erasure channel with erasure probability $\epsilon \in [0, 1]$, the column
maximum at the erasure output `none` is $\epsilon$ (Section IV-B, line 554). -/
@[simp, grind =]
theorem colMax_binaryErasureChannel_none
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    colMax (binaryErasureChannel ε hε0 hε1) none = ε := by
  obtain ⟨x, hx⟩ := exists_toReal_apply_eq_colMax (binaryErasureChannel ε hε0 hε1) none
  rw [← hx, toReal_binaryErasureChannel_apply_none]

/-- The sum of column maxima for the binary erasure channel is $2 - \epsilon$
(Section IV-B, line 554). -/
@[simp, grind =]
theorem sumColMax_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    sumColMax (binaryErasureChannel ε hε0 hε1) = 2 - ε := by
  rw [sumColMax_def, sum_option_bool, colMax_binaryErasureChannel_none,
    colMax_binaryErasureChannel_some, colMax_binaryErasureChannel_some]
  ring

/-- The order-infinity Rényi capacity of the binary erasure channel is
$C_\infty(W) = \log(2 - \epsilon)$ (Section IV-B, line 554). -/
@[simp, grind =]
theorem renyiCapacityInf_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    renyiCapacityInf (binaryErasureChannel ε hε0 hε1) = Real.log (2 - ε) := by
  rw [renyiCapacityInf_def, sumColMax_binaryErasureChannel]

/-- Optimal output distribution $Q^\star(\mathrm{some}\;b) = \frac{1 - \epsilon}{2 - \epsilon}$ for
the binary erasure channel (Section IV-B, line 554). -/
@[grind =]
theorem toReal_optimalOutputPMF_binaryErasureChannel_some
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) :
    (optimalOutputPMF (binaryErasureChannel ε hε0 hε1) (some b)).toReal =
      (1 - ε) / (2 - ε) := by
  rw [toReal_optimalOutputPMF_eq_div, colMax_binaryErasureChannel_some,
    sumColMax_binaryErasureChannel]

/-- Optimal output distribution $Q^\star(\mathrm{none}) = \frac{\epsilon}{2 - \epsilon}$ for the
binary erasure channel (Section IV-B, line 554). -/
@[grind =]
theorem toReal_optimalOutputPMF_binaryErasureChannel_none
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (optimalOutputPMF (binaryErasureChannel ε hε0 hε1) none).toReal =
      ε / (2 - ε) := by
  rw [toReal_optimalOutputPMF_eq_div, colMax_binaryErasureChannel_none,
    sumColMax_binaryErasureChannel]

/-- For $\epsilon \in [0, 1)$, the maximum-likelihood output set for input $x \in \mathrm{Bool}$ of
the binary erasure channel is $\mathcal{Y}_x = \{\mathrm{some}\;x, \mathrm{none}\}$
(Section IV-B, line 554). -/
theorem mlOutputs_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) (x : Bool) :
    mlOutputs (binaryErasureChannel ε hε0 hε1) x = {some x, none} := by
  ext y
  rw [mem_mlOutputs_iff]
  cases y with
  | none =>
    rw [toReal_binaryErasureChannel_apply_none, colMax_binaryErasureChannel_none]
    simp
  | some b =>
    rw [toReal_binaryErasureChannel_apply_some, colMax_binaryErasureChannel_some]
    cases x <;> cases b <;> simp <;> linarith

/-! ### Part 2: Direct failure of the equal-mass condition -/

/-- Every maximum-likelihood map $\phi : \mathrm{Option}\;\mathrm{Bool} \to \mathrm{Bool}$ for the
binary erasure channel with $\epsilon < 1$ maps each non-erasure output `some b` to `b`
(Section IV-B, line 574). -/
theorem isMLMap_binaryErasureChannel_some
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1)
    {φ : Option Bool → Bool} (hφ : IsMLMap (binaryErasureChannel ε hε0 hε1) φ) (b : Bool) :
    φ (some b) = b := by
  have h : some b ∈ mlOutputs (binaryErasureChannel ε hε0 hε1) (φ (some b)) := by
    rw [mem_mlOutputs_iff]
    exact isMLMap_iff.mp hφ (some b)
  rw [mlOutputs_binaryErasureChannel ε hε0 hε1 hε_lt (φ (some b))] at h
  rcases h with h | h
  · exact (Option.some.inj h).symm
  · cases h

/-- For any maximum-likelihood map $\phi$ of the binary erasure channel with $\epsilon < 1$, the
decoding class containing `none` (input $\phi(\mathrm{none})$) has total column-maximum weight $1$,
while the complementary decoding class (input $\neg \phi(\mathrm{none})$) has total column-maximum
weight $1 - \epsilon$ (Section IV-B, line 574). -/
theorem sum_indicator_colMax_binaryErasureChannel_of_isMLMap
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1)
    {φ : Option Bool → Bool} (hφ : IsMLMap (binaryErasureChannel ε hε0 hε1) φ) :
    (∑ y : Option Bool,
        ({y' : Option Bool | φ y' = φ none}.indicator
          (colMax (binaryErasureChannel ε hε0 hε1)) y)) = 1 ∧
      (∑ y : Option Bool,
        ({y' : Option Bool | φ y' = !φ none}.indicator
          (colMax (binaryErasureChannel ε hε0 hε1)) y)) = 1 - ε := by
  have hfalse : φ (some false) = false :=
    isMLMap_binaryErasureChannel_some hε0 hε1 hε_lt hφ false
  have htrue : φ (some true) = true :=
    isMLMap_binaryErasureChannel_some hε0 hε1 hε_lt hφ true
  rw [sum_option_bool, sum_option_bool]
  cases hnone : φ none <;>
    simp [Set.indicator, hfalse, htrue, hnone, colMax_binaryErasureChannel_none,
      colMax_binaryErasureChannel_some]

/-- For every $\epsilon \in (0, 1)$, the binary erasure channel has no equal-mass
maximum-likelihood map (Section IV-B, line 574). -/
theorem not_hasEqualMassMLMap_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ¬ HasEqualMassMLMap (binaryErasureChannel ε hε0 hε1) := by
  rw [hasEqualMassMLMap_def]
  rintro ⟨φ, hφ⟩
  rw [isEqualMassMLMap_iff] at hφ
  rcases hφ with ⟨hφ_ml, hφ_eq⟩
  have h1 := (sum_indicator_colMax_binaryErasureChannel_of_isMLMap hε0 hε1 hε_lt hφ_ml).1
  have h2 := hφ_eq (φ none)
  rw [h1, exp_renyiCapacityInf, sumColMax_binaryErasureChannel, Fintype.card_bool,
    Nat.cast_ofNat] at h2
  linarith

/-! ### Part 3: Parameterization of $\mathcal{M}$ by $\beta \in [0, 1]$ and rate thresholds -/

private lemma bec_row_false_pos {ε β : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) :
    0 < 1 - ε + β * ε := by
  nlinarith

private lemma bec_row_true_pos {ε β : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ1 : β ≤ 1) :
    0 < 1 - β * ε := by
  nlinarith

private lemma bec_two_sub_pos {ε : ℝ} (hε_lt : ε < 1) : 0 < 2 - ε := by
  linarith

/-- Normalization of the weights of `becMLInputPMF`. -/
lemma becMLInputPMF_sum_eq_one
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑ x : Bool,
      ENNReal.ofReal (if x then (1 - β * ε) / (2 - ε) else (1 - ε + β * ε) / (2 - ε)) = 1 := by
  rw [Fintype.sum_bool]
  have h0 : 0 ≤ (1 - β * ε) / (2 - ε) :=
    div_nonneg (bec_row_true_pos hε0 hε_lt hβ1).le (bec_two_sub_pos hε_lt).le
  have h1 : 0 ≤ (1 - ε + β * ε) / (2 - ε) :=
    div_nonneg (bec_row_false_pos hε0 hε_lt hβ0).le (bec_two_sub_pos hε_lt).le
  have hsum : (1 - β * ε) / (2 - ε) + (1 - ε + β * ε) / (2 - ε) = 1 := by
    have hne : 2 - ε ≠ 0 := (bec_two_sub_pos hε_lt).ne'
    rw [← add_div]
    have hnum : 1 - β * ε + (1 - ε + β * ε) = 2 - ε := by ring
    rw [hnum, div_self hne]
  simp only [ite_true, Bool.false_eq_true, ite_false, ← ENNReal.ofReal_add h0 h1, hsum,
    ENNReal.ofReal_one]

/-- Input distribution $P_\beta \in \mathrm{PMF}(\mathrm{Bool})$ in the endpoint-line minimizer set
$\mathcal{M}$ of the binary erasure channel for $\beta \in [0, 1]$, assigning mass
$\frac{1 - \epsilon + \beta \epsilon}{2 - \epsilon}$ to `false` and
$\frac{1 - \beta \epsilon}{2 - \epsilon}$ to `true` (Section IV-B, lines 556–563). -/
def becMLInputPMF (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF Bool :=
  PMF.ofFintype
    (fun x : Bool ↦
      ENNReal.ofReal (if x then (1 - β * ε) / (2 - ε) else (1 - ε + β * ε) / (2 - ε)))
    (becMLInputPMF_sum_eq_one ε β hε0 hε_lt hβ0 hβ1)

/-- Definitional unfolding of `becMLInputPMF`. -/
lemma becMLInputPMF_def (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 =
      PMF.ofFintype
        (fun x : Bool ↦
          ENNReal.ofReal (if x then (1 - β * ε) / (2 - ε) else (1 - ε + β * ε) / (2 - ε)))
        (becMLInputPMF_sum_eq_one ε β hε0 hε_lt hβ0 hβ1) := by rfl

/-- Real probability mass of `becMLInputPMF` at `false`. -/
@[simp, grind =]
theorem toReal_becMLInputPMF_false
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 false).toReal = (1 - ε + β * ε) / (2 - ε) := by
  have h1 : 0 ≤ (1 - ε + β * ε) / (2 - ε) :=
    div_nonneg (bec_row_false_pos hε0 hε_lt hβ0).le (bec_two_sub_pos hε_lt).le
  change (ENNReal.ofReal ((1 - ε + β * ε) / (2 - ε))).toReal = _
  exact ENNReal.toReal_ofReal h1

/-- Real probability mass of `becMLInputPMF` at `true`. -/
@[simp, grind =]
theorem toReal_becMLInputPMF_true
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 true).toReal = (1 - β * ε) / (2 - ε) := by
  have h0 : 0 ≤ (1 - β * ε) / (2 - ε) :=
    div_nonneg (bec_row_true_pos hε0 hε_lt hβ1).le (bec_two_sub_pos hε_lt).le
  change (ENNReal.ofReal ((1 - β * ε) / (2 - ε))).toReal = _
  exact ENNReal.toReal_ofReal h0

/-- Normalization of the conditional transition probabilities of `becMLChannel`. -/
lemma becMLChannel_sum_eq_one
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : Bool) :
    ∑ y : Option Bool,
      ENNReal.ofReal
        (if x then
          match y with
          | none => ((1 - β) * ε) / (1 - β * ε)
          | some true => (1 - ε) / (1 - β * ε)
          | some false => 0
        else
          match y with
          | none => (β * ε) / (1 - ε + β * ε)
          | some false => (1 - ε) / (1 - ε + β * ε)
          | some true => 0) = 1 := by
  rw [sum_option_bool]
  cases x
  · have hd : 0 < 1 - ε + β * ε := bec_row_false_pos hε0 hε_lt hβ0
    have ha : 0 ≤ (β * ε) / (1 - ε + β * ε) :=
      div_nonneg (mul_nonneg hβ0 hε0) hd.le
    have hb : 0 ≤ (1 - ε) / (1 - ε + β * ε) :=
      div_nonneg (by linarith) hd.le
    simp only [Bool.false_eq_true, ite_false, ENNReal.ofReal_zero, add_zero,
      ← ENNReal.ofReal_add ha hb]
    have hsum : (β * ε) / (1 - ε + β * ε) + (1 - ε) / (1 - ε + β * ε) = 1 := by
      rw [← add_div, add_comm (β * ε) (1 - ε), div_self hd.ne']
    rw [hsum, ENNReal.ofReal_one]
  · have hd : 0 < 1 - β * ε := bec_row_true_pos hε0 hε_lt hβ1
    have ha : 0 ≤ ((1 - β) * ε) / (1 - β * ε) :=
      div_nonneg (mul_nonneg (by linarith) hε0) hd.le
    have hb : 0 ≤ (1 - ε) / (1 - β * ε) :=
      div_nonneg (by linarith) hd.le
    simp only [ite_true, ENNReal.ofReal_zero, add_zero,
      ← ENNReal.ofReal_add ha hb]
    have hsum : ((1 - β) * ε) / (1 - β * ε) + (1 - ε) / (1 - β * ε) = 1 := by
      rw [← add_div]
      have hnum : (1 - β) * ε + (1 - ε) = 1 - β * ε := by ring
      rw [hnum, div_self hd.ne']
    rw [hsum, ENNReal.ofReal_one]

/-- Auxiliary channel
$V_\beta : \mathrm{DiscreteChannel}\;\mathrm{Bool}\;(\mathrm{Option}\;\mathrm{Bool})$
in the endpoint-line minimizer set $\mathcal{M}$ of the binary erasure channel for
$\beta \in [0, 1]$ (Section IV-B, lines 556–563). -/
def becMLChannel (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    DiscreteChannel Bool (Option Bool) :=
  fun x ↦
    PMF.ofFintype
      (fun y : Option Bool ↦
        ENNReal.ofReal
          (if x then
            match y with
            | none => ((1 - β) * ε) / (1 - β * ε)
            | some true => (1 - ε) / (1 - β * ε)
            | some false => 0
          else
            match y with
            | none => (β * ε) / (1 - ε + β * ε)
            | some false => (1 - ε) / (1 - ε + β * ε)
            | some true => 0))
      (becMLChannel_sum_eq_one ε β hε0 hε_lt hβ0 hβ1 x)

/-- Definitional unfolding of `becMLChannel`. -/
lemma becMLChannel_def (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    becMLChannel ε β hε0 hε_lt hβ0 hβ1 =
      fun x ↦
        PMF.ofFintype
          (fun y : Option Bool ↦
            ENNReal.ofReal
              (if x then
                match y with
                | none => ((1 - β) * ε) / (1 - β * ε)
                | some true => (1 - ε) / (1 - β * ε)
                | some false => 0
              else
                match y with
                | none => (β * ε) / (1 - ε + β * ε)
                | some false => (1 - ε) / (1 - ε + β * ε)
                | some true => 0))
          (becMLChannel_sum_eq_one ε β hε0 hε_lt hβ0 hβ1 x) := by rfl

/-- Real transition probability `(becMLChannel ε β ... false y).toReal`. -/
@[simp, grind =]
theorem toReal_becMLChannel_false
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Option Bool) :
    (becMLChannel ε β hε0 hε_lt hβ0 hβ1 false y).toReal =
      match y with
      | none => (β * ε) / (1 - ε + β * ε)
      | some false => (1 - ε) / (1 - ε + β * ε)
      | some true => 0 := by
  have hd : 0 < 1 - ε + β * ε := bec_row_false_pos hε0 hε_lt hβ0
  cases y with
  | none =>
    change (ENNReal.ofReal ((β * ε) / (1 - ε + β * ε))).toReal = _
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hβ0 hε0) hd.le)
  | some b =>
    cases b
    · change (ENNReal.ofReal ((1 - ε) / (1 - ε + β * ε))).toReal = _
      exact ENNReal.toReal_ofReal (div_nonneg (by linarith) hd.le)
    · change (ENNReal.ofReal 0).toReal = 0
      simp

/-- Real transition probability `(becMLChannel ε β ... true y).toReal`. -/
@[simp, grind =]
theorem toReal_becMLChannel_true
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Option Bool) :
    (becMLChannel ε β hε0 hε_lt hβ0 hβ1 true y).toReal =
      match y with
      | none => ((1 - β) * ε) / (1 - β * ε)
      | some true => (1 - ε) / (1 - β * ε)
      | some false => 0 := by
  have hd : 0 < 1 - β * ε := bec_row_true_pos hε0 hε_lt hβ1
  cases y with
  | none =>
    change (ENNReal.ofReal (((1 - β) * ε) / (1 - β * ε))).toReal = _
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by linarith) hε0) hd.le)
  | some b =>
    cases b
    · change (ENNReal.ofReal 0).toReal = 0
      simp
    · change (ENNReal.ofReal ((1 - ε) / (1 - β * ε))).toReal = _
      exact ENNReal.toReal_ofReal (div_nonneg (by linarith) hd.le)

/-- Joint distribution probabilities $P_\beta(x) V_\beta(y \mid x)$ on the row `x = false`
(Section IV-B, lines 557–562). -/
theorem mul_toReal_becMLPair_false
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Option Bool) :
    (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 false).toReal *
        (becMLChannel ε β hε0 hε_lt hβ0 hβ1 false y).toReal =
      match y with
      | none => (β * ε) / (2 - ε)
      | some false => (1 - ε) / (2 - ε)
      | some true => 0 := by
  have hd : 1 - ε + β * ε ≠ 0 := (bec_row_false_pos hε0 hε_lt hβ0).ne'
  rw [toReal_becMLInputPMF_false, toReal_becMLChannel_false]
  cases y with
  | none =>
    rw [div_mul_div_comm, mul_comm (1 - ε + β * ε), mul_div_mul_right _ _ hd]
  | some b =>
    cases b
    · rw [div_mul_div_comm, mul_comm (1 - ε + β * ε), mul_div_mul_right _ _ hd]
    · ring

/-- Joint distribution probabilities $P_\beta(x) V_\beta(y \mid x)$ on the row `x = true`
(Section IV-B, lines 557–562). -/
theorem mul_toReal_becMLPair_true
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Option Bool) :
    (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 true).toReal *
        (becMLChannel ε β hε0 hε_lt hβ0 hβ1 true y).toReal =
      match y with
      | none => ((1 - β) * ε) / (2 - ε)
      | some true => (1 - ε) / (2 - ε)
      | some false => 0 := by
  have hd : 1 - β * ε ≠ 0 := (bec_row_true_pos hε0 hε_lt hβ1).ne'
  rw [toReal_becMLInputPMF_true, toReal_becMLChannel_true]
  cases y with
  | none =>
    rw [div_mul_div_comm, mul_comm (1 - β * ε), mul_div_mul_right _ _ hd]
  | some b =>
    cases b
    · ring
    · rw [div_mul_div_comm, mul_comm (1 - β * ε), mul_div_mul_right _ _ hd]

/-- For every $\beta \in [0, 1]$, the output marginal of `(becMLInputPMF, becMLChannel)` is
$Q^\star = \mathrm{optimalOutputPMF}\;W$ (Section IV-B, line 564). -/
@[simp]
theorem channelOutputPMF_becMLPair
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    channelOutputPMF
        (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1)
        (becMLChannel ε β hε0 hε_lt hβ0 hβ1) =
      optimalOutputPMF (binaryErasureChannel ε hε0 hε1) := by
  apply pmf_ext_toReal
  intro y
  rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, mul_toReal_becMLPair_true,
    mul_toReal_becMLPair_false]
  cases y with
  | none =>
    rw [toReal_optimalOutputPMF_binaryErasureChannel_none]
    ring
  | some b =>
    cases b <;>
    · rw [toReal_optimalOutputPMF_binaryErasureChannel_some]
      ring

/-- For every $\beta \in [0, 1]$, `(becMLInputPMF ε β ..., becMLChannel ε β ...)` belongs to the
endpoint-line minimizer set $\mathcal{M}$ of the binary erasure channel
(Section IV-B, lines 556–564). -/
theorem becMLPair_mem_mlMinimizerSet
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1, becMLChannel ε β hε0 hε_lt hβ0 hβ1) ∈
      mlMinimizerSet (binaryErasureChannel ε hε0 hε1) := by
  rw [mem_mlMinimizerSet_iff]
  refine ⟨channelOutputPMF_becMLPair ε β hε0 hε1 hε_lt hβ0 hβ1, ?_⟩
  intro x y hpos
  rw [mlOutputs_binaryErasureChannel ε hε0 hε1 hε_lt x]
  cases x
  · rw [mul_toReal_becMLPair_false] at hpos
    cases y with
    | none => simp
    | some b =>
      cases b
      · simp
      · linarith
  · rw [mul_toReal_becMLPair_true] at hpos
    cases y with
    | none => simp
    | some b =>
      cases b
      · linarith
      · simp

/-- Complete characterization of the endpoint-line minimizer set $\mathcal{M}$ of the binary
erasure channel for $\epsilon \in (0, 1)$: a pair `(P, V)` lies in $\mathcal{M}$ if and only if
there exists $\beta \in [0, 1]$ such that `P = becMLInputPMF ε β ...` and
`V = becMLChannel ε β ...` (Section IV-B, lines 556–563). -/
theorem mem_mlMinimizerSet_binaryErasureChannel_iff
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {P : PMF Bool} {V : DiscreteChannel Bool (Option Bool)} :
    (P, V) ∈ mlMinimizerSet (binaryErasureChannel ε hε0 hε1) ↔
      ∃ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1),
        P = becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 ∧
          V = becMLChannel ε β hε0 hε_lt hβ0 hβ1 := by
  constructor
  · intro hPV
    rw [mem_mlMinimizerSet_iff] at hPV
    rcases hPV with ⟨hQ, hsupp⟩
    have hJ_ft : (P false).toReal * (V false (some true)).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (P false).toReal * (V false (some true)).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hne)
      have hmem := hsupp false (some true) hpos
      rw [mlOutputs_binaryErasureChannel ε hε0 hε1 hε_lt false] at hmem
      simp at hmem
    have hJ_tf : (P true).toReal * (V true (some false)).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (P true).toReal * (V true (some false)).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hne)
      have hmem := hsupp true (some false) hpos
      rw [mlOutputs_binaryErasureChannel ε hε0 hε1 hε_lt true] at hmem
      simp at hmem
    have hQ_sf :
        (P false).toReal * (V false (some false)).toReal = (1 - ε) / (2 - ε) := by
      have h := congr_arg ENNReal.toReal (congr_fun (congr_arg DFunLike.coe hQ) (some false))
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hJ_tf, zero_add,
        toReal_optimalOutputPMF_binaryErasureChannel_some] at h
      exact h
    have hQ_st :
        (P true).toReal * (V true (some true)).toReal = (1 - ε) / (2 - ε) := by
      have h := congr_arg ENNReal.toReal (congr_fun (congr_arg DFunLike.coe hQ) (some true))
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hJ_ft, add_zero,
        toReal_optimalOutputPMF_binaryErasureChannel_some] at h
      exact h
    have hQ_none :
        (P true).toReal * (V true none).toReal + (P false).toReal * (V false none).toReal =
          ε / (2 - ε) := by
      have h := congr_arg ENNReal.toReal (congr_fun (congr_arg DFunLike.coe hQ) none)
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool,
        toReal_optimalOutputPMF_binaryErasureChannel_none] at h
      exact h
    have hε_div_pos : 0 < ε / (2 - ε) := div_pos hε_pos (bec_two_sub_pos hε_lt)
    let β : ℝ := ((P false).toReal * (V false none).toReal) / (ε / (2 - ε))
    have hβ0 : 0 ≤ β :=
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hε_div_pos.le
    have hβ1 : β ≤ 1 := by
      rw [div_le_iff₀ hε_div_pos, one_mul, ← hQ_none]
      linarith [mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (P true).toReal)
        (ENNReal.toReal_nonneg : 0 ≤ (V true none).toReal)]
    have hJ_fn : (P false).toReal * (V false none).toReal = (β * ε) / (2 - ε) := by
      have h : β * (ε / (2 - ε)) = (P false).toReal * (V false none).toReal :=
        div_mul_cancel₀ _ hε_div_pos.ne'
      linarith [mul_div_assoc β ε (2 - ε)]
    have hJ_tn : (P true).toReal * (V true none).toReal = ((1 - β) * ε) / (2 - ε) := by
      have h : (P true).toReal * (V true none).toReal = ε / (2 - ε) - (β * ε) / (2 - ε) := by
        linarith
      rw [h]
      ring
    have hPf : (P false).toReal = (1 - ε + β * ε) / (2 - ε) := by
      have hsum1 := congr_arg ((P false).toReal * ·) (PMF.sum_toReal_eq_one (V false))
      rw [sum_option_bool, mul_one, mul_add, mul_add, hJ_fn, hQ_sf, hJ_ft] at hsum1
      rw [← hsum1]
      ring
    have hPt : (P true).toReal = (1 - β * ε) / (2 - ε) := by
      have hsum1 := congr_arg ((P true).toReal * ·) (PMF.sum_toReal_eq_one (V true))
      rw [sum_option_bool, mul_one, mul_add, mul_add, hJ_tn, hJ_tf, hQ_st] at hsum1
      rw [← hsum1]
      ring
    refine ⟨β, hβ0, hβ1, ?_, ?_⟩
    · apply pmf_ext_toReal
      intro x
      cases x
      · rw [hPf, toReal_becMLInputPMF_false]
      · rw [hPt, toReal_becMLInputPMF_true]
    · funext x
      apply pmf_ext_toReal
      intro y
      cases x
      · have hPf_pos : 0 < (P false).toReal := by
          rw [hPf]
          exact div_pos (bec_row_false_pos hε0 hε_lt hβ0) (bec_two_sub_pos hε_lt)
        apply mul_left_cancel₀ hPf_pos.ne'
        rw [hPf, ← toReal_becMLInputPMF_false ε β hε0 hε_lt hβ0 hβ1,
          mul_toReal_becMLPair_false, toReal_becMLInputPMF_false, ← hPf]
        cases y with
        | none => exact hJ_fn
        | some b =>
          cases b
          · exact hQ_sf
          · exact hJ_ft
      · have hPt_pos : 0 < (P true).toReal := by
          rw [hPt]
          exact div_pos (bec_row_true_pos hε0 hε_lt hβ1) (bec_two_sub_pos hε_lt)
        apply mul_left_cancel₀ hPt_pos.ne'
        rw [hPt, ← toReal_becMLInputPMF_true ε β hε0 hε_lt hβ0 hβ1,
          mul_toReal_becMLPair_true, toReal_becMLInputPMF_true, ← hPt]
        cases y with
        | none => exact hJ_tn
        | some b =>
          cases b
          · exact hJ_tf
          · exact hQ_st
  · rintro ⟨β, hβ0, hβ1, rfl, rfl⟩
    exact becMLPair_mem_mlMinimizerSet ε β hε0 hε1 hε_lt hβ0 hβ1

private lemma channelMutualInfoNat_becMLPair_eq
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    channelMutualInfoNat
        (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1)
        (becMLChannel ε β hε0 hε_lt hβ0 hβ1) =
      (((1 - β) * ε) / (2 - ε) *
          Real.log ((((1 - β) * ε) / (1 - β * ε)) / (ε / (2 - ε))) +
        ((1 - ε) / (2 - ε)) *
          Real.log (((1 - ε) / (1 - β * ε)) / ((1 - ε) / (2 - ε)))) +
      ((β * ε) / (2 - ε) *
          Real.log (((β * ε) / (1 - ε + β * ε)) / (ε / (2 - ε))) +
        ((1 - ε) / (2 - ε)) *
          Real.log (((1 - ε) / (1 - ε + β * ε)) / ((1 - ε) / (2 - ε)))) := by
  have hε1 : ε ≤ 1 := hε_lt.le
  rw [channelMutualInfoNat_def, channelOutputPMF_becMLPair ε β hε0 hε1 hε_lt]
  rw [Fintype.sum_bool, sum_option_bool, sum_option_bool]
  rw [mul_toReal_becMLPair_true, mul_toReal_becMLPair_true, mul_toReal_becMLPair_true,
    mul_toReal_becMLPair_false, mul_toReal_becMLPair_false, mul_toReal_becMLPair_false]
  simp only [toReal_becMLChannel_true, toReal_becMLChannel_false,
    toReal_optimalOutputPMF_binaryErasureChannel_none,
    toReal_optimalOutputPMF_binaryErasureChannel_some]
  ring

/-- At $\beta = 1/2$, the mutual information $I(P_{1/2}, V_{1/2})$ equals
$\frac{2(1 - \epsilon)}{2 - \epsilon} \log 2$ (Section IV-B, lines 566–568). -/
theorem channelMutualInfoNat_becMLPair_half
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) :
    channelMutualInfoNat
        (becMLInputPMF ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num))
        (becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num)) =
      (2 * (1 - ε) / (2 - ε)) * Real.log 2 := by
  rw [channelMutualInfoNat_becMLPair_eq]
  have hd : 1 - (1 / 2 : ℝ) * ε = (2 - ε) / 2 := by ring
  have hd' : 1 - ε + (1 / 2 : ℝ) * ε = (2 - ε) / 2 := by ring
  have hne1 : 1 - ε ≠ 0 := by linarith
  have hne2 : 2 - ε ≠ 0 := by linarith
  have h1 : ((1 - ε) / (1 - (1 / 2 : ℝ) * ε)) / ((1 - ε) / (2 - ε)) = 2 := by
    rw [hd]
    field_simp
  have h2 : ((1 - ε) / (1 - ε + (1 / 2 : ℝ) * ε)) / ((1 - ε) / (2 - ε)) = 2 := by
    rw [hd']
    field_simp
  have h3 :
      ((1 - (1 / 2 : ℝ)) * ε / (2 - ε)) *
        Real.log ((((1 - (1 / 2 : ℝ)) * ε) / (1 - (1 / 2 : ℝ) * ε)) / (ε / (2 - ε))) = 0 := by
    by_cases hε : ε = 0
    · simp [hε]
    · have hratio : (((1 - (1 / 2 : ℝ)) * ε) / (1 - (1 / 2 : ℝ) * ε)) / (ε / (2 - ε)) = 1 := by
        rw [hd]
        field_simp
        ring
      rw [hratio, Real.log_one, mul_zero]
  have h4 :
      ((1 / 2 : ℝ) * ε / (2 - ε)) *
        Real.log (((1 / 2 : ℝ) * ε / (1 - ε + (1 / 2 : ℝ) * ε)) / (ε / (2 - ε))) = 0 := by
    by_cases hε : ε = 0
    · simp [hε]
    · have hratio : (((1 / 2 : ℝ) * ε) / (1 - ε + (1 / 2 : ℝ) * ε)) / (ε / (2 - ε)) = 1 := by
        rw [hd']
        field_simp
      rw [hratio, Real.log_one, mul_zero]
  rw [h1, h2, h3, h4]
  ring

/-- At $\beta = 1$, the mutual information $I(P_1, V_1)$ equals $h(\frac{1}{2 - \epsilon})$
(Section IV-B, lines 566–570). -/
theorem channelMutualInfoNat_becMLPair_one
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) :
    channelMutualInfoNat
        (becMLInputPMF ε 1 hε0 hε_lt zero_le_one le_rfl)
        (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl) =
      Real.binEntropy (1 / (2 - ε)) := by
  rw [channelMutualInfoNat_becMLPair_eq]
  simp only [sub_self, zero_mul, zero_div, one_mul, zero_add]
  have hne1 : 1 - ε ≠ 0 := by linarith
  have hne2 : 2 - ε ≠ 0 := by linarith
  have h1 : ((1 - ε) / (1 - ε)) / ((1 - ε) / (2 - ε)) = ((1 - ε) / (2 - ε))⁻¹ := by
    rw [div_self hne1, one_div]
  have h2 : ((1 - ε) / (1 - ε + ε)) / ((1 - ε) / (2 - ε)) = (1 / (2 - ε))⁻¹ := by
    field_simp
    ring
  have h3 :
      (ε / (2 - ε)) * Real.log ((ε / (1 - ε + ε)) / (ε / (2 - ε))) =
        (ε / (2 - ε)) * Real.log ((1 / (2 - ε))⁻¹) := by
    by_cases hε : ε = 0
    · simp [hε]
    · congr 2
      field_simp
      ring
  rw [h1, h2, h3, Real.log_inv, Real.log_inv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have hsub : 1 - 1 / (2 - ε) = (1 - ε) / (2 - ε) := by
    field_simp
    ring
  rw [hsub]
  ring

/-- At $\beta = 0$, the mutual information $I(P_0, V_0)$ equals $h(\frac{1}{2 - \epsilon})$
(Section IV-B, lines 564–570). -/
theorem channelMutualInfoNat_becMLPair_zero
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) :
    channelMutualInfoNat
        (becMLInputPMF ε 0 hε0 hε_lt le_rfl zero_le_one)
        (becMLChannel ε 0 hε0 hε_lt le_rfl zero_le_one) =
      Real.binEntropy (1 / (2 - ε)) := by
  rw [channelMutualInfoNat_becMLPair_eq]
  simp only [sub_zero, zero_mul, zero_div, add_zero, one_mul, zero_add]
  have hne1 : 1 - ε ≠ 0 := by linarith
  have hne2 : 2 - ε ≠ 0 := by linarith
  have h1 : ((1 - ε) / 1) / ((1 - ε) / (2 - ε)) = (1 / (2 - ε))⁻¹ := by
    field_simp
  have h2 : ((1 - ε) / (1 - ε)) / ((1 - ε) / (2 - ε)) = ((1 - ε) / (2 - ε))⁻¹ := by
    rw [div_self hne1, one_div]
  have h3 :
      (ε / (2 - ε)) * Real.log ((ε / 1) / (ε / (2 - ε))) =
        (ε / (2 - ε)) * Real.log ((1 / (2 - ε))⁻¹) := by
    by_cases hε : ε = 0
    · simp [hε]
    · congr 2
      field_simp
  rw [h1, h2, h3, Real.log_inv, Real.log_inv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have hsub : 1 - 1 / (2 - ε) = (1 - ε) / (2 - ε) := by
    field_simp
    ring
  rw [hsub]
  ring

private def swapOptionBool : Option Bool → Option Bool :=
  Option.map Bool.not

private lemma swapOptionBool_involutive : Function.Involutive swapOptionBool := by
  intro y
  cases y with
  | none => rfl
  | some b => cases b <;> rfl

private lemma swapOptionBool_injective : Function.Injective swapOptionBool :=
  swapOptionBool_involutive.injective

private lemma toReal_map_swapOptionBool (p : PMF (Option Bool)) (y : Option Bool) :
    (p.map swapOptionBool y).toReal = (p (swapOptionBool y)).toReal := by
  congr 1
  rw [PMF.map_apply, tsum_eq_single (swapOptionBool y)]
  · simp [swapOptionBool_involutive y]
  · intro a ha
    have hne : y ≠ swapOptionBool a := fun h ↦ ha (by rw [h, swapOptionBool_involutive])
    simp [hne]

/-- Symmetry relating the `true` row of `becMLChannel ε β` to the `false` row of
`becMLChannel ε (1 - β)` via `swapOptionBool`. -/
private lemma map_swapOptionBool_becMLChannel_true
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (becMLChannel ε β hε0 hε_lt hβ0 hβ1 true).map swapOptionBool =
      becMLChannel ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false := by
  apply pmf_ext_toReal
  intro y
  rw [toReal_map_swapOptionBool]
  have hden : 1 - β * ε = 1 - ε + (1 - β) * ε := by ring
  cases y with
  | none =>
    simp [swapOptionBool, hden]
  | some b =>
    cases b <;> simp [swapOptionBool, hden]

private lemma pmfShannonEntropyReal_becMLChannel_true_eq
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    pmfShannonEntropyReal (becMLChannel ε β hε0 hε_lt hβ0 hβ1 true) =
      pmfShannonEntropyReal
        (becMLChannel ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false) := by
  rw [← pmfShannonEntropyReal_map_of_injective _ swapOptionBool_injective,
    map_swapOptionBool_becMLChannel_true]

private lemma mix_becMLChannel_false_one_sub
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let a : ℝ≥0 := Real.toNNReal ((1 - ε + β * ε) / (2 - ε))
    let b : ℝ≥0 := Real.toNNReal ((1 - β * ε) / (2 - ε))
    have hab : a + b = 1 := by
      have ha : 0 ≤ (1 - ε + β * ε) / (2 - ε) :=
        div_nonneg (bec_row_false_pos hε0 hε_lt hβ0).le (bec_two_sub_pos hε_lt).le
      have hb : 0 ≤ (1 - β * ε) / (2 - ε) :=
        div_nonneg (bec_row_true_pos hε0 hε_lt hβ1).le (bec_two_sub_pos hε_lt).le
      ext
      push_cast
      rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, ← add_div]
      have hnum : 1 - ε + β * ε + (1 - β * ε) = 2 - ε := by ring
      rw [hnum, div_self (bec_two_sub_pos hε_lt).ne']
    (becMLChannel ε β hε0 hε_lt hβ0 hβ1 false).mix hab
        (becMLChannel ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false) =
      becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false := by
  intro a b hab
  apply pmf_ext_toReal
  intro y
  have ha : 0 ≤ (1 - ε + β * ε) / (2 - ε) :=
    div_nonneg (bec_row_false_pos hε0 hε_lt hβ0).le (bec_two_sub_pos hε_lt).le
  have hb : 0 ≤ (1 - β * ε) / (2 - ε) :=
    div_nonneg (bec_row_true_pos hε0 hε_lt hβ1).le (bec_two_sub_pos hε_lt).le
  rw [PMF.mix_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
  rw [← toReal_becMLInputPMF_false ε β hε0 hε_lt hβ0 hβ1,
    mul_toReal_becMLPair_false]
  have h1 : (1 - β * ε) / (2 - ε) =
      (becMLInputPMF ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false).toReal := by
    rw [toReal_becMLInputPMF_false]
    ring
  rw [h1, mul_toReal_becMLPair_false, toReal_becMLChannel_false]
  have hd : 1 - ε + (1 / 2 : ℝ) * ε = (2 - ε) / 2 := by ring
  have hne2 : 2 - ε ≠ 0 := (bec_two_sub_pos hε_lt).ne'
  cases y with
  | none =>
    rw [hd]
    field_simp
    ring
  | some c =>
    cases c
    · rw [hd]
      field_simp
      ring
    · ring

private lemma becMLChannel_zero_false_eq_pure
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) :
    becMLChannel ε 0 hε0 hε_lt le_rfl zero_le_one false = PMF.pure (some false) := by
  apply pmf_ext_toReal
  intro y
  rw [toReal_becMLChannel_false]
  have hne : 1 - ε ≠ 0 := by linarith
  cases y with
  | none => simp
  | some b =>
    cases b
    · simp [div_self hne]
    · simp

private lemma mix_becMLChannel_zero_one_false
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let a : ℝ≥0 := Real.toNNReal (((1 - β) * (1 - ε)) / (1 - ε + β * ε))
    let b : ℝ≥0 := Real.toNNReal (β / (1 - ε + β * ε))
    have hab : a + b = 1 := by
      have hd : 0 < 1 - ε + β * ε := bec_row_false_pos hε0 hε_lt hβ0
      have ha : 0 ≤ ((1 - β) * (1 - ε)) / (1 - ε + β * ε) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
      have hb : 0 ≤ β / (1 - ε + β * ε) := div_nonneg hβ0 hd.le
      ext
      push_cast
      rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, ← add_div]
      have hnum : (1 - β) * (1 - ε) + β = 1 - ε + β * ε := by ring
      rw [hnum, div_self hd.ne']
    (becMLChannel ε 0 hε0 hε_lt le_rfl zero_le_one false).mix hab
        (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false) =
      becMLChannel ε β hε0 hε_lt hβ0 hβ1 false := by
  intro a b hab
  apply pmf_ext_toReal
  intro y
  have hd : 0 < 1 - ε + β * ε := bec_row_false_pos hε0 hε_lt hβ0
  have ha : 0 ≤ ((1 - β) * (1 - ε)) / (1 - ε + β * ε) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  have hb : 0 ≤ β / (1 - ε + β * ε) := div_nonneg hβ0 hd.le
  rw [PMF.mix_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
  rw [toReal_becMLChannel_false, toReal_becMLChannel_false, toReal_becMLChannel_false]
  have hne1 : 1 - ε ≠ 0 := by linarith
  have hden1 : 1 - ε + 1 * ε = 1 := by ring
  cases y with
  | none =>
    rw [hden1]
    field_simp
    ring
  | some c =>
    cases c
    · rw [hden1]
      field_simp
      ring
    · ring

private lemma mul_pmfShannonEntropyReal_becMLChannel_one_false_le
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * ((1 / (2 - ε)) *
        pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false)) ≤
      (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 false).toReal *
        pmfShannonEntropyReal (becMLChannel ε β hε0 hε_lt hβ0 hβ1 false) := by
  have hd : 0 < 1 - ε + β * ε := bec_row_false_pos hε0 hε_lt hβ0
  have h2 : 0 < 2 - ε := bec_two_sub_pos hε_lt
  have ha : 0 ≤ ((1 - β) * (1 - ε)) / (1 - ε + β * ε) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  have hb : 0 ≤ β / (1 - ε + β * ε) := div_nonneg hβ0 hd.le
  let a : ℝ≥0 := Real.toNNReal (((1 - β) * (1 - ε)) / (1 - ε + β * ε))
  let b : ℝ≥0 := Real.toNNReal (β / (1 - ε + β * ε))
  have hab : a + b = 1 := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, ← add_div]
    have hnum : (1 - β) * (1 - ε) + β = 1 - ε + β * ε := by ring
    rw [hnum, div_self hd.ne']
  have hconc := add_mul_pmfShannonEntropyReal_le_mix hab
    (becMLChannel ε 0 hε0 hε_lt le_rfl zero_le_one false)
    (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false)
  rw [mix_becMLChannel_zero_one_false ε β hε0 hε_lt hβ0 hβ1,
    becMLChannel_zero_false_eq_pure, pmfShannonEntropyReal_pure, mul_zero, zero_add,
    Real.coe_toNNReal _ hb] at hconc
  rw [toReal_becMLInputPMF_false]
  have hmul := mul_le_mul_of_nonneg_left hconc (div_nonneg hd.le h2.le)
  have hcancel :
      ((1 - ε + β * ε) / (2 - ε)) *
        ((β / (1 - ε + β * ε)) *
          pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false)) =
      β * ((1 / (2 - ε)) *
        pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false)) := by
    field_simp
  linarith

/-- For every $\beta \in [0, 1]$ and $\epsilon \in [0, 1)$, the mutual information
$I(P_\beta, V_\beta)$ is bounded between its value at $\beta = 1/2$ and its value at
$\beta \in \{0, 1\}$:
$\frac{2(1 - \epsilon)}{2 - \epsilon} \log 2 \le I(P_\beta, V_\beta) \le h(\frac{1}{2 - \epsilon})$
(Section IV-B, lines 564–571). -/
theorem channelMutualInfoNat_becMLPair_bounds
    (ε β : ℝ) (hε0 : 0 ≤ ε) (hε_lt : ε < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (2 * (1 - ε) / (2 - ε)) * Real.log 2 ≤
        channelMutualInfoNat
          (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1)
          (becMLChannel ε β hε0 hε_lt hβ0 hβ1) ∧
      channelMutualInfoNat
          (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1)
          (becMLChannel ε β hε0 hε_lt hβ0 hβ1) ≤
        Real.binEntropy (1 / (2 - ε)) := by
  have hε1 : ε ≤ 1 := hε_lt.le
  rw [← channelMutualInfoNat_becMLPair_half ε hε0 hε_lt,
    ← channelMutualInfoNat_becMLPair_one ε hε0 hε_lt]
  simp only [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_becMLPair _ _ hε0 hε1 hε_lt, Fintype.sum_bool]
  constructor
  · apply sub_le_sub_left
    have ha : 0 ≤ (1 - ε + β * ε) / (2 - ε) :=
      div_nonneg (bec_row_false_pos hε0 hε_lt hβ0).le (bec_two_sub_pos hε_lt).le
    have hb : 0 ≤ (1 - β * ε) / (2 - ε) :=
      div_nonneg (bec_row_true_pos hε0 hε_lt hβ1).le (bec_two_sub_pos hε_lt).le
    let a : ℝ≥0 := Real.toNNReal ((1 - ε + β * ε) / (2 - ε))
    let b : ℝ≥0 := Real.toNNReal ((1 - β * ε) / (2 - ε))
    have hab : a + b = 1 := by
      ext
      push_cast
      rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, ← add_div]
      have hnum : 1 - ε + β * ε + (1 - β * ε) = 2 - ε := by ring
      rw [hnum, div_self (bec_two_sub_pos hε_lt).ne']
    have hconc := add_mul_pmfShannonEntropyReal_le_mix hab
      (becMLChannel ε β hε0 hε_lt hβ0 hβ1 false)
      (becMLChannel ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false)
    rw [mix_becMLChannel_false_one_sub ε β hε0 hε_lt hβ0 hβ1,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
      ← pmfShannonEntropyReal_becMLChannel_true_eq ε β hε0 hε_lt hβ0 hβ1] at hconc
    rw [toReal_becMLInputPMF_true, toReal_becMLInputPMF_false,
      toReal_becMLInputPMF_true, toReal_becMLInputPMF_false,
      pmfShannonEntropyReal_becMLChannel_true_eq ε (1 / 2) hε0 hε_lt]
    have hsum_half :
        (1 - (1 / 2 : ℝ) * ε) / (2 - ε) + (1 - ε + (1 / 2 : ℝ) * ε) / (2 - ε) = 1 := by
      rw [← add_div]
      have hnum : 1 - (1 / 2 : ℝ) * ε + (1 - ε + (1 / 2 : ℝ) * ε) = 2 - ε := by ring
      rw [hnum, div_self (bec_two_sub_pos hε_lt).ne']
    have hcongr :
        becMLChannel ε (1 - 1 / 2) hε0 hε_lt (by linarith) (by linarith) false =
          becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false := by
      congr 1
      norm_num
    rw [hcongr, ← add_mul, hsum_half, one_mul]
    linarith
  · apply sub_le_sub_left
    have h1 := mul_pmfShannonEntropyReal_becMLChannel_one_false_le ε β hε0 hε_lt hβ0 hβ1
    have h2 := mul_pmfShannonEntropyReal_becMLChannel_one_false_le
      ε (1 - β) hε0 hε_lt (by linarith) (by linarith)
    rw [← pmfShannonEntropyReal_becMLChannel_true_eq ε β hε0 hε_lt hβ0 hβ1] at h2
    have hP_symm :
        (becMLInputPMF ε (1 - β) hε0 hε_lt (by linarith) (by linarith) false).toReal =
          (becMLInputPMF ε β hε0 hε_lt hβ0 hβ1 true).toReal := by
      rw [toReal_becMLInputPMF_false, toReal_becMLInputPMF_true]
      ring
    rw [hP_symm] at h2
    have hV1_true :
        pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl true) = 0 := by
      rw [pmfShannonEntropyReal_becMLChannel_true_eq]
      have h0 :
          becMLChannel ε (1 - 1) hε0 hε_lt (by linarith) (by linarith) false =
            becMLChannel ε 0 hε0 hε_lt le_rfl zero_le_one false := by
        congr 1
        norm_num
      rw [h0, becMLChannel_zero_false_eq_pure, pmfShannonEntropyReal_pure]
    rw [hV1_true, mul_zero, zero_add, toReal_becMLInputPMF_false]
    have hden1 : (1 - ε + 1 * ε) / (2 - ε) = 1 / (2 - ε) := by ring
    rw [hden1]
    linarith

/-- For $\epsilon \in (0, 1)$, the lower critical rate $R_\star$ of the binary erasure channel is
$R_\star = \frac{2(1 - \epsilon)}{2 - \epsilon} \log 2$ (Section IV-B, `main.tex:567-571`). -/
theorem lowerCriticalRate_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    lowerCriticalRate (binaryErasureChannel ε hε0 hε1) =
      (2 * (1 - ε) / (2 - ε)) * Real.log 2 := by
  rw [lowerCriticalRate_def]
  apply IsLeast.csInf_eq
  refine ⟨⟨(becMLInputPMF ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num),
      becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num)),
    becMLPair_mem_mlMinimizerSet ε (1 / 2) hε0 hε1 hε_lt (by norm_num) (by norm_num),
    channelMutualInfoNat_becMLPair_half ε hε0 hε_lt⟩, ?_⟩
  rintro _ ⟨⟨P, V⟩, hPV, rfl⟩
  rw [mem_mlMinimizerSet_binaryErasureChannel_iff hε0 hε1 hε_pos hε_lt] at hPV
  rcases hPV with ⟨β, hβ0, hβ1, rfl, rfl⟩
  exact (channelMutualInfoNat_becMLPair_bounds ε β hε0 hε_lt hβ0 hβ1).1

/-- For $\epsilon \in (0, 1)$, the upper threshold rate $R^\star$ of the binary erasure channel is
$R^\star = h(\frac{1}{2 - \epsilon})$ (Section IV-B, `main.tex:567-571`). -/
theorem upperThresholdRate_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    upperThresholdRate (binaryErasureChannel ε hε0 hε1) =
      Real.binEntropy (1 / (2 - ε)) := by
  rw [upperThresholdRate_def]
  apply IsGreatest.csSup_eq
  refine ⟨⟨(becMLInputPMF ε 1 hε0 hε_lt zero_le_one le_rfl,
      becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl),
    becMLPair_mem_mlMinimizerSet ε 1 hε0 hε1 hε_lt zero_le_one le_rfl,
    channelMutualInfoNat_becMLPair_one ε hε0 hε_lt⟩, ?_⟩
  rintro _ ⟨⟨P, V⟩, hPV, rfl⟩
  rw [mem_mlMinimizerSet_binaryErasureChannel_iff hε0 hε1 hε_pos hε_lt] at hPV
  rcases hPV with ⟨β, hβ0, hβ1, rfl, rfl⟩
  exact (channelMutualInfoNat_becMLPair_bounds ε β hε0 hε_lt hβ0 hβ1).2

/-- For every $\epsilon \in (0, 1)$, the binary erasure channel satisfies $R_\star < R^\star$
(Section IV-B, line 572). -/
theorem lowerCriticalRate_lt_upperThresholdRate_binaryErasureChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    lowerCriticalRate (binaryErasureChannel ε hε0 hε1) <
      upperThresholdRate (binaryErasureChannel ε hε0 hε1) := by
  rw [lowerCriticalRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt,
    upperThresholdRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt,
    ← channelMutualInfoNat_becMLPair_one ε hε0 hε_lt]
  apply lt_of_le_of_ne
    (channelMutualInfoNat_becMLPair_bounds ε 1 hε0 hε_lt zero_le_one le_rfl).1
  intro heq
  rw [← channelMutualInfoNat_becMLPair_half ε hε0 hε_lt] at heq
  simp only [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_becMLPair _ _ hε0 hε1 hε_lt, Fintype.sum_bool] at heq
  have ha_pos : 0 < (1 - ε + (1 : ℝ) * ε) / (2 - ε) :=
    div_pos (bec_row_false_pos hε0 hε_lt zero_le_one) (bec_two_sub_pos hε_lt)
  have hb_pos : 0 < (1 - (1 : ℝ) * ε) / (2 - ε) :=
    div_pos (bec_row_true_pos hε0 hε_lt le_rfl) (bec_two_sub_pos hε_lt)
  let a : ℝ≥0 := Real.toNNReal ((1 - ε + (1 : ℝ) * ε) / (2 - ε))
  let b : ℝ≥0 := Real.toNNReal ((1 - (1 : ℝ) * ε) / (2 - ε))
  have ha : 0 < a := Real.toNNReal_pos.mpr ha_pos
  have hb : 0 < b := Real.toNNReal_pos.mpr hb_pos
  have hab : a + b = 1 := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ ha_pos.le, Real.coe_toNNReal _ hb_pos.le, ← add_div]
    have hnum : 1 - ε + (1 : ℝ) * ε + (1 - (1 : ℝ) * ε) = 2 - ε := by ring
    rw [hnum, div_self (bec_two_sub_pos hε_lt).ne']
  have hsum_half :
      (1 - (1 / 2 : ℝ) * ε) / (2 - ε) + (1 - ε + (1 / 2 : ℝ) * ε) / (2 - ε) = 1 := by
    rw [← add_div]
    have hnum : 1 - (1 / 2 : ℝ) * ε + (1 - ε + (1 / 2 : ℝ) * ε) = 2 - ε := by ring
    rw [hnum, div_self (bec_two_sub_pos hε_lt).ne']
  have h_rhs :
      (becMLInputPMF ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) true).toReal *
        pmfShannonEntropyReal
          (becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) true) +
      (becMLInputPMF ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false).toReal *
        pmfShannonEntropyReal
          (becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false) =
      pmfShannonEntropyReal
        (becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false) := by
    rw [toReal_becMLInputPMF_true, toReal_becMLInputPMF_false,
      pmfShannonEntropyReal_becMLChannel_true_eq ε (1 / 2) hε0 hε_lt]
    have hcongr :
        becMLChannel ε (1 - 1 / 2) hε0 hε_lt (by linarith) (by linarith) false =
          becMLChannel ε (1 / 2) hε0 hε_lt (by norm_num) (by norm_num) false := by
      congr 1
      norm_num
    rw [hcongr, ← add_mul, hsum_half, one_mul]
  have h_lhs :
      (becMLInputPMF ε 1 hε0 hε_lt zero_le_one le_rfl true).toReal *
        pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl true) +
      (becMLInputPMF ε 1 hε0 hε_lt zero_le_one le_rfl false).toReal *
        pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false) =
      (a : ℝ) * pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false) +
      (b : ℝ) * pmfShannonEntropyReal
        (becMLChannel ε (1 - 1) hε0 hε_lt (by linarith) (by linarith) false) := by
    rw [toReal_becMLInputPMF_true, toReal_becMLInputPMF_false,
      pmfShannonEntropyReal_becMLChannel_true_eq ε 1 hε0 hε_lt zero_le_one le_rfl,
      Real.coe_toNNReal _ ha_pos.le, Real.coe_toNNReal _ hb_pos.le, add_comm]
  have hmix_eq :
      (a : ℝ) * pmfShannonEntropyReal (becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false) +
        (b : ℝ) * pmfShannonEntropyReal
          (becMLChannel ε (1 - 1) hε0 hε_lt (by linarith) (by linarith) false) =
      pmfShannonEntropyReal
        ((becMLChannel ε 1 hε0 hε_lt zero_le_one le_rfl false).mix hab
          (becMLChannel ε (1 - 1) hε0 hε_lt (by linarith) (by linarith) false)) := by
    rw [mix_becMLChannel_false_one_sub ε 1 hε0 hε_lt zero_le_one le_rfl]
    rw [h_rhs, h_lhs] at heq
    linarith
  have hpmf_eq := (add_mul_pmfShannonEntropyReal_eq_mix_iff ha hb hab _ _).mp hmix_eq
  have hval := congr_arg (fun p : PMF (Option Bool) ↦ (p none).toReal) hpmf_eq
  simp only [toReal_becMLChannel_false] at hval
  have hden : 1 - ε + 1 * ε = 1 := by ring
  rw [hden, one_mul, div_one, sub_self, zero_mul, zero_div] at hval
  linarith

/-- For every $\epsilon \in (0, 1)$, the upper threshold rate $R^\star$ of the binary erasure
channel satisfies $R^\star < \log 2$ (Section IV-B, line 572). -/
theorem upperThresholdRate_binaryErasureChannel_lt_log_two
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    upperThresholdRate (binaryErasureChannel ε hε0 hε1) < Real.log 2 := by
  rw [upperThresholdRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt,
    Real.binEntropy_lt_log_two]
  intro h
  have hne : 2 - ε ≠ 0 := (bec_two_sub_pos hε_lt).ne'
  have h2 : (1 / (2 - ε)) * (2 - ε) = (2⁻¹ : ℝ) * (2 - ε) := congr_arg (· * (2 - ε)) h
  rw [div_mul_cancel₀ _ hne] at h2
  linarith

/-! ### Part 4: Exact Omura exponent and strictly positive gap at $R = \log 2$ -/

/-- Auxiliary channel $V_{\mathrm{O}}$ achieving Omura's strong converse exponent at $R = \log 2$
for the binary erasure channel: row `false` is `PMF.pure (some false)` and row `true` is the true
channel row $W(\cdot \mid \mathrm{true})$ (Section IV-B, lines 583–584). -/
def becOmuraLogTwoChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel Bool (Option Bool) :=
  fun x ↦ if x then binaryErasureChannel ε hε0 hε1 true else PMF.pure (some false)

/-- Definitional unfolding of `becOmuraLogTwoChannel`. -/
lemma becOmuraLogTwoChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    becOmuraLogTwoChannel ε hε0 hε1 =
      fun x ↦ if x then binaryErasureChannel ε hε0 hε1 true else PMF.pure (some false) := by rfl

private lemma isCondAbsCont_becOmuraLogTwoChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) :
    IsCondAbsCont
      (PMF.uniformFintype Bool)
      (becOmuraLogTwoChannel ε hε0 hε1)
      (binaryErasureChannel ε hε0 hε1) := by
  rw [isCondAbsCont_iff]
  intro x y _ hVy
  rw [becOmuraLogTwoChannel_def] at hVy
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not] at hVy
    rw [hVy, binaryErasureChannel_apply_some]
    simp only [↓reduceIte]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  · simpa using hVy

private lemma toReal_uniformFintype_bool (x : Bool) :
    (PMF.uniformFintype Bool x).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div]

private lemma channelMutualInfoNat_becOmuraLogTwoChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) :
    channelMutualInfoNat
        (PMF.uniformFintype Bool)
        (becOmuraLogTwoChannel ε hε0 hε1) =
      Real.log 2 := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  rw [channelMutualInfoNat_def, Fintype.sum_bool, sum_option_bool, sum_option_bool]
  have hQ_none :
      (channelOutputPMF (PMF.uniformFintype Bool) (becOmuraLogTwoChannel ε hε0 hε1) none).toReal =
        (1 / 2) * ε := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
      toReal_uniformFintype_bool, becOmuraLogTwoChannel_def]
    simp [ENNReal.toReal_ofReal hε0]
  have hQ_sf :
      (channelOutputPMF (PMF.uniformFintype Bool)
        (becOmuraLogTwoChannel ε hε0 hε1) (some false)).toReal = 1 / 2 := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
      toReal_uniformFintype_bool, becOmuraLogTwoChannel_def]
    simp
  have hQ_st :
      (channelOutputPMF (PMF.uniformFintype Bool)
        (becOmuraLogTwoChannel ε hε0 hε1) (some true)).toReal = (1 / 2) * (1 - ε) := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
      toReal_uniformFintype_bool, becOmuraLogTwoChannel_def]
    simp [ENNReal.toReal_ofReal h1m]
  rw [hQ_none, hQ_sf, hQ_st, toReal_uniformFintype_bool, toReal_uniformFintype_bool]
  simp only [becOmuraLogTwoChannel_def, ite_true, Bool.false_eq_true, ite_false,
    toReal_binaryErasureChannel_apply_none, toReal_binaryErasureChannel_apply_some,
    PMF.pure_apply, Option.some.injEq, reduceCtorEq, ENNReal.toReal_zero, ENNReal.toReal_one]
  have hne1 : 1 - ε ≠ 0 := by linarith
  have h1 : (1 - ε) / (1 / 2 * (1 - ε)) = 2 := by
    field_simp
  have h3 : (1 / 2 * ε) * Real.log (ε / (1 / 2 * ε)) = (1 / 2 * ε) * Real.log 2 := by
    by_cases hε : ε = 0
    · simp [hε]
    · have hratio : ε / (1 / 2 * ε) = 2 := by
        field_simp
      rw [hratio]
  have h2 : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  rw [h1, h2, h3]
  ring

private lemma condKLDivReal_becOmuraLogTwoChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    condKLDivReal
        (PMF.uniformFintype Bool)
        (becOmuraLogTwoChannel ε hε0 hε1)
        (binaryErasureChannel ε hε0 hε1) =
      (1 / 2 : ℝ) * Real.log (1 / (1 - ε)) := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  rw [condKLDivReal_def, Fintype.sum_bool, toReal_uniformFintype_bool, toReal_uniformFintype_bool]
  have htrue :
      discreteKLDiv
        (fun y ↦ (becOmuraLogTwoChannel ε hε0 hε1 true y).toReal)
        (fun y ↦ (binaryErasureChannel ε hε0 hε1 true y).toReal) = 0 := by
    simp [becOmuraLogTwoChannel_def, discreteKLDiv_self]
  have hfalse :
      discreteKLDiv
        (fun y ↦ (becOmuraLogTwoChannel ε hε0 hε1 false y).toReal)
        (fun y ↦ (binaryErasureChannel ε hε0 hε1 false y).toReal) =
      Real.log (1 / (1 - ε)) := by
    rw [discreteKLDiv_eq_sum, sum_option_bool]
    simp [becOmuraLogTwoChannel_def, ENNReal.toReal_ofReal h1m]
  rw [htrue, hfalse]
  ring

/-- At rate $R = \log 2$, Omura's strong converse exponent of the binary erasure channel with
$\epsilon \in [0, 1)$ is $K_{\mathrm{O}}(\log 2) = \frac{1}{2} \log \frac{1}{1 - \epsilon}$
(Section IV-B, lines 583–584). -/
theorem omuraExponent_binaryErasureChannel_log_two
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) :
    omuraExponent (binaryErasureChannel ε hε0 hε1) (Real.log 2) =
      (((1 / 2 : ℝ) * Real.log (1 / (1 - ε)) : ℝ) : EReal) := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  rw [omuraExponent_def]
  apply le_antisymm
  · have hmem :
        (PMF.uniformFintype Bool, becOmuraLogTwoChannel ε hε0 hε1) ∈
          omuraFeasibleSet (Real.log 2) := by
      rw [mem_omuraFeasibleSet_iff, channelMutualInfoNat_becOmuraLogTwoChannel ε hε0 hε1 hε_lt]
    refine le_trans (iInf₂_le (PMF.uniformFintype Bool, becOmuraLogTwoChannel ε hε0 hε1) hmem) ?_
    rw [condKLDiv_of_isCondAbsCont (isCondAbsCont_becOmuraLogTwoChannel ε hε0 hε1 hε_lt),
      condKLDivReal_becOmuraLogTwoChannel]
  · refine le_iInf₂ fun ⟨P, V⟩ hPV ↦ ?_
    rw [mem_omuraFeasibleSet_iff] at hPV
    dsimp only at hPV ⊢
    by_cases hac : IsCondAbsCont P V (binaryErasureChannel ε hε0 hε1)
    · rw [condKLDiv_of_isCondAbsCont hac, EReal.coe_le_coe_iff]
      have hHP_le : pmfShannonEntropyReal P ≤ Real.log (Fintype.card Bool) :=
        pmfShannonEntropyReal_le_log_card P
      have hMI_le : channelMutualInfoNat P V ≤ pmfShannonEntropyReal P :=
        channelMutualInfoNat_le_pmfShannonEntropyReal P V
      have hcard : Real.log (Fintype.card Bool) = Real.log 2 := by
        rw [Fintype.card_bool, Nat.cast_ofNat]
      have hHP_eq : pmfShannonEntropyReal P = Real.log (Fintype.card Bool) := by
        linarith
      have hP_unif : P = PMF.uniformFintype Bool :=
        (pmfShannonEntropyReal_eq_log_card_iff P).mp hHP_eq
      subst hP_unif
      rw [isCondAbsCont_iff] at hac
      have hPf_ne : PMF.uniformFintype Bool false ≠ 0 := by
        rw [PMF.uniformFintype_apply, Fintype.card_bool]
        norm_num
      have hPt_ne : PMF.uniformFintype Bool true ≠ 0 := by
        rw [PMF.uniformFintype_apply, Fintype.card_bool]
        norm_num
      have hV_ft : (V false (some true)).toReal = 0 := by
        by_contra hne
        have hVne : V false (some true) ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have hWne := hac false (some true) hPf_ne hVne
        simp [binaryErasureChannel_apply_some] at hWne
      have hV_tf : (V true (some false)).toReal = 0 := by
        by_contra hne
        have hVne : V true (some false) ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have hWne := hac true (some false) hPt_ne hVne
        simp [binaryErasureChannel_apply_some] at hWne
      let u : ℝ := (V false none).toReal
      let v : ℝ := (V true none).toReal
      have hu_nonneg : 0 ≤ u := ENNReal.toReal_nonneg
      have hv_nonneg : 0 ≤ v := ENNReal.toReal_nonneg
      have hV_ff : (V false (some false)).toReal = 1 - u := by
        have hsum := PMF.sum_toReal_eq_one (V false)
        rw [sum_option_bool, hV_ft, add_zero] at hsum
        change u + (V false (some false)).toReal = 1 at hsum
        linarith
      have hV_tt : (V true (some true)).toReal = 1 - v := by
        have hsum := PMF.sum_toReal_eq_one (V true)
        rw [sum_option_bool, hV_tf, add_zero] at hsum
        change v + (V true (some true)).toReal = 1 at hsum
        linarith
      have huv_zero : u = 0 ∨ v = 0 := by
        by_contra! huv_pos
        rcases huv_pos with ⟨hu_ne, hv_ne⟩
        have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu_ne)
        have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg (Ne.symm hv_ne)
        have hMI := hPV
        rw [channelMutualInfoNat_def, Fintype.sum_bool, sum_option_bool, sum_option_bool] at hMI
        have hQ_none :
            (channelOutputPMF (PMF.uniformFintype Bool) V none).toReal = (1 / 2) * (v + u) := by
          rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
            toReal_uniformFintype_bool]
          change (1 / 2) * v + (1 / 2) * u = (1 / 2) * (v + u)
          ring
        have hQ_sf :
            (channelOutputPMF (PMF.uniformFintype Bool) V (some false)).toReal =
              (1 / 2) * (1 - u) := by
          rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
            toReal_uniformFintype_bool, hV_tf, hV_ff]
          ring
        have hQ_st :
            (channelOutputPMF (PMF.uniformFintype Bool) V (some true)).toReal =
              (1 / 2) * (1 - v) := by
          rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, toReal_uniformFintype_bool,
            toReal_uniformFintype_bool, hV_ft, hV_tt]
          ring
        rw [hQ_none, hQ_sf, hQ_st, toReal_uniformFintype_bool, toReal_uniformFintype_bool,
          hV_ft, hV_tf, hV_ff, hV_tt] at hMI
        have h_sf_le :
            1 / 2 * (1 - u) * Real.log ((1 - u) / (1 / 2 * (1 - u))) ≤
              1 / 2 * (1 - u) * Real.log 2 := by
          by_cases h1u : 1 - u = 0
          · simp [h1u]
          · have hratio : (1 - u) / (1 / 2 * (1 - u)) = 2 := by
              field_simp
            rw [hratio]
        have h_st_le :
            1 / 2 * (1 - v) * Real.log ((1 - v) / (1 / 2 * (1 - v))) ≤
              1 / 2 * (1 - v) * Real.log 2 := by
          by_cases h1v : 1 - v = 0
          · simp [h1v]
          · have hratio : (1 - v) / (1 / 2 * (1 - v)) = 2 := by
              field_simp
            rw [hratio]
        have h_un_lt :
            1 / 2 * u * Real.log (u / (1 / 2 * (v + u))) < 1 / 2 * u * Real.log 2 := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          apply Real.log_lt_log (div_pos hu_pos (by linarith))
          rw [div_lt_iff₀ (by linarith)]
          linarith
        have h_vn_lt :
            1 / 2 * v * Real.log (v / (1 / 2 * (v + u))) < 1 / 2 * v * Real.log 2 := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          apply Real.log_lt_log (div_pos hv_pos (by linarith))
          rw [div_lt_iff₀ (by linarith)]
          linarith
        change Real.log 2 ≤
          (1 / 2 * v * Real.log (v / (1 / 2 * (v + u))) +
            1 / 2 * 0 * Real.log (0 / (1 / 2 * (1 - u))) +
            1 / 2 * (1 - v) * Real.log ((1 - v) / (1 / 2 * (1 - v)))) +
          (1 / 2 * u * Real.log (u / (1 / 2 * (v + u))) +
            1 / 2 * (1 - u) * Real.log ((1 - u) / (1 / 2 * (1 - u))) +
            1 / 2 * 0 * Real.log (0 / (1 / 2 * (1 - v)))) at hMI
        linarith
      rw [condKLDivReal_def, Fintype.sum_bool, toReal_uniformFintype_bool,
        toReal_uniformFintype_bool]
      rcases huv_zero with hu0 | hv0
      · have hKL_f :
            discreteKLDiv
              (fun y ↦ (V false y).toReal)
              (fun y ↦ (binaryErasureChannel ε hε0 hε1 false y).toReal) =
            Real.log (1 / (1 - ε)) := by
          rw [discreteKLDiv_eq_sum, sum_option_bool, hV_ft, hV_ff]
          change u * _ + (1 - u) * _ + _ = _
          rw [hu0]
          simp [ENNReal.toReal_ofReal h1m]
        have hKL_t :
            0 ≤ discreteKLDiv
              (fun y ↦ (V true y).toReal)
              (fun y ↦ (binaryErasureChannel ε hε0 hε1 true y).toReal) := by
          refine discreteKLDiv_nonneg
            (fun _ ↦ ENNReal.toReal_nonneg)
            (fun _ ↦ ENNReal.toReal_nonneg)
            (PMF.sum_toReal_eq_one (V true))
            (PMF.sum_toReal_eq_one (binaryErasureChannel ε hε0 hε1 true))
            (fun y hWy ↦ ?_)
          have hWy0 : binaryErasureChannel ε hε0 hε1 true y = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp hWy |>.resolve_right
              ((binaryErasureChannel ε hε0 hε1 true).apply_ne_top y)
          have hVy0 : V true y = 0 := by
            by_contra hVy
            exact hac true y hPt_ne hVy hWy0
          simp [hVy0]
        linarith
      · have hKL_t :
            discreteKLDiv
              (fun y ↦ (V true y).toReal)
              (fun y ↦ (binaryErasureChannel ε hε0 hε1 true y).toReal) =
            Real.log (1 / (1 - ε)) := by
          rw [discreteKLDiv_eq_sum, sum_option_bool, hV_tf, hV_tt]
          change v * _ + _ + (1 - v) * _ = _
          rw [hv0]
          simp [ENNReal.toReal_ofReal h1m]
        have hKL_f :
            0 ≤ discreteKLDiv
              (fun y ↦ (V false y).toReal)
              (fun y ↦ (binaryErasureChannel ε hε0 hε1 false y).toReal) := by
          refine discreteKLDiv_nonneg
            (fun _ ↦ ENNReal.toReal_nonneg)
            (fun _ ↦ ENNReal.toReal_nonneg)
            (PMF.sum_toReal_eq_one (V false))
            (PMF.sum_toReal_eq_one (binaryErasureChannel ε hε0 hε1 false))
            (fun y hWy ↦ ?_)
          have hWy0 : binaryErasureChannel ε hε0 hε1 false y = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp hWy |>.resolve_right
              ((binaryErasureChannel ε hε0 hε1 false).apply_ne_top y)
          have hVy0 : V false y = 0 := by
            by_contra hVy
            exact hac false y hPf_ne hVy hWy0
          simp [hVy0]
        linarith
    · rw [condKLDiv_of_not_isCondAbsCont hac]
      exact le_top

/-- Real-valued Omura strong converse exponent of the binary erasure channel at $R = \log 2$:
$K_{\mathrm{O}}(\log 2) = \frac{1}{2} \log \frac{1}{1 - \epsilon}$
(Section IV-B, line 584). -/
theorem omuraExponentReal_binaryErasureChannel_log_two
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_lt : ε < 1) :
    omuraExponentReal (binaryErasureChannel ε hε0 hε1) (Real.log 2) =
      (1 / 2 : ℝ) * Real.log (1 / (1 - ε)) := by
  rw [omuraExponentReal_def, omuraExponent_binaryErasureChannel_log_two ε hε0 hε1 hε_lt,
    EReal.toReal_coe]

/-- Exact formula for the gap $K_{\mathrm{O}}(\log 2) - K_{\mathrm{DK}}(\log 2)$ of the binary
erasure channel at rate $R = \log 2$:
$\frac{1}{2} \log \frac{1}{1 - \epsilon} - \log \frac{2}{2 - \epsilon} =
\frac{1}{2} \log(1 + \frac{\epsilon^2}{4(1 - \epsilon)})$ (Section IV-B, lines 584–588). -/
theorem omura_dueckKorner_gap_binaryErasureChannel_log_two
    {ε : ℝ} (hε_lt : ε < 1) :
    (1 / 2 : ℝ) * Real.log (1 / (1 - ε)) - Real.log (2 / (2 - ε)) =
      (1 / 2 : ℝ) * Real.log (1 + ε ^ 2 / (4 * (1 - ε))) := by
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 0 < 2 - ε := by linarith
  have hdiv2 : 0 < 2 / (2 - ε) := div_pos zero_lt_two h2
  have hlog_sq : Real.log (2 / (2 - ε)) = (1 / 2 : ℝ) * Real.log ((2 / (2 - ε)) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hlog_sq, ← mul_sub, ← Real.log_div (div_pos zero_lt_one h1).ne' (sq_pos_of_pos hdiv2).ne']
  congr 2
  field_simp
  ring

/-- For every $\epsilon \in (0, 1)$, the gap
$\frac{1}{2} \log(1 + \frac{\epsilon^2}{4(1 - \epsilon)})$ between Omura's and Dueck–Körner's
strong converse exponents at $R = \log 2$ for the binary erasure channel is strictly positive
(Section IV-B, line 588). -/
theorem omura_dueckKorner_gap_binaryErasureChannel_log_two_pos
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    0 < (1 / 2 : ℝ) * Real.log (1 + ε ^ 2 / (4 * (1 - ε))) := by
  apply mul_pos (by norm_num)
  apply Real.log_pos
  have h1 : 0 < 1 - ε := by linarith
  have hfrac : 0 < ε ^ 2 / (4 * (1 - ε)) :=
    div_pos (sq_pos_of_pos hε_pos) (by linarith)
  linarith

end Papers.arxiv_2610_05791
