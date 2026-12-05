module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_20152.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Generalized Random Access Problem for Linear Codes: Expectation Formula and Basic Properties

Formalizes under standard Lean axioms the binomial-harmonic identities, general subset-counting
expectation formula, and basic structural properties and interpolation monotonicity from
Sections 3.1 and 3.2 (plus zero-column monotonicity from Section 2.1) of Gruica, Petrillo, and
Zullo (`arXiv:2608.20152v1`).

## Main declarations

- **General expectation formula and binomial-harmonic identities** (Section 3.1):
  `sum_neg_one_pow_choose_div`, `sum_choose_div_choose_pred`, `lintegral_recoveryTimeENat_ne_top`,
  `expectedRecoveryTime_updateCol_le_of_eq_zero`, `expectedRecoveryTime_eq`, and
  `expectedRecoveryTime_eq_rat`.
- **Basic properties and interpolation monotonicity** (Section 3.2):
  `alphaCount_le_choose`, `alphaCount_eq_zero_of_lt`, `alphaCount_self`,
  `expectedRecoveryTime_mono_left`, `isRecoveringSet_upward_closed`,
  `alphaCount_mul_sub_le_mul_succ`, `alphaCount_div_choose_mono`,
  `alphaCount_div_choose_le_of_le`, `recoveryTimeENat_singleton_le_le_univ`, and
  `expectedRecoveryTime_singleton_le_le_univ`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 2.1:
    `expectedRecoveryTime_updateCol_le_of_eq_zero`.
  - Section 3.1:
    `sum_neg_one_pow_choose_div`, `sum_choose_div_choose_pred`,
    `lintegral_recoveryTimeENat_ne_top`, `expectedRecoveryTime_eq`, `expectedRecoveryTime_eq_rat`.
  - Section 3.2: `alphaCount_le_choose`, `alphaCount_eq_zero_of_lt`,
    `alphaCount_self`, `expectedRecoveryTime_mono_left`, `isRecoveringSet_upward_closed`,
    `alphaCount_mul_sub_le_mul_succ`, `alphaCount_div_choose_mono`,
    `alphaCount_div_choose_le_of_le`, `recoveryTimeENat_singleton_le_le_univ`,
    `expectedRecoveryTime_singleton_le_le_univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 3.1: Binomial-Harmonic Identities and General Expectation Formula -/

section BinomialHarmonicIdentities

private lemma alt_sum_inv_add_succ {K : Type*} [Field K] [CharZero K] (s m : ℕ) :
    ∑ j ∈ Finset.range (s + 2), (-1 : K) ^ j * ((s + 1).choose j : K) / ((m + j : ℕ) : K) =
    (∑ j ∈ Finset.range (s + 1), (-1 : K) ^ j * (s.choose j : K) / ((m + j : ℕ) : K)) -
    ∑ j ∈ Finset.range (s + 1), (-1 : K) ^ j * (s.choose j : K) / (((m + 1) + j : ℕ) : K) := by
  rw [Finset.sum_range_succ']
  have hpas : ∑ j ∈ Finset.range (s + 1),
      (-1 : K) ^ (j + 1) * ((s + 1).choose (j + 1) : K) / ((m + (j + 1) : ℕ) : K) =
      (∑ j ∈ Finset.range (s + 1), (-1 : K) ^ (j + 1) * (s.choose j : K) / ((m + (j + 1) : ℕ) : K))
      + ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ (j + 1) * (s.choose (j + 1) : K) / ((m + (j + 1) : ℕ) : K) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ s j, Nat.cast_add]; ring
  have hhead : (-1 : K) ^ 0 * ((s + 1).choose 0 : K) / ((m + 0 : ℕ) : K) +
      ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ (j + 1) * (s.choose (j + 1) : K) / ((m + (j + 1) : ℕ) : K) =
      ∑ j ∈ Finset.range (s + 1), (-1 : K) ^ j * (s.choose j : K) / ((m + j : ℕ) : K) := by
    rw [Finset.sum_range_succ _ s, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [Finset.sum_range_succ']; simp [add_comm]
  have hneg : ∑ j ∈ Finset.range (s + 1),
      (-1 : K) ^ (j + 1) * (s.choose j : K) / ((m + (j + 1) : ℕ) : K) =
      - ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ j * (s.choose j : K) / (((m + 1) + j : ℕ) : K) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hnat : m + (j + 1) = (m + 1) + j := (by omega)
      rw [hnat, pow_succ]; ring
  rw [hpas, hneg, ← hhead]; ring

private lemma alt_sum_inv_add {K : Type*} [Field K] [CharZero K] : ∀ s m : ℕ, 1 ≤ m →
    ∑ j ∈ Finset.range (s + 1), (-1 : K) ^ j * (s.choose j : K) / ((m + j : ℕ) : K) =
      ((m * (m + s).choose s : ℕ) : K)⁻¹ := by
  intro s; induction s with
  | zero => intro m _; simp
  | succ s ih =>
    intro m hm; rw [alt_sum_inv_add_succ, ih m hm, ih (m + 1) (by omega)]
    have h1 : (m + s + 1).choose (m + 1) = (m + s + 1).choose s := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ m + s + 1)]; congr 1; omega
    have ha : (m + 1 + s).choose s = (m + s + 1).choose (m + 1) := by rw [h1]; congr 1; omega
    have hb : (m + s).choose s = (m + s).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ m + s)]; congr 1; omega
    have hid1 : (m + 1) * (m + 1 + s).choose s = (m + s + 1) * (m + s).choose s := by
      rw [ha, hb, mul_comm (m + 1), ← Nat.add_one_mul_choose_eq (m + s) m]
    have hid2 : (s + 1) * (m + (s + 1)).choose (s + 1) = (m + s + 1) * (m + s).choose s := by
      have hadd : m + (s + 1) = (m + s) + 1 := (by omega)
      rw [hadd, mul_comm (s + 1), ← Nat.add_one_mul_choose_eq (m + s) s]
    push_cast
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hms0 : ((m + s).choose s : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left s m)).ne'
    have hms10 : (m : K) + (s : K) + 1 ≠ 0 := by exact_mod_cast (by omega : m + s + 1 ≠ 0)
    have hs10 : (s : K) + 1 ≠ 0 := by exact_mod_cast (by omega : s + 1 ≠ 0)
    have hid1K : ((m : K) + 1) * ((m + 1 + s).choose s : K) =
        ((m : K) + (s : K) + 1) * ((m + s).choose s : K) := by exact_mod_cast hid1
    have hid2K : ((s : K) + 1) * ((m + (s + 1)).choose (s + 1) : K) =
        ((m : K) + (s : K) + 1) * ((m + s).choose s : K) := by exact_mod_cast hid2
    rw [hid1K]
    have hcomb1 : ((m : K) * ((m + s).choose s : K))⁻¹ -
        (((m : K) + (s : K) + 1) * ((m + s).choose s : K))⁻¹ =
        ((s : K) + 1) / ((m : K) * ((m : K) + (s : K) + 1) * ((m + s).choose s : K)) := by
      field_simp; ring
    have hcomb2 : ((m : K) * ((m + (s + 1)).choose (s + 1) : K))⁻¹ =
        ((s : K) + 1) / ((m : K) * (((s : K) + 1) * ((m + (s + 1)).choose (s + 1) : K))) := by
      field_simp
    rw [hcomb1, hcomb2, hid2K]; ring

/-- Alternating binomial-harmonic identity for `0 ≤ s < n`:
`∑ j ∈ range (s + 1), (-1)^j * choose s j * (n / (n - s + j)) = (choose (n - 1) s)⁻¹`. -/
theorem sum_neg_one_pow_choose_div {K : Type*} [Field K] [CharZero K]
    {n s : ℕ} (hs : s < n) :
    ∑ j ∈ Finset.range (s + 1),
      (-1 : K) ^ j * (s.choose j : K) * ((n : K) / ((n - s + j : ℕ) : K)) =
      ((n - 1).choose s : K)⁻¹ := by
  have hm : 1 ≤ n - s := (by omega)
  have hrew : ∑ j ∈ Finset.range (s + 1),
      (-1 : K) ^ j * (s.choose j : K) * ((n : K) / ((n - s + j : ℕ) : K)) =
      (n : K) * ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ j * (s.choose j : K) / (((n - s) + j : ℕ) : K) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, alt_sum_inv_add s (n - s) hm, Nat.sub_add_cancel hs.le]
  have hid := Nat.choose_mul_succ_eq (n - 1) s
  have hn1 : n - 1 + 1 = n := (by omega)
  rw [hn1] at hid
  have hidK : ((n - 1).choose s : K) * (n : K) =
      (n.choose s : K) * ((n - s : ℕ) : K) := by exact_mod_cast hid
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, mul_comm ((n - s : ℕ) : K), ← hidK, mul_comm ((n - 1).choose s : K), mul_inv,
    mul_inv_cancel_left₀ hn0]

private lemma sum_Ico_choose_eq (c n : ℕ) (hcn : c ≤ n) :
    ∑ s ∈ Finset.Ico c n, s.choose c = n.choose (c + 1) := by
  induction n with
  | zero => have hc0 : c = 0 := (by omega); rw [hc0]; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hcn with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), Nat.choose_succ_succ n c, add_comm]

private lemma sum_choose_div_choose_pred_aux {K : Type*} [Field K] [CharZero K] :
    ∀ d c : ℕ, 1 ≤ c →
      ∑ s ∈ Finset.Ico c (c + d), ((d : ℕ).choose (s - c) : K) / ((c + d - 1).choose s : K) =
        ((c + d : ℕ) : K) * ((harmonic (c + d) : K) - (harmonic c : K)) := by
  intro d; induction d with
  | zero => intro c _; simp
  | succ d ih =>
    intro c hc
    have hico : Finset.Ico c (c + (d + 1)) = insert c (Finset.Ico (c + 1) (c + (d + 1))) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hstep : ∑ s ∈ Finset.Ico c (c + (d + 1)),
          (((d + 1 : ℕ).choose (s - c) : K) / ((c + (d + 1) - 1).choose s : K)) =
        (∑ s ∈ Finset.Ico (c + 1) (c + (d + 1)),
          ((d.choose (s - (c + 1)) : K) / ((c + (d + 1) - 1).choose s : K))) +
        ∑ s ∈ Finset.Ico c (c + (d + 1)), ((d.choose (s - c) : K) / ((c + d).choose s : K)) := by
      conv_lhs => rw [hico]
      conv_rhs => rhs; rw [hico]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : (((d + 1 : ℕ).choose (c - c) : K) / ((c + (d + 1) - 1).choose c : K)) =
          ((d.choose (c - c) : K) / ((c + d).choose c : K)) := by
        have h3 : c + (d + 1) - 1 = c + d := (by omega)
        have hsub0 : c - c = 0 := Nat.sub_self c
        rw [h3, hsub0, Nat.choose_zero_right, Nat.choose_zero_right]
      have hrest : ∑ s ∈ Finset.Ico (c + 1) (c + (d + 1)),
            (((d + 1 : ℕ).choose (s - c) : K) / ((c + (d + 1) - 1).choose s : K)) =
          (∑ s ∈ Finset.Ico (c + 1) (c + (d + 1)),
            ((d.choose (s - (c + 1)) : K) / ((c + (d + 1) - 1).choose s : K))) +
          ∑ s ∈ Finset.Ico (c + 1) (c + (d + 1)),
            ((d.choose (s - c) : K) / ((c + d).choose s : K)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Ico] at hs
        have h3 : c + (d + 1) - 1 = c + d := (by omega)
        have h4 : s - c = (s - (c + 1)) + 1 := (by omega)
        rw [h3, h4, Nat.choose_succ_succ d (s - (c + 1)), Nat.cast_add, add_div]
      rw [h0, hrest]; ring
    have hid_sum : ∑ s ∈ Finset.Ico c (c + (d + 1)),
        ((d.choose (s - c) : K) / ((c + d).choose s : K)) =
        ((c + (d + 1) : ℕ) : K) / ((c + 1 : ℕ) : K) := by
      have hterm : ∀ s ∈ Finset.Ico c (c + (d + 1)),
          ((d.choose (s - c) : K) / ((c + d).choose s : K)) =
          ((s.choose c : K) / ((c + d).choose c : K)) := by
        intro s hs; rw [Finset.mem_Ico] at hs
        have hmul := Nat.choose_mul (n := c + d) (k := s) (s := c) (by omega)
        have hcd : c + d - c = d := (by omega)
        rw [hcd] at hmul
        have hmulK : ((c + d).choose s : K) * (s.choose c : K) =
            ((c + d).choose c : K) * (d.choose (s - c) : K) := by exact_mod_cast hmul
        have hc1 : ((c + d).choose s : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hc2 : ((c + d).choose c : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [div_eq_div_iff hc1 hc2, mul_comm (d.choose (s - c) : K), ← hmulK, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum,
        sum_Ico_choose_eq c (c + (d + 1)) (by omega)]
      have hsucc := Nat.add_one_mul_choose_eq (c + d) c
      have hadd : c + (d + 1) = (c + d) + 1 := (by omega)
      rw [← hadd] at hsucc
      have hsuccK : ((c + (d + 1) : ℕ) : K) * ((c + d).choose c : K) =
          ((c + (d + 1)).choose (c + 1) : K) * ((c + 1 : ℕ) : K) := by exact_mod_cast hsucc
      have hc1 : ((c + d).choose c : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : ((c + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hc1 hc2, hsuccK]
    have hadd_assoc : c + 1 + d = c + (d + 1) := (by omega)
    have ih' := ih (c + 1) (by omega)
    rw [hadd_assoc] at ih'
    rw [hstep, ih', hid_sum, harmonic_succ c, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]; ring

/-- Binomial-harmonic tail identity for `1 ≤ c ≤ n`:
`∑ s ∈ Ico c n, choose (n - c) (s - c) / choose (n - 1) s = n * (H_n - H_c)`. -/
theorem sum_choose_div_choose_pred {K : Type*} [Field K] [CharZero K]
    {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) :
    ∑ s ∈ Finset.Ico c n, ((n - c).choose (s - c) : K) / ((n - 1).choose s : K) =
      (n : K) * ((harmonic n : K) - (harmonic c : K)) := by
  obtain ⟨d, hd⟩ : ∃ d, n = c + d := ⟨n - c, (Nat.add_sub_cancel' hcn).symm⟩
  subst hd; simpa using sum_choose_div_choose_pred_aux (K := K) d c hc

end BinomialHarmonicIdentities

section ExpectationFormula
variable {F : Type*} [Field F] {k n : ℕ}

private lemma enat_toENNReal_eq_tsum_indicator (x : ℕ∞) : x.toENNReal =
    ∑' k : ℕ, Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} (fun _ ↦ 1) x := by
  cases x with
  | top =>
    have h1 : ∀ k : ℕ, Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}
        (fun _ ↦ (1 : ℝ≥0∞)) ⊤ = 1 :=
      fun k ↦ Set.indicator_of_mem (Set.mem_ofPred_eq.mpr le_top) _
    simp_rw [h1]; simp
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ Set.indicator_of_notMem
      (fun hle ↦ (Finset.mem_range.not.mp hk) (Nat.cast_le.mp (Set.mem_ofPred_eq.mp hle))) _]
    have hmem : ∀ k ∈ Finset.range n, Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}
        (fun _ ↦ (1 : ℝ≥0∞)) (n : ℕ∞) = 1 := fun k hk ↦
      Set.indicator_of_mem (Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk))) _
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ENat.toENNReal_coe]

private lemma lintegral_enat_toENNReal_eq_tsum_ge_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → ℕ∞} (hτ : Measurable τ) :
    ∫⁻ ω, (τ ω).toENNReal ∂μ = ∑' k : ℕ, μ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} := by
  simp_rw [enat_toENNReal_eq_tsum_indicator]
  have hm : ∀ k : ℕ, AEMeasurable (fun ω ↦ Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}
      (fun _ ↦ (1 : ℝ≥0∞)) (τ ω)) μ := fun k ↦
    (measurable_const.indicator (Set.to_countable _).measurableSet).comp_aemeasurable
      hτ.aemeasurable
  rw [lintegral_tsum hm]
  refine tsum_congr fun k ↦ ?_
  have hind : (fun ω ↦ Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}
      (fun _ ↦ (1 : ℝ≥0∞)) (τ ω)) =
      Set.indicator {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} 1 := by
    ext ω; simp [Set.indicator_apply]
  rw [hind]
  exact lintegral_indicator_one
    (hτ (Set.to_countable {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}).measurableSet)

private noncomputable def finRangeEquiv (r : ℕ) : Fin r ≃ Finset.range r where
  toFun t := ⟨t.1, Finset.mem_range.mpr t.2⟩
  invFun t := ⟨t.1, Finset.mem_range.mp t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma observedSet_eq_image_comp (ω : ℕ → Fin n) (r : ℕ) : observedSet ω r =
    Finset.univ.image (fun t : Fin r ↦ (Finset.range r).restrict ω (finRangeEquiv r t)) := by
  ext j; simp only [observedSet_def, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
    finRangeEquiv, true_and]
  exact ⟨fun ⟨t, ht, htj⟩ ↦ ⟨⟨t, ht⟩, htj⟩, fun ⟨t, htj⟩ ↦ ⟨t.1, t.2, htj⟩⟩

private lemma samplingMeasure_observedSet_eq {n : ℕ} (hn : 0 < n) (r : ℕ)
    (Q : Finset (Fin n) → Prop) [DecidablePred Q] :
    ((samplingMeasure n) {ω | Q (observedSet ω r)}).toReal =
      ((Finset.univ.filter fun f : Fin r → Fin n ↦ Q (Finset.univ.image f)).card : ℝ) /
        (n : ℝ) ^ r := by
  have _ : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  let A : Finset (Finset.range r → Fin n) :=
    Finset.univ.filter fun g ↦ Q (Finset.univ.image fun t : Fin r ↦ g (finRangeEquiv r t))
  have hpre : {ω : ℕ → Fin n | Q (observedSet ω r)} =
      (Finset.range r).restrict ⁻¹' (A : Set (Finset.range r → Fin n)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, A, ← observedSet_eq_image_comp]
  rw [hpre, samplingMeasure_def, ← Measure.map_apply (Finset.measurable_restrict _) A.measurableSet,
    Measure.infinitePi_map_restrict]
  have hpi : (Measure.pi (fun _ : Finset.range r ↦ uniformFinMeasure n))
      (A : Set (Finset.range r → Fin n)) = (A.card : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ r := by
    have hA : (A : Set (Finset.range r → Fin n)) = ⋃ x ∈ A, ({x} : Set _) := by ext x; simp
    rw [hA, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    have hsing : ∀ g : Finset.range r → Fin n,
        (Measure.pi (fun _ : Finset.range r ↦ uniformFinMeasure n)) {g} =
          ((n : ℝ≥0∞)⁻¹) ^ r := fun g ↦ by
      rw [Measure.pi_singleton]; simp [uniformFinMeasure_def]
    rw [Finset.sum_congr rfl fun g _ ↦ hsing g, Finset.sum_const, nsmul_eq_mul]
  rw [hpi, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]
  congr 2; refine Finset.card_bij (fun g _ t ↦ g (finRangeEquiv r t)) ?_ ?_ ?_
  · intro g hg; simpa [A] using hg
  · intro g₁ _ g₂ _ h; funext ⟨t, ht⟩; exact congrFun h ⟨t, Finset.mem_range.mp ht⟩
  · intro f hf; refine ⟨fun t ↦ f ((finRangeEquiv r).symm t), ?_, ?_⟩
    · simpa [A] using hf
    · ext t; simp

private lemma card_image_eq_univ_eq (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ((Finset.univ.filter fun f : Fin r → α ↦ Finset.univ.image f = Finset.univ).card : ℝ) =
      ∑ j ∈ Finset.range (Fintype.card α + 1),
        (-1 : ℝ) ^ j * ((Fintype.card α).choose j : ℝ) *
          ((Fintype.card α - j : ℕ) : ℝ) ^ r := by
  classical
  have hind : ∀ f : Fin r → α, (if Finset.univ.image f = Finset.univ then (1 : ℝ) else 0) =
      ∏ a : α, (1 - if ∀ t : Fin r, f t ≠ a then (1 : ℝ) else 0) := by
    intro f; split_ifs with hf
    · symm; refine Finset.prod_eq_one fun a _ ↦ ?_
      have ha : a ∈ Finset.univ.image f := hf ▸ Finset.mem_univ a
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha; simp
    · have hex : ∃ a : α, ∀ t : Fin r, f t ≠ a := by
        by_contra h; push Not at h
        exact hf (Finset.eq_univ_iff_forall.mpr fun a ↦
          let ⟨t, ht⟩ := h a; Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
      obtain ⟨a, ha⟩ := hex
      symm; refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      by_cases h : ∀ t : Fin r, f t ≠ a
      · simp [h]
      · exact absurd ha h
  rw [Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hind,
    Finset.prod_sub (fun _ : α ↦ (1 : ℝ))
      (fun a ↦ if ∀ t : Fin r, _ ≠ a then (1 : ℝ) else 0) Finset.univ,
    Finset.prod_const_one, mul_one]
  rw [Finset.sum_comm]
  have hterm : ∀ T ∈ (Finset.univ : Finset α).powerset,
      ∑ f : Fin r → α, (-1 : ℝ) ^ T.card *
        (∏ a ∈ T, if ∀ t : Fin r, f t ≠ a then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ T.card * ((Fintype.card α - T.card : ℕ) : ℝ) ^ r := by
    intro T _; rw [← Finset.mul_sum]; congr 1
    have hsum_prod : (∑ f : Fin r → α, ∏ a ∈ T, if ∀ t : Fin r, f t ≠ a then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun f : Fin r → α ↦ ∀ t : Fin r, f t ∉ T).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs with hf
      · refine Finset.prod_eq_one fun a ha ↦ ?_
        have ha' : ∀ t : Fin r, f t ≠ a := fun t hft ↦ hf t (hft ▸ ha)
        simp [ha']
      · push Not at hf; obtain ⟨t, ht⟩ := hf
        have hnot : ¬ ∀ u : Fin r, f u ≠ f t := fun h ↦ h t rfl
        exact @Finset.prod_eq_zero α ℝ _ (fun a ↦ if ∀ t : Fin r, f t ≠ a then (1 : ℝ) else 0)
          T (f t) ht (by simp [hnot])
    have heq : Fintype.card {f : Fin r → α // ∀ t : Fin r, f t ∉ T} =
        Fintype.card (Fin r → {a : α // a ∉ T}) := Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ t ↦ ⟨f t, hf t⟩, invFun := fun g ↦ ⟨fun t ↦ (g t).1, fun t ↦ (g t).2⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe] at heq
    rw [hsum_prod, heq, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset α).powerset) (t := Finset.range (Fintype.card α + 1))
    (g := Finset.card) (f := fun T ↦ (-1 : ℝ) ^ T.card * ((Fintype.card α - T.card : ℕ) : ℝ) ^ r)
    (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans_eq Finset.card_univ)))
  rw [← hfib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (Finset.univ : Finset α).powerset.filter (fun T ↦ T.card = j) =
      (Finset.univ : Finset α).powersetCard j := by ext T; simp [Finset.mem_powersetCard]
  have hcongr : ∑ T ∈ (Finset.univ : Finset α).powerset.filter (fun T ↦ T.card = j),
      (-1 : ℝ) ^ T.card * ((Fintype.card α - T.card : ℕ) : ℝ) ^ r =
      ∑ _T ∈ (Finset.univ : Finset α).powersetCard j,
        (-1 : ℝ) ^ j * ((Fintype.card α - j : ℕ) : ℝ) ^ r := by
    rw [hfilt]; exact Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring

private lemma card_image_eq_finset_eq (r n : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card =
      (Finset.univ.filter fun f : Fin r → S ↦ Finset.univ.image f = Finset.univ).card := by
  refine Finset.card_bij (fun f hf t ↦ ⟨f t, by
    have himg := (Finset.mem_filter.mp hf).2
    rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ t)⟩) ?_ ?_ ?_
  · intro f hf; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    ext ⟨y, hy⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, iff_true]
    have himg := (Finset.mem_filter.mp hf).2
    rw [← himg, Finset.mem_image] at hy; obtain ⟨t, _, rfl⟩ := hy; exact ⟨t, rfl⟩
  · intro f₁ _ f₂ _ h; funext t; exact congrArg Subtype.val (congrFun h t)
  · intro g hg
    refine ⟨fun t ↦ (g t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext t; rfl⟩
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩; exact (g t).2
    · intro hy; have himg := (Finset.mem_filter.mp hg).2
      have hmem : (⟨y, hy⟩ : S) ∈ Finset.univ.image g := himg ▸ Finset.mem_univ _
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem; exact ⟨t, Subtype.ext_iff.mp ht⟩

private lemma prob_succ_le_recoveryTimeENat_eq (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) (r : ℕ) :
    ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal =
      ∑ s ∈ Finset.range n, ((n.choose s - alphaCount G I s : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ j * (s.choose j : ℝ) * (((s - j : ℕ) : ℝ) / (n : ℝ)) ^ r := by
  classical
  have ⟨i₀, _⟩ := hI
  have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  have h1 : {ω : ℕ → Fin n | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω} =
      {ω : ℕ → Fin n | ¬ IsRecoveringSet G I (observedSet ω r)} :=
    Set.ext fun ω ↦ succ_le_recoveryTimeENat_iff_not_isRecoveringSet G hI ω r
  rw [h1, samplingMeasure_observedSet_eq hn r (fun S ↦ ¬ IsRecoveringSet G I S)]
  let B : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ ¬ IsRecoveringSet G I S
  have hpart : ((Finset.univ.filter fun f : Fin r → Fin n ↦
      ¬ IsRecoveringSet G I (Finset.univ.image f)).card : ℝ) = ∑ S ∈ B,
      ((Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card : ℝ) := by
    have hbi : Finset.univ.filter (fun f : Fin r → Fin n ↦
        ¬ IsRecoveringSet G I (Finset.univ.image f)) = B.biUnion (fun S ↦
        Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S) := by ext f; simp [B]
    have hcard : (Finset.univ.filter fun f : Fin r → Fin n ↦
        ¬ IsRecoveringSet G I (Finset.univ.image f)).card = ∑ S ∈ B,
        (Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card := by
      rw [hbi, Finset.card_biUnion]; intro S₁ _ S₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro f hf₁ hf₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      exact hne (hf₁.symm.trans hf₂)
    exact_mod_cast hcard
  rw [hpart]
  have hfib : ∑ S ∈ B,
      ((Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card : ℝ) =
      ∑ s ∈ Finset.range (n + 1), ∑ S ∈ B.filter (fun S ↦ S.card = s),
        ((Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)))) _).symm
  rw [hfib, Finset.sum_range_succ]
  have hemp : B.filter (fun S ↦ S.card = n) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS.2)
    rw [huniv] at hS; exact hS.1.2 (isRecoveringSet_univ_of_rank_eq G hG I)
  rw [hemp, Finset.sum_empty, add_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcongr : ∑ S ∈ B.filter (fun S ↦ S.card = s),
      ((Finset.univ.filter fun f : Fin r → Fin n ↦ Finset.univ.image f = S).card : ℝ) =
      ∑ _S ∈ B.filter (fun S ↦ S.card = s), ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) ^ r :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [card_image_eq_finset_eq, card_image_eq_univ_eq r S, Fintype.card_coe,
        (Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hBfilt : (B.filter fun S ↦ S.card = s).card = n.choose s - alphaCount G I s := by
    have heq : B.filter (fun S ↦ S.card = s) =
        ((Finset.univ : Finset (Fin n)).powersetCard s).filter
          (fun S ↦ ¬ IsRecoveringSet G I S) := by ext S; simp [B, Finset.mem_powersetCard, and_comm]
    rw [heq, card_not_isRecoveringSet_eq_choose_sub_alphaCount]
  rw [hBfilt, mul_div_assoc, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc, div_pow]

private lemma summable_prob_succ_le (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) (hn : 0 < n) : Summable fun r : ℕ ↦
      ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal := by
  simp_rw [prob_succ_le_recoveryTimeENat_eq G hG I hI]
  refine summable_sum fun s hs ↦ Summable.mul_left _ (summable_sum fun j hj ↦ ?_)
  refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
  rw [div_lt_one (Nat.cast_pos.mpr hn)]
  exact_mod_cast (by have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hj; omega :
    s - j < n)

/-- For full-rank `G` and nonempty `I`,
`∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂samplingMeasure n ≠ ⊤`. -/
theorem lintegral_recoveryTimeENat_ne_top (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := by
  rw [lintegral_enat_toENNReal_eq_tsum_ge_succ (samplingMeasure n)
    (measurable_recoveryTimeENat G I)]
  have ⟨i₀, _⟩ := hI
  have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  have hprob : IsProbabilityMeasure (samplingMeasure n) := isProbabilityMeasure_samplingMeasure hn
  let p : ℕ → ℝ := fun r ↦
    ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal
  have hsumm : Summable p := summable_prob_succ_le G hG I hI hn
  have hmeas_eq : (fun r : ℕ ↦
      (samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}) =
      fun r ↦ ENNReal.ofReal (p r) :=
    funext fun r ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hmeas_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
  exact ENNReal.ofReal_ne_top

private lemma lintegral_recoveryTimeENat_ne_top_of_rank_eq
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) (I : Finset (Fin k)) :
    ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have h1 : ∀ ω, recoveryTimeENat G ∅ ω = 1 := fun ω ↦ le_antisymm
      (by rw [recoveryTimeENat_def]; exact iInf_le_of_le 1 (iInf_le_of_le le_rfl
        (iInf_le_of_le (isRecoveringSet_empty_left G _) le_rfl))) (one_le_recoveryTimeENat G ∅ ω)
    simp_rw [h1]; simp only [ENat.toENNReal_one, lintegral_const, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [samplingMeasure_def, Measure.infinitePi, dite_eq_right (fun h ↦ by
        have h1 := (h 0).measure_univ; simp [uniformFinMeasure_def] at h1)]; simp
    · have hprob : IsProbabilityMeasure (samplingMeasure n) :=
        isProbabilityMeasure_samplingMeasure hn
      exact measure_ne_top _ _
  · exact lintegral_recoveryTimeENat_ne_top G hG I hI

/-- Replacing a zero column of `G` with any column `v` cannot increase expected recovery time. -/
theorem expectedRecoveryTime_updateCol_le_of_eq_zero
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (j : Fin n) (hj : G.col j = 0) (v : Fin k → F) :
    expectedRecoveryTime (G.updateCol j v) I ≤ expectedRecoveryTime G I := by
  have hrec : ∀ S : Finset (Fin n),
      IsRecoveringSet G I S → IsRecoveringSet (G.updateCol j v) I S := by
    intro S hS i hi
    have hspan : Submodule.span F (G.col '' (S : Set (Fin n))) ≤
        Submodule.span F ((G.updateCol j v).col '' (S : Set (Fin n))) := by
      rw [Submodule.span_le]; rintro _ ⟨j', hj', rfl⟩
      rcases eq_or_ne j' j with rfl | hne
      · rw [hj]; exact Submodule.zero_mem _
      · have hcol : G.col j' = (G.updateCol j v).col j' := by
          ext r; simp [Matrix.col_apply, Matrix.updateCol_ne hne]
        rw [hcol]; exact Submodule.subset_span ⟨j', hj', rfl⟩
    exact hspan (hS i hi)
  have htau : ∀ ω, recoveryTimeENat (G.updateCol j v) I ω ≤ recoveryTimeENat G I ω := fun ω ↦ by
    rw [recoveryTimeENat_def, recoveryTimeENat_def]
    exact le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hS ↦
      iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le (hrec _ hS) le_rfl))
  rw [expectedRecoveryTime_def, expectedRecoveryTime_def]
  exact ENNReal.toReal_mono (lintegral_recoveryTimeENat_ne_top_of_rank_eq G hG I)
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono (htau ω))

private lemma expectedRecoveryTime_eq_tsum_prob_succ_le (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) (hI : I.Nonempty) (hn : 0 < n) :
    expectedRecoveryTime G I = ∑' r : ℕ,
      ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal := by
  have hprob : IsProbabilityMeasure (samplingMeasure n) := isProbabilityMeasure_samplingMeasure hn
  let p : ℕ → ℝ := fun r ↦
    ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal
  have hp_summ : Summable p := summable_prob_succ_le G hG I hI hn
  rw [expectedRecoveryTime_def, lintegral_enat_toENNReal_eq_tsum_ge_succ (samplingMeasure n)
    (measurable_recoveryTimeENat G I)]
  have hmeas_eq : (fun r : ℕ ↦
      (samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}) =
      fun r ↦ ENNReal.ofReal (p r) :=
    funext fun r ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hmeas_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hp_summ,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma tsum_prob_succ_le_eq (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) (hn : 0 < n) :
    (∑' r : ℕ, ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal) =
      ∑ s ∈ Finset.range n,
        (((n.choose s : ℝ) - (alphaCount G I s : ℝ)) * ((n - 1).choose s : ℝ)⁻¹) := by
  have hgeom_summ : ∀ s ∈ Finset.range n, ∀ j ∈ Finset.range (s + 1), Summable fun r : ℕ ↦
      (-1 : ℝ) ^ j * (s.choose j : ℝ) * (((s - j : ℕ) : ℝ) / (n : ℝ)) ^ r := by
    intro s hs j hj
    refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
    rw [div_lt_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (by have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hj; omega :
      s - j < n)
  have hinner_summ : ∀ s ∈ Finset.range n, Summable fun r : ℕ ↦
      ((n.choose s - alphaCount G I s : ℕ) : ℝ) * ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * (s.choose j : ℝ) * (((s - j : ℕ) : ℝ) / (n : ℝ)) ^ r := fun s hs ↦
    Summable.mul_left _ (summable_sum fun j hj ↦ hgeom_summ s hs j hj)
  simp_rw [prob_succ_le_recoveryTimeENat_eq G hG I hI]
  rw [Summable.tsum_finsetSum hinner_summ]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt : s < n := Finset.mem_range.mp hs
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun j hj ↦ hgeom_summ s hs j hj)]
  have hgeom : ∑ j ∈ Finset.range (s + 1), ∑' r : ℕ,
      (-1 : ℝ) ^ j * (s.choose j : ℝ) * (((s - j : ℕ) : ℝ) / (n : ℝ)) ^ r =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * (s.choose j : ℝ) * ((n : ℝ) / ((n - s + j : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one (Nat.cast_pos.mpr hn)]; exact_mod_cast (by omega : s - j < n))]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsub_ne : (n : ℝ) - ((s - j : ℕ) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (by omega : s - j < n)))
    have hsub : ((n - s + j : ℕ) : ℝ) = (n : ℝ) - ((s - j : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hs_lt.le, Nat.cast_sub hj_le]; ring
    rw [hsub]; field_simp
  rw [hgeom, sum_neg_one_pow_choose_div hs_lt]
  have hle_cho : alphaCount G I s ≤ n.choose s := by
    classical
    rw [alphaCount_def]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  have hadd : ((n.choose s - alphaCount G I s : ℕ) : ℝ) + (alphaCount G I s : ℝ) =
      (n.choose s : ℝ) := by
    have hnat : n.choose s - alphaCount G I s + alphaCount G I s = n.choose s :=
      Nat.sub_add_cancel hle_cho
    exact_mod_cast hnat
  rw [eq_sub_iff_add_eq.mpr hadd]

private lemma sum_range_choose_div_choose_pred (n : ℕ) :
    ∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) := by
  have hterm1 : ∀ s ∈ Finset.range n,
      (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
    intro s hs; have hs_lt : s < n := Finset.mem_range.mp hs
    have hid := Nat.choose_mul_succ_eq (n - 1) s
    have hn1 : n - 1 + 1 = n := (by omega)
    rw [hn1] at hid
    have hidR : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
      exact_mod_cast hid
    have hc1 : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff hc1 hc2, ← hidR, mul_comm]
  rw [Finset.sum_congr rfl hterm1, ← Finset.sum_range_reflect]
  have href : ∑ s ∈ Finset.range n, (n : ℝ) / ((n - (n - 1 - s) : ℕ) : ℝ) =
      (n : ℝ) * ∑ s ∈ Finset.range n, ((s + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < n := Finset.mem_range.mp hs
    have hsub : n - (n - 1 - s) = s + 1 := (by omega)
    rw [hsub, div_eq_mul_inv]
  rw [href]; congr 1; rw [harmonic, Rat.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

/-- General subset-counting formula for the expected generalized random access time:
`𝔼[τ_I(G)] = n * H_n - ∑ s ∈ Ico 1 n, α_I(s) / choose (n - 1) s`. -/
theorem expectedRecoveryTime_eq (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    expectedRecoveryTime G I = (n : ℝ) * (harmonic n : ℝ) -
      ∑ s ∈ Finset.Ico 1 n, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) := by
  have ⟨i₀, _⟩ := hI
  have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  rw [expectedRecoveryTime_eq_tsum_prob_succ_le G hG I hI hn,
    tsum_prob_succ_le_eq G hG I hI hn]
  have hsplit_sub : ∑ s ∈ Finset.range n,
      (((n.choose s : ℝ) - (alphaCount G I s : ℝ)) * ((n - 1).choose s : ℝ)⁻¹) =
      (∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ)) -
        ∑ s ∈ Finset.range n, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hico0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit_sub, sum_range_choose_div_choose_pred n, hico0, Finset.sum_insert (by simp),
    alphaCount_zero_of_nonempty G hI, Nat.cast_zero, zero_div, zero_add]

/-- Rational form of the general expectation formula for `expectedRecoveryTime G I`. -/
theorem expectedRecoveryTime_eq_rat (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    expectedRecoveryTime G I = (((n : ℚ) * harmonic n -
      ∑ s ∈ Finset.Ico 1 n, (alphaCount G I s : ℚ) / ((n - 1).choose s : ℚ)) : ℝ) := by
  rw [expectedRecoveryTime_eq G hG I hI]; push_cast; rfl

end ExpectationFormula

/-! ### Section 3.2: Basic Properties and Interpolation Monotonicity -/

section BasicProperties
variable {F : Type*} [Field F] {k n : ℕ}

/-- The recovering-subset count satisfies `0 ≤ α_I(s) ≤ choose n s`. -/
theorem alphaCount_le_choose (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (s : ℕ) : alphaCount G I s ≤ n.choose s := by
  classical
  rw [alphaCount_def]
  exact (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- If `s < |I|`, then `α_I(s) = 0`. -/
theorem alphaCount_eq_zero_of_lt (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {s : ℕ} (hs : s < I.card) : alphaCount G I s = 0 := by
  classical
  rw [alphaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hrec
  let p : Submodule F (Fin k → F) := Submodule.span F (G.col '' (S : Set (Fin n)))
  have _ : Module.Finite F p := Module.Finite.span_of_finite F (S.finite_toSet.image G.col)
  have hli : LinearIndependent F (fun i : I ↦ (⟨Pi.single i.1 (1 : F), hrec i.1 i.2⟩ : p)) :=
    LinearIndependent.of_comp p.subtype
      ((Pi.linearIndependent_single_one (Fin k) F).comp Subtype.val Subtype.val_injective)
  have hle1 : I.card ≤ Module.finrank F p :=
    (Fintype.card_coe I).symm.trans_le hli.fintype_card_le_finrank
  have hrngS : Set.range (fun x : S ↦ G.col x.1) = G.col '' (S : Set (Fin n)) := by ext v; simp
  have hp_eq : p = Submodule.span F (Set.range fun x : S ↦ G.col x.1) := by
    dsimp [p]; rw [hrngS]
  have hle2 : Module.finrank F p ≤ s := by
    rw [hp_eq]
    exact (finrank_range_le_card (fun x : S ↦ G.col x.1)).trans_eq
      ((Fintype.card_coe S).trans (Finset.mem_powersetCard.mp hS).2)
  omega

/-- For full-rank `G`, `α_I(n) = 1`. -/
theorem alphaCount_self (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) : alphaCount G I n = 1 := by
  classical
  rw [alphaCount_def]
  have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hp, Finset.filter_singleton, ite_eq_left (isRecoveringSet_univ_of_rank_eq G hG I),
    Finset.card_singleton]

/-- If `I ⊆ J` and `G` has rank `k`, then `𝔼[τ_I(G)] ≤ 𝔼[τ_J(G)]`. -/
theorem expectedRecoveryTime_mono_left (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {I J : Finset (Fin k)} (hIJ : I ⊆ J) :
    expectedRecoveryTime G I ≤ expectedRecoveryTime G J := by
  rw [expectedRecoveryTime_def, expectedRecoveryTime_def]
  exact ENNReal.toReal_mono (lintegral_recoveryTimeENat_ne_top_of_rank_eq G hG J)
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono (recoveryTimeENat_anti_left G hIJ ω))

/-- Upward closure of recovering subsets: if `S` is `I`-recovering and `S ⊆ T`, then `T` is
`I`-recovering. -/
theorem isRecoveringSet_upward_closed (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) {S T : Finset (Fin n)}
    (hS : IsRecoveringSet G I S) (hST : S ⊆ T) : IsRecoveringSet G I T := hS.mono hST

/-- Double-counting inequality between consecutive recovering-subset counts:
`α_I(s) * (n - s) ≤ α_I(s + 1) * (s + 1)`. -/
theorem alphaCount_mul_sub_le_mul_succ (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (s : ℕ) :
    alphaCount G I s * (n - s) ≤ alphaCount G I (s + 1) * (s + 1) := by
  rcases le_or_gt n s with hns | hsn
  · simp [Nat.sub_eq_zero_of_le hns]
  · classical
    let A : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ IsRecoveringSet G I S
    let B : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard (s + 1)).filter fun T ↦ IsRecoveringSet G I T
    rw [alphaCount_def, alphaCount_def]; change A.card * (n - s) ≤ B.card * (s + 1)
    have hlow : ∀ S ∈ A, n - s ≤ (B.bipartiteAbove (· ⊆ ·) S).card := by
      intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      have himg : (Finset.univ \ S).image (fun j ↦ insert j S) ⊆
          B.bipartiteAbove (· ⊆ ·) S := by
        intro T hT; rw [Finset.mem_image] at hT; obtain ⟨j, hj, rfl⟩ := hT
        rw [Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨⟨Finset.subset_univ _, ?_⟩,
          isRecoveringSet_upward_closed G I hS.2 (Finset.subset_insert j S)⟩,
          Finset.subset_insert j S⟩
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2, hS.1.2]
      have hinj : Set.InjOn (fun j ↦ insert j S) (Finset.univ \ S : Finset (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ h; dsimp only at h
        have hmem : j₁ ∈ insert j₂ S := by rw [← h]; exact Finset.mem_insert_self j₁ S
        exact (Finset.mem_insert.mp hmem).resolve_right
          (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj₁)).2
      calc n - s = (Finset.univ \ S).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_fin, hS.1.2]
        _ = ((Finset.univ \ S).image (fun j ↦ insert j S)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (B.bipartiteAbove (· ⊆ ·) S).card := Finset.card_le_card himg
    have hhigh : ∀ T ∈ B, (A.bipartiteBelow (· ⊆ ·) T).card ≤ s + 1 := by
      intro T hT; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hsub : A.bipartiteBelow (· ⊆ ·) T ⊆ T.powersetCard s := by
        intro S hS; rw [Finset.mem_bipartiteBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact Finset.mem_powersetCard.mpr ⟨hS.2, hS.1.1.2⟩
      calc (A.bipartiteBelow (· ⊆ ·) T).card ≤ (T.powersetCard s).card := Finset.card_le_card hsub
        _ = (s + 1).choose s := by rw [Finset.card_powersetCard, hT.1.2]
        _ = s + 1 := Nat.choose_succ_self_right s
    exact Finset.card_nsmul_le_card_nsmul (· ⊆ ·) hlow hhigh

/-- Monotonicity of normalized recovering-subset counts: for `s < n`,
`α_I(s) / choose n s ≤ α_I(s + 1) / choose n (s + 1)`. -/
theorem alphaCount_div_choose_mono (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) {s : ℕ} (hs : s < n) :
    (alphaCount G I s : ℝ) / (n.choose s : ℝ) ≤
      (alphaCount G I (s + 1) : ℝ) / (n.choose (s + 1) : ℝ) := by
  have hc1 : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs.le)
  have hc2 : (0 : ℝ) < (n.choose (s + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  rw [div_le_div_iff₀ hc1 hc2]
  have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  suffices h : ((alphaCount G I s : ℝ) * (n.choose (s + 1) : ℝ)) * ((s + 1 : ℕ) : ℝ) ≤
      ((alphaCount G I (s + 1) : ℝ) * (n.choose s : ℝ)) * ((s + 1 : ℕ) : ℝ) from
    le_of_mul_le_mul_right h hs1
  have hchoR : (n.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
      (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n s
  have hineqR : (alphaCount G I s : ℝ) * ((n - s : ℕ) : ℝ) ≤
      (alphaCount G I (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast alphaCount_mul_sub_le_mul_succ G I s
  calc ((alphaCount G I s : ℝ) * (n.choose (s + 1) : ℝ)) * ((s + 1 : ℕ) : ℝ)
      = (alphaCount G I s : ℝ) * ((n.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by ring
    _ = ((alphaCount G I s : ℝ) * ((n - s : ℕ) : ℝ)) * (n.choose s : ℝ) := by rw [hchoR]; ring
    _ ≤ ((alphaCount G I (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) * (n.choose s : ℝ) :=
        mul_le_mul_of_nonneg_right hineqR (Nat.cast_nonneg _)
    _ = ((alphaCount G I (s + 1) : ℝ) * (n.choose s : ℝ)) * ((s + 1 : ℕ) : ℝ) := by ring

/-- Monotonicity of normalized counts `α_I(s) / choose n s` over all `s ≤ t ≤ n`. -/
theorem alphaCount_div_choose_le_of_le (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n) :
    (alphaCount G I s : ℝ) / (n.choose s : ℝ) ≤
      (alphaCount G I t : ℝ) / (n.choose t : ℝ) := by
  induction t with
  | zero => rcases Nat.eq_zero_of_le_zero hst with rfl; exact le_rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (alphaCount_div_choose_mono G I (by omega))

/-- Pointwise sandwich between singleton and full recovery: for `i ∈ I`,
`τ_{i}(G) ≤ τ_I(G) ≤ τ_{[k]}(G)`. -/
theorem recoveryTimeENat_singleton_le_le_univ (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {i : Fin k} (hi : i ∈ I) (ω : ℕ → Fin n) :
    recoveryTimeENat G {i} ω ≤ recoveryTimeENat G I ω ∧
      recoveryTimeENat G I ω ≤ recoveryTimeENat G Finset.univ ω :=
  ⟨recoveryTimeENat_anti_left G (Finset.singleton_subset_iff.mpr hi) ω,
    recoveryTimeENat_anti_left G (Finset.subset_univ I) ω⟩

/-- Expected-time sandwich between singleton and full recovery: for `i ∈ I` and full-rank `G`,
`𝔼[τ_{i}(G)] ≤ 𝔼[τ_I(G)] ≤ 𝔼[τ_{[k]}(G)]`. -/
theorem expectedRecoveryTime_singleton_le_le_univ (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {I : Finset (Fin k)} {i : Fin k} (hi : i ∈ I) :
    expectedRecoveryTime G {i} ≤ expectedRecoveryTime G I ∧
      expectedRecoveryTime G I ≤ expectedRecoveryTime G Finset.univ :=
  ⟨expectedRecoveryTime_mono_left G hG (Finset.singleton_subset_iff.mpr hi),
    expectedRecoveryTime_mono_left G hG (Finset.subset_univ I)⟩

end BasicProperties

end Papers.arxiv_2608_20152
