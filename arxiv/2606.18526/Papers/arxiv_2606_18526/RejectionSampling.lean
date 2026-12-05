module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_18526.Horner
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform Key Sampling via Rejection Sampling for the MR-OTP

This module formalizes Section 3 of Fabio F. G. Buono, *"From Bits to Mixed-Radix Keys: Horner
Decomposition, Uniform Sampling, and the Information-Theoretic QKD Interface of the MR-OTP"*
(`arXiv:2606.18526v1`).

## Main declarations

* `naiveModReducePMF`, `prop_bias_prob`, `prop_bias_key_prob`, `prop_bias_not_uniform`,
  `prop_bias_breaks_perfect_secrecy`, `ex_bias`: modulo bias of naive $k$-bit reduction and
  failure of Shannon perfect secrecy.
* `streamMeasure`, `rejectionSampleVal`, `rejectionSampleKey`, `ae_rejectionSampler_terminates`,
  `prob_rejectionSampler_terminates_eq_one`, `map_rejectionSampleKey_eq_uniform`,
  `rejectionSamplerPMF`, `thm_uniformity_pmf_eq`, `thm_uniformity_digits_iIndepFun`,
  `cor_correct_mrotp_secrecy`, `ex_full`: operational and single-round rejection sampling,
  uniformity, digit independence, and MR-OTP perfect secrecy.
* `expectedRounds`, `expectedBits`, `prop_cost_expected_rounds`, `prop_cost_bound`,
  `rem_acceptance_examples`, `lemire_accept_card_eq`, `lemire_reject_card_eq`,
  `rem_draper_saad_gap`: expected bit cost, acceptance examples, Lemire's threshold, and
  Draper–Saad entropy comparison.

## Source correspondence

* `prop:bias`, `ex:bias`: `prop_bias_prob`, `prop_bias_key_prob`, `prop_bias_not_uniform`,
  `prop_bias_breaks_perfect_secrecy`, `ex_bias`.
* `def:rejection`, `thm:uniformity`, `alg:sample`, `cor:correct`, `ex:full`:
  `rejectionSampleKey`, `rejectionSamplerPMF`, `ae_rejectionSampler_terminates`,
  `map_rejectionSampleKey_eq_uniform`, `thm_uniformity_digits_iIndepFun`,
  `cor_correct_mrotp_secrecy`, `ex_full`.
* `prop:cost`, `rem:acceptance`, `rem:lemire`: `prop_cost_expected_rounds`, `prop_cost_bound`,
  `rem_acceptance_examples`, `lemire_accept_card_eq`, `lemire_reject_card_eq`,
  `rem_draper_saad_gap`.

## Formalization Notes

None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_18526

/-! ### Bit-Block Length and Binary Word Conversion -/

/-- Strict positivity of every base from the standing assumption `∀ i, 2 ≤ b i`. -/
theorem pos_of_two_le {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i) : ∀ i, 0 < b i :=
  fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hb i)

/-- The bit-block length `k = ⌈log₂ P⌉` (`Nat.clog 2 (radixProd b)`) read per round of
$\mathcal{S}(B)$. -/
def sampleBitLen {L : ℕ} (b : Fin L → ℕ) : ℕ :=
  Nat.clog 2 (radixProd b)

/-- Definitional unfolding of `sampleBitLen`. -/
theorem sampleBitLen_def {L : ℕ} (b : Fin L → ℕ) :
    sampleBitLen b = Nat.clog 2 (radixProd b) := by rfl

/-- Total key-space size `P = radixProd b` is at most `2 ^ sampleBitLen b`. -/
theorem radixProd_le_two_pow_sampleBitLen {L : ℕ} (b : Fin L → ℕ) :
    radixProd b ≤ 2 ^ sampleBitLen b :=
  Nat.le_pow_clog Nat.one_lt_two (radixProd b)

/-- `2 ^ sampleBitLen b` is strictly positive. -/
theorem two_pow_sampleBitLen_pos {L : ℕ} (b : Fin L → ℕ) : 0 < 2 ^ sampleBitLen b :=
  Nat.two_pow_pos (sampleBitLen b)

/-- When `1 ≤ L` and `∀ i, 2 ≤ b i`, `radixProd b` is at least `2`. -/
theorem two_le_radixProd {L : ℕ} (hL : 1 ≤ L) {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i) :
    2 ≤ radixProd b := by
  have hle : ∏ _i : Fin L, 2 ≤ radixProd b := by
    rw [radixProd_def]
    exact Finset.prod_le_prod fun i _ ↦ hb i
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact le_trans (Nat.le_self_pow (Nat.ne_of_gt hL) 2) hle

/-- When `2 ≤ radixProd b`, `1 ≤ sampleBitLen b`. -/
theorem one_le_sampleBitLen {L : ℕ} {b : Fin L → ℕ} (hP : 2 ≤ radixProd b) :
    1 ≤ sampleBitLen b :=
  Nat.clog_pos Nat.one_lt_two (Nat.lt_of_lt_of_le Nat.one_lt_two hP)

/-- Strict lower-power bound `2 ^ (sampleBitLen b - 1) < radixProd b` for `2 ≤ radixProd b`. -/
theorem two_pow_pred_sampleBitLen_lt_radixProd {L : ℕ} {b : Fin L → ℕ} (hP : 2 ≤ radixProd b) :
    2 ^ (sampleBitLen b - 1) < radixProd b :=
  Nat.pow_pred_clog_lt_self 2 (Nat.lt_of_lt_of_le Nat.one_lt_two hP)

/-- Fundamental rejection-sampling bound `2 ^ k ≤ 2 * P` whenever `2 ≤ P`. -/
theorem two_pow_sampleBitLen_le_two_mul_radixProd {L : ℕ} {b : Fin L → ℕ} (hP : 2 ≤ radixProd b) :
    2 ^ sampleBitLen b ≤ 2 * radixProd b := by
  have hk : 1 ≤ sampleBitLen b := one_le_sampleBitLen hP
  have hlt : 2 ^ (sampleBitLen b - 1) < radixProd b := two_pow_pred_sampleBitLen_lt_radixProd hP
  calc
    2 ^ sampleBitLen b = 2 ^ ((sampleBitLen b - 1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = 2 * 2 ^ (sampleBitLen b - 1) := by rw [pow_succ']
    _ ≤ 2 * radixProd b := Nat.mul_le_mul_left 2 hlt.le

/-- Per-round acceptance probability `P / 2^k` is at least `1 / 2` whenever `2 ≤ P`. -/
theorem half_le_radixProd_div_two_pow_sampleBitLen {L : ℕ} {b : Fin L → ℕ}
    (hP : 2 ≤ radixProd b) :
    (1 : ℝ) / 2 ≤ (radixProd b : ℝ) / (2 ^ sampleBitLen b : ℝ) := by
  have hpos : (0 : ℝ) < (2 ^ sampleBitLen b : ℝ) := by positivity
  rw [div_le_div_iff₀ two_pos hpos, one_mul]
  have hmul : 2 ^ sampleBitLen b ≤ radixProd b * 2 := by
    rw [mul_comm]; exact two_pow_sampleBitLen_le_two_mul_radixProd hP
  exact_mod_cast hmul

/-- Interpret an MSB-first `k`-bit word `bits : Fin k → Bool` as an integer in `{0, ..., 2^k - 1}`
via Horner's binary recurrence. -/
def bitsToNat {k : ℕ} (bits : Fin k → Bool) : ℕ :=
  Fin.foldl k (fun acc i ↦ acc * 2 + if bits i then 1 else 0) 0

/-- Definitional unfolding of `bitsToNat`. -/
theorem bitsToNat_def {k : ℕ} (bits : Fin k → Bool) :
    bitsToNat bits = Fin.foldl k (fun acc i ↦ acc * 2 + if bits i then 1 else 0) 0 := by rfl

/-- Equivalence `(Fin k → Bool) ≃ KeySpace (fun _ : Fin k ↦ 2)` mapping `true ↦ 1`, `false ↦ 0`. -/
def bitsTupleEquiv (k : ℕ) : (Fin k → Bool) ≃ KeySpace (fun _ : Fin k ↦ 2) where
  toFun bits i := if bits i then (⟨1, by decide⟩ : Fin 2) else (⟨0, by decide⟩ : Fin 2)
  invFun d i := decide ((d i).val = 1)
  left_inv bits := funext fun i ↦ by cases h : bits i <;> simp [h]
  right_inv d := funext fun i ↦ Fin.ext (by
    have hlt : (d i).val < 2 := (d i).isLt
    rcases (by omega : (d i).val = 0 ∨ (d i).val = 1) with h0 | h1
    · simp [h0]
    · simp [h1])

/-- Definitional unfolding of `bitsTupleEquiv`. -/
theorem bitsTupleEquiv_def (k : ℕ) :
    bitsTupleEquiv k =
      { toFun := fun bits i ↦ if bits i then (⟨1, by decide⟩ : Fin 2) else (⟨0, by decide⟩ : Fin 2)
        invFun := fun d i ↦ decide ((d i).val = 1)
        left_inv := fun bits ↦ funext fun i ↦ by cases h : bits i <;> simp [h]
        right_inv := fun d ↦ funext fun i ↦ Fin.ext (by
          have hlt : (d i).val < 2 := (d i).isLt
          rcases (by omega : (d i).val = 0 ∨ (d i).val = 1) with h0 | h1
          · simp [h0]
          · simp [h1]) } := by rfl

/-- Coordinate value of `bitsTupleEquiv k bits i`. -/
@[simp]
theorem bitsTupleEquiv_apply_val (k : ℕ) (bits : Fin k → Bool) (i : Fin k) :
    (bitsTupleEquiv k bits i : ℕ) = if bits i then 1 else 0 := by
  rw [bitsTupleEquiv_def]
  dsimp only [Equiv.coe_fn_mk]
  cases h : bits i <;> simp

/-- `bitsToNat` equals `hornerNested` on the constant base-`2` tuple. -/
theorem bitsToNat_eq_hornerNested {k : ℕ} (bits : Fin k → Bool) :
    bitsToNat bits = hornerNested (fun _ : Fin k ↦ 2) (bitsTupleEquiv k bits) := by
  rw [bitsToNat_def, hornerNested_def]
  congr 1
  funext acc i
  simp only [bitsTupleEquiv_apply_val]

/-- Every `k`-bit word evaluates to a natural number strictly less than `2 ^ k`. -/
theorem bitsToNat_lt_two_pow {k : ℕ} (bits : Fin k → Bool) : bitsToNat bits < 2 ^ k := by
  have hlt := hornerForward_lt_radixProd (b := fun _ : Fin k ↦ 2) (fun _ ↦ by decide)
    (bitsTupleEquiv k bits)
  rw [← hornerNested_eq_hornerForward, ← bitsToNat_eq_hornerNested, radixProd_def,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlt
  exact hlt

/-- Bijection `(Fin k → Bool) ≃ Fin (2 ^ k)` interpreting `k` bits as an integer in
`{0, ..., 2^k - 1}`. -/
def bitsEquivFinPowTwo (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  ((bitsTupleEquiv k).trans (hornerEquiv (fun _ : Fin k ↦ 2) (fun _ ↦ by decide))).trans
    (finCongr (by rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]))

/-- Definitional unfolding of `bitsEquivFinPowTwo`. -/
theorem bitsEquivFinPowTwo_def (k : ℕ) :
    bitsEquivFinPowTwo k =
      ((bitsTupleEquiv k).trans (hornerEquiv (fun _ : Fin k ↦ 2) (fun _ ↦ by decide))).trans
        (finCongr (by rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin])) :=
  by rfl

/-- Integer value of `bitsEquivFinPowTwo k bits` is `bitsToNat bits`. -/
@[simp]
theorem bitsEquivFinPowTwo_apply_val (k : ℕ) (bits : Fin k → Bool) :
    (bitsEquivFinPowTwo k bits : ℕ) = bitsToNat bits := by
  simp only [bitsEquivFinPowTwo_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    hornerEquiv_apply, ← hornerNested_eq_hornerForward, bitsToNat_eq_hornerNested]

/-- Reading `k` independent uniform bits and converting via `bitsEquivFinPowTwo k` yields the
uniform distribution on `Fin (2 ^ k)`. -/
theorem map_bitsEquivFinPowTwo_uniform (k : ℕ) :
    (PMF.pi (fun _ : Fin k ↦ PMF.uniformFintype Bool)).map (bitsEquivFinPowTwo k) =
      PMF.uniformFintype (Fin (2 ^ k)) := by
  ext v
  rw [PMF.map_apply, tsum_eq_single ((bitsEquivFinPowTwo k).symm v) fun b hb ↦ by
    have hne : v ≠ bitsEquivFinPowTwo k b :=
      fun h ↦ hb ((bitsEquivFinPowTwo k).symm_apply_eq.mpr h).symm
    simp [hne]]
  simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply, PMF.uniformFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow]; norm_cast

/-! ### Section 3.1: Modulo Bias Breaks Perfect Secrecy (`prop:bias`, `ex:bias`) -/

/-- Modular reduction `v ↦ v mod P` from `Fin (2 ^ k)` to `Fin P`. -/
def naiveModFin {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (v : Fin (2 ^ sampleBitLen b)) : Fin (radixProd b) :=
  ⟨v.val % radixProd b, Nat.mod_lt _ (radixProd_pos hb)⟩

/-- Definitional unfolding of `naiveModFin`. -/
theorem naiveModFin_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (v : Fin (2 ^ sampleBitLen b)) :
    naiveModFin b hb v = ⟨v.val % radixProd b, Nat.mod_lt _ (radixProd_pos hb)⟩ := by rfl

/-- Integer value of `naiveModFin b hb v`. -/
@[simp]
theorem naiveModFin_apply_val {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (v : Fin (2 ^ sampleBitLen b)) :
    (naiveModFin b hb v : ℕ) = v.val % radixProd b := by rfl

/-- Key distribution obtained by naive modular reduction `V mod P` followed by `invHorner`. -/
def naiveModReducePMF {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) : PMF (KeySpace b) :=
  (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).map
    (fun v ↦ invHorner b hb (v.val % radixProd b))

/-- Definitional unfolding of `naiveModReducePMF`. -/
theorem naiveModReducePMF_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    naiveModReducePMF b hb =
      (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).map
        (fun v ↦ invHorner b hb (v.val % radixProd b)) := by rfl

private lemma two_le_of_mod_pos {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) : 2 ≤ radixProd b := by
  have hne0 : radixProd b ≠ 0 := radixProd_ne_zero hb
  by_contra hlt
  have h1 : radixProd b = 1 := by omega
  rw [h1, Nat.mod_one] at hr; exact Nat.not_lt_zero _ hr

private lemma two_pow_eq_radixProd_add_mod {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) :
    2 ^ sampleBitLen b = radixProd b + 2 ^ sampleBitLen b % radixProd b := by
  have hle := radixProd_le_two_pow_sampleBitLen b
  have h2le := two_pow_sampleBitLen_le_two_mul_radixProd (two_le_of_mod_pos hb hr)
  have hne : 2 ^ sampleBitLen b ≠ 2 * radixProd b := fun heq ↦ by
    rw [heq, Nat.mul_mod_left] at hr; omega
  have hdiv : 2 ^ sampleBitLen b / radixProd b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hdm := Nat.div_add_mod (2 ^ sampleBitLen b) (radixProd b)
  rw [hdiv, mul_one] at hdm; exact hdm.symm

private lemma naiveMod_fiber_lt {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) {u : Fin (radixProd b)}
    (hu : u.val < 2 ^ sampleBitLen b % radixProd b) :
    (Finset.univ.filter fun v : Fin (2 ^ sampleBitLen b) ↦ naiveModFin b hb v = u) =
      {⟨u.val, lt_of_lt_of_le u.isLt (radixProd_le_two_pow_sampleBitLen b)⟩,
       ⟨u.val + radixProd b, by linarith [two_pow_eq_radixProd_add_mod hb hr]⟩} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, naiveModFin_apply_val]
  have h2k := two_pow_eq_radixProd_add_mod hb hr
  have hr_lt : 2 ^ sampleBitLen b % radixProd b < radixProd b := Nat.mod_lt _ (radixProd_pos hb)
  refine ⟨fun hmod ↦ ?_, ?_⟩
  · have hv := v.isLt
    rcases lt_or_ge v.val (radixProd b) with hlt | hge
    · left; rw [← hmod, Nat.mod_eq_of_lt hlt]
    · right
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rintro (h1 | h2)
    · rw [h1]; exact Nat.mod_eq_of_lt u.isLt
    · rw [h2, Nat.add_mod_right]; exact Nat.mod_eq_of_lt u.isLt

private lemma naiveMod_fiber_ge {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) {u : Fin (radixProd b)}
    (hu : 2 ^ sampleBitLen b % radixProd b ≤ u.val) :
    (Finset.univ.filter fun v : Fin (2 ^ sampleBitLen b) ↦ naiveModFin b hb v = u) =
      {⟨u.val, lt_of_lt_of_le u.isLt (radixProd_le_two_pow_sampleBitLen b)⟩} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    naiveModFin_apply_val]
  have h2k := two_pow_eq_radixProd_add_mod hb hr
  refine ⟨fun hmod ↦ ?_, fun h1 ↦ by rw [h1]; exact Nat.mod_eq_of_lt u.isLt⟩
  have hv := v.isLt
  have hlt : v.val < radixProd b := by
    by_contra hge; push Not at hge
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  rw [← hmod, Nat.mod_eq_of_lt hlt]

/-- Modulo-bias residue probabilities (`prop:bias` (i)): when `r = 2 ^ k % P > 0`, residues `u < r`
occur under `V mod P` with probability `2 / 2 ^ k`, while residues `r ≤ u < P` occur with
probability `1 / 2 ^ k`. -/
theorem prop_bias_prob {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) (u : Fin (radixProd b)) :
    let μ := (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).map (naiveModFin b hb)
    if u.val < 2 ^ sampleBitLen b % radixProd b then
      μ u = 2 / (2 ^ sampleBitLen b : ℝ≥0∞)
    else
      μ u = 1 / (2 ^ sampleBitLen b : ℝ≥0∞) := by
  intro μ
  have hsum : μ u = ∑ v ∈ Finset.univ.filter (fun v : Fin (2 ^ sampleBitLen b) ↦
      naiveModFin b hb v = u), (2 ^ sampleBitLen b : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : naiveModFin b hb v = u
    · simp [hv, PMF.uniformFintype_apply]
    · simp [hv, Ne.symm hv]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hu
  · rw [naiveMod_fiber_lt hb hr hu, Finset.card_pair (by
      intro h
      have hv := congrArg Fin.val h
      have hP := radixProd_pos hb
      simp at hv; omega)]
    simp [div_eq_mul_inv]
  · push Not at hu
    rw [naiveMod_fiber_ge hb hr hu, Finset.card_singleton]
    simp

/-- Modulo-bias key probabilities on `KeySpace b` (`prop:bias` (i)): keys with
`hornerForward b k < r` have probability `2 / 2 ^ k` under `naiveModReducePMF b hb`, while keys
with `r ≤ hornerForward b k` have probability `1 / 2 ^ k`. -/
theorem prop_bias_key_prob {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) (k : KeySpace b) :
    if hornerForward b k < 2 ^ sampleBitLen b % radixProd b then
      naiveModReducePMF b hb k = 2 / (2 ^ sampleBitLen b : ℝ≥0∞)
    else
      naiveModReducePMF b hb k = 1 / (2 ^ sampleBitLen b : ℝ≥0∞) := by
  have hfiber : ∀ v : Fin (2 ^ sampleBitLen b),
      (invHorner b hb (v.val % radixProd b) = k) ↔ (naiveModFin b hb v = hornerEquiv b hb k) := by
    intro v
    constructor
    · intro hk
      ext
      have h := congrArg (hornerForward b) hk
      rw [hornerForward_invHorner hb (Nat.mod_lt _ (radixProd_pos hb))] at h
      simpa using h
    · intro hu
      have h := congrArg (fun u : Fin (radixProd b) ↦ (hornerEquiv b hb).symm u) hu
      simpa using h
  have hval : naiveModReducePMF b hb k =
      ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).map (naiveModFin b hb))
        (hornerEquiv b hb k) := by
    rw [naiveModReducePMF_def, PMF.map_apply, PMF.map_apply]
    congr 1
    funext v
    by_cases hv : invHorner b hb (v.val % radixProd b) = k
    · have hv' := (hfiber v).mp hv
      simp [hv, hv']
    · have hv' : ¬ naiveModFin b hb v = hornerEquiv b hb k := fun h ↦ hv ((hfiber v).mpr h)
      simp [Ne.symm hv, Ne.symm hv']
  rw [hval]
  have hprob := prop_bias_prob b hb hr (hornerEquiv b hb k)
  simpa only [hornerEquiv_apply] using hprob

/-- Non-uniformity of naive modular reduction (`prop:bias` (ii)): whenever `r = 2 ^ k % P > 0`, the
naive modular key distribution `naiveModReducePMF b hb` is not uniform on `KeySpace b`. -/
theorem prop_bias_not_uniform {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b) :
    have : Nonempty (KeySpace b) := nonempty_keySpace hb
    naiveModReducePMF b hb ≠ PMF.uniformFintype (KeySpace b) := by
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  intro _ heq
  let k₀ : KeySpace b := invHorner b hb 0
  have hk₀_val : hornerForward b k₀ = 0 := hornerForward_invHorner hb (radixProd_pos hb)
  have h1 := prop_bias_key_prob b hb hr k₀
  rw [hk₀_val, ite_eq_left_iff.mpr fun h ↦ absurd hr h] at h1
  rw [heq, PMF.uniformFintype_apply, card_keySpace] at h1
  have h2k : 2 ^ sampleBitLen b = radixProd b + 2 ^ sampleBitLen b % radixProd b :=
    two_pow_eq_radixProd_add_mod hb hr
  have hne : (2 ^ sampleBitLen b : ℝ≥0∞) ≠ 0 := by positivity
  have htop : (2 ^ sampleBitLen b : ℝ≥0∞) ≠ ⊤ := by simp
  have hmul : (radixProd b : ℝ≥0∞)⁻¹ * (2 ^ sampleBitLen b : ℝ≥0∞) =
      (2 / (2 ^ sampleBitLen b : ℝ≥0∞)) * (2 ^ sampleBitLen b : ℝ≥0∞) := by rw [h1]
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hne htop, mul_one] at hmul
  have hmul2 : (radixProd b : ℝ≥0∞) *
      ((radixProd b : ℝ≥0∞)⁻¹ * (2 ^ sampleBitLen b : ℝ≥0∞)) =
      (radixProd b : ℝ≥0∞) * 2 := by rw [hmul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))
    (ENNReal.natCast_ne_top _), one_mul] at hmul2
  have hnat : 2 ^ sampleBitLen b = radixProd b * 2 := by exact_mod_cast hmul2
  have hr_lt : 2 ^ sampleBitLen b % radixProd b < radixProd b := Nat.mod_lt _ (radixProd_pos hb)
  omega

/-- Joint distribution `(M, C)` of independent plaintext `M ~ msgPMF` and ciphertext
`C = mrOtpEncrypt b hb M K` with `K ~ keyPMF`. -/
def mrOtpJointPMF {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (msgPMF keyPMF : PMF (KeySpace b)) : PMF (KeySpace b × KeySpace b) :=
  msgPMF.bind fun m ↦ keyPMF.map fun k ↦ (m, mrOtpEncrypt b hb m k)

/-- Definitional unfolding of `mrOtpJointPMF`. -/
theorem mrOtpJointPMF_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (msgPMF keyPMF : PMF (KeySpace b)) :
    mrOtpJointPMF b hb msgPMF keyPMF =
      msgPMF.bind fun m ↦ keyPMF.map fun k ↦ (m, mrOtpEncrypt b hb m k) := by rfl

/-- Pointwise evaluation `Pr[M = m, C = c] = msgPMF m * keyPMF (mrOtpDecrypt b hb c m)`. -/
@[simp]
theorem mrOtpJointPMF_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (msgPMF keyPMF : PMF (KeySpace b)) (m c : KeySpace b) :
    mrOtpJointPMF b hb msgPMF keyPMF (m, c) =
      msgPMF m * keyPMF (mrOtpDecrypt b hb c m) := by
  rw [mrOtpJointPMF_def, PMF.bind_apply, tsum_eq_single m fun m' hm' ↦ by
    have h0 : (keyPMF.map fun k ↦ (m', mrOtpEncrypt b hb m' k)) (m, c) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun k ↦ ?_]
      simp [hm'.symm]
    rw [h0, mul_zero]]
  rw [PMF.map_apply, tsum_eq_single (mrOtpDecrypt b hb c m) fun k hk ↦ by
    have hne : c ≠ mrOtpEncrypt b hb m k := fun h ↦ hk <| by
      have hdec := congrArg (fun x ↦ mrOtpDecrypt b hb x m) h
      rw [mrOtpEncrypt_comm b hb m k, mrOtpDecrypt_encrypt] at hdec
      exact hdec.symm
    simp [hne]]
  have henc : mrOtpEncrypt b hb m (mrOtpDecrypt b hb c m) = c := by
    rw [mrOtpEncrypt_comm, mrOtpEncrypt_decrypt]
  simp [henc]

/-- First marginal of `mrOtpJointPMF` is `msgPMF`. -/
theorem mrOtpJointPMF_map_fst {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (msgPMF keyPMF : PMF (KeySpace b)) :
    (mrOtpJointPMF b hb msgPMF keyPMF).map Prod.fst = msgPMF := by
  ext m
  rw [PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun c _ ↦ by
    simp [hm'.symm]) (fun h ↦ absurd (Finset.mem_univ m) h)]
  trans (∑ c : KeySpace b, msgPMF m * keyPMF ((mrOtpEncryptEquivLeft b hb m).symm c))
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [mrOtpJointPMF_apply]
  have htsum := keyPMF.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at htsum
  rw [← Finset.mul_sum,
    Fintype.sum_equiv (mrOtpEncryptEquivLeft b hb m).symm _ keyPMF (fun _ ↦ rfl),
    htsum, mul_one]

/-- Failure of perfect secrecy under modulo bias (`prop:bias` (iii)): under `naiveModReducePMF b hb`
with `r > 0`, perfect secrecy of the MR-OTP fails: for every message distribution `msgPMF` with full
support and every ciphertext `c`, `Pr[C = c] > 0` and there exists a plaintext `m` such that
`Pr[M = m | C = c] ≠ Pr[M = m]`. -/
theorem prop_bias_breaks_perfect_secrecy {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hr : 0 < 2 ^ sampleBitLen b % radixProd b)
    (msgPMF : PMF (KeySpace b)) (hmsg : ∀ m, msgPMF m ≠ 0) (c : KeySpace b) :
    let joint := mrOtpJointPMF b hb msgPMF (naiveModReducePMF b hb)
    let cip := joint.map Prod.snd
    cip c ≠ 0 ∧ ∃ m : KeySpace b, joint (m, c) / cip c ≠ msgPMF m := by
  intro joint cip
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have hkey_pos : ∀ k : KeySpace b, naiveModReducePMF b hb k ≠ 0 := by
    intro k
    have hprob := prop_bias_key_prob b hb hr k
    split_ifs at hprob <;> rw [hprob] <;> simp
  have hcip_apply : ∀ c' : KeySpace b,
      cip c' = ∑ m : KeySpace b, msgPMF m * naiveModReducePMF b hb (mrOtpDecrypt b hb c' m) := by
    intro c'
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx),
      Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single c' (fun c'' _ hc'' ↦ Finset.sum_eq_zero fun m _ ↦ by
      simp [hc''.symm]) (fun h ↦ absurd (Finset.mem_univ c') h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [joint, mrOtpJointPMF_apply]
  have hcip_ne : cip c ≠ 0 := by
    rw [hcip_apply]
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    obtain ⟨m₀⟩ := nonempty_keySpace hb
    have hm0 := h0 m₀ (Finset.mem_univ m₀)
    rw [mul_eq_zero] at hm0
    rcases hm0 with hm | hk
    · exact hmsg m₀ hm
    · exact hkey_pos _ hk
  refine ⟨hcip_ne, ?_⟩
  by_contra hsec
  push Not at hsec
  have hcip_top : cip c ≠ ⊤ := PMF.apply_ne_top cip c
  have hconst : ∀ k : KeySpace b, naiveModReducePMF b hb k = cip c := by
    intro k
    let m : KeySpace b := mrOtpDecrypt b hb c k
    have henc : mrOtpEncrypt b hb m k = c := mrOtpEncrypt_decrypt b hb c k
    have hdec : mrOtpDecrypt b hb c m = k := by
      calc
        mrOtpDecrypt b hb c m = mrOtpDecrypt b hb (mrOtpEncrypt b hb m k) m := by rw [henc]
        _ = mrOtpDecrypt b hb (mrOtpEncrypt b hb k m) m := by rw [mrOtpEncrypt_comm]
        _ = k := mrOtpDecrypt_encrypt b hb k m
    have hm_sec := hsec m
    rw [mrOtpJointPMF_apply, hdec, div_eq_mul_inv, mul_assoc] at hm_sec
    have hmul := congrArg (· * cip c) hm_sec
    rw [mul_assoc (msgPMF m), mul_assoc (naiveModReducePMF b hb k),
      ENNReal.inv_mul_cancel hcip_ne hcip_top, mul_one] at hmul
    exact (ENNReal.mul_right_inj (hmsg m) (PMF.apply_ne_top msgPMF m)).mp hmul
  have hunif : naiveModReducePMF b hb = PMF.uniformFintype (KeySpace b) := by
    ext k
    have hsum1 := (naiveModReducePMF b hb).tsum_coe
    rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at hsum1
    simp_rw [hconst] at hsum1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum1
    rw [hconst k, PMF.uniformFintype_apply]
    have hcard_ne : (Fintype.card (KeySpace b) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [card_keySpace]; exact radixProd_ne_zero hb)
    have hcard_top : (Fintype.card (KeySpace b) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc
      cip c = (Fintype.card (KeySpace b) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (KeySpace b) : ℝ≥0∞) * cip c) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne hcard_top, one_mul]
      _ = (Fintype.card (KeySpace b) : ℝ≥0∞)⁻¹ := by rw [hsum1, mul_one]
  exact prop_bias_not_uniform b hb hr hunif

/-- Worked modulo-bias example (`ex:bias`): for `B = (7, 13, 5)`, `P = 455`, `k = 9`, `2 ^ 9 = 512`,
`r = 57`, exactly `57` keys have probability `2 / 512` and `398` keys have probability `1 / 512`. -/
theorem ex_bias :
    let b : Fin 3 → ℕ := ![7, 13, 5]
    let hb : ∀ i : Fin 3, 0 < b i := fun i ↦ by fin_cases i <;> decide
    radixProd b = 455 ∧
      sampleBitLen b = 9 ∧
      2 ^ sampleBitLen b % radixProd b = 57 ∧
      (Finset.univ.filter fun k : KeySpace b ↦
        naiveModReducePMF b hb k = 2 / (512 : ℝ≥0∞)).card = 57 ∧
      (Finset.univ.filter fun k : KeySpace b ↦
        naiveModReducePMF b hb k = 1 / (512 : ℝ≥0∞)).card = 398 := by
  intro b hb
  have hP : radixProd b = 455 := by simp [b, radixProd_def, Fin.prod_univ_three]
  have hk : sampleBitLen b = 9 := by
    rw [sampleBitLen_def, hP]
    refine le_antisymm ?_ ?_
    · exact Nat.clog_le_iff_le_pow Nat.one_lt_two |>.mpr (by norm_num)
    · by_contra hlt
      push Not at hlt
      have hle := Nat.le_pow_clog Nat.one_lt_two 455
      have hpow : 2 ^ Nat.clog 2 455 ≤ 2 ^ 8 :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  have hr : 2 ^ sampleBitLen b % radixProd b = 57 := by rw [hk, hP]; norm_num
  have hprob : ∀ k : KeySpace b,
      naiveModReducePMF b hb k =
        if hornerForward b k < 57 then 2 / (512 : ℝ≥0∞) else 1 / (512 : ℝ≥0∞) := by
    intro k
    have h := prop_bias_key_prob b hb (by omega) k
    rw [hr, hk] at h
    norm_num at h ⊢
    by_cases hlt : hornerForward b k < 57 <;> simp only [hlt, ↓reduceIte] at h ⊢ <;> exact h
  have hcard_lt : (Finset.univ.filter fun k : KeySpace b ↦ hornerForward b k < 57).card = 57 := by
    rw [← Finset.card_range 57]
    refine Finset.card_bij (fun (k : KeySpace b) _ ↦ hornerForward b k)
      (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ h ↦ (hornerEquiv b hb).injective (Fin.ext (by
        rw [hornerEquiv_apply, hornerEquiv_apply]; exact h)))
      (fun n hn ↦ ?_)
    have hn' : n < 57 := Finset.mem_range.mp hn
    have hinv := hornerForward_invHorner hb (by omega : n < radixProd b)
    exact ⟨invHorner b hb n,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact hn'⟩, hinv⟩
  have h2_ne_1 : (2 : ℝ≥0∞) / 512 ≠ (512 : ℝ≥0∞)⁻¹ := by
    intro heq
    have hmul := congrArg (· * (512 : ℝ≥0∞)) heq
    rw [div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one] at hmul
    norm_num at hmul
  have hfilter1 : (Finset.univ.filter fun k : KeySpace b ↦
      naiveModReducePMF b hb k = 2 / (512 : ℝ≥0∞)) =
      Finset.univ.filter fun k : KeySpace b ↦ hornerForward b k < 57 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprob]
    by_cases h : hornerForward b k < 57
    · simp [h]
    · simp [h, h2_ne_1.symm]
  have hfilter2 : (Finset.univ.filter fun k : KeySpace b ↦
      naiveModReducePMF b hb k = 1 / (512 : ℝ≥0∞)) =
      Finset.univ.filter fun k : KeySpace b ↦ ¬ hornerForward b k < 57 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprob]
    by_cases h : hornerForward b k < 57
    · simp [h, h2_ne_1]
    · simp [h]
  refine ⟨hP, hk, hr, ?_, ?_⟩
  · rw [hfilter1, hcard_lt]
  · rw [hfilter2]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (KeySpace b))) (p := fun k ↦ hornerForward b k < 57)
    rw [Finset.card_univ, card_keySpace, hP, hcard_lt] at hcomp
    omega

/-! ### Section 3.2 & 3.4: Rejection Sampler $\mathcal{S}(B)$, Uniformity & Secrecy
(`def:rejection`, `thm:uniformity`, `alg:sample`, `cor:correct`, `ex:full`) -/

/-- Uniform probability measure on `k`-bit integers `Fin (2 ^ k)` for a single round of
$\mathcal{S}(B)$. -/
def roundMeasure (k : ℕ) : Measure (Fin (2 ^ k)) :=
  Measure.uniformOfFinset Finset.univ

/-- Definitional unfolding of `roundMeasure`. -/
theorem roundMeasure_def (k : ℕ) :
    roundMeasure k = Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 ^ k))) := by rfl

instance instIsProbabilityMeasureRoundMeasure (k : ℕ) :
    IsProbabilityMeasure (roundMeasure k) := by
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  rw [roundMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Infinite i.i.d. product measure on streams `ℕ → Fin (2 ^ k)` of `k`-bit words. -/
def streamMeasure (k : ℕ) : Measure (ℕ → Fin (2 ^ k)) :=
  Measure.infinitePi (fun _ : ℕ ↦ roundMeasure k)

/-- Definitional unfolding of `streamMeasure`. -/
theorem streamMeasure_def (k : ℕ) :
    streamMeasure k = Measure.infinitePi (fun _ : ℕ ↦ roundMeasure k) := by rfl

instance instIsProbabilityMeasureStreamMeasure (k : ℕ) :
    IsProbabilityMeasure (streamMeasure k) := by
  rw [streamMeasure_def]
  infer_instance

/-- First accepted round index (`0`-indexed) of Algorithm 1 on stream `ω`, or `0` if none. -/
def firstAcceptRound (P k : ℕ) (ω : ℕ → Fin (2 ^ k)) : ℕ :=
  @dite _ (∃ t, (ω t).val < P) (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Definitional unfolding of `firstAcceptRound`. -/
theorem firstAcceptRound_def (P k : ℕ) (ω : ℕ → Fin (2 ^ k)) :
    firstAcceptRound P k ω =
      @dite _ (∃ t, (ω t).val < P) (Classical.propDecidable _)
        (fun h ↦ Nat.find h) (fun _ ↦ 0) := by
  rfl

/-- Accepted integer in `Fin P` returned by the rejection loop on stream `ω` (with `0 < P`). -/
def rejectionSampleVal (P k : ℕ) (hP : 0 < P) (ω : ℕ → Fin (2 ^ k)) : Fin P :=
  @dite _ (∃ t, (ω t).val < P) (Classical.propDecidable _)
    (fun h ↦ ⟨(ω (Nat.find h)).val, Nat.find_spec h⟩) (fun _ ↦ ⟨0, hP⟩)

/-- Definitional unfolding of `rejectionSampleVal`. -/
theorem rejectionSampleVal_def (P k : ℕ) (hP : 0 < P) (ω : ℕ → Fin (2 ^ k)) :
    rejectionSampleVal P k hP ω =
      @dite _ (∃ t, (ω t).val < P) (Classical.propDecidable _)
        (fun h ↦ ⟨(ω (Nat.find h)).val, Nat.find_spec h⟩) (fun _ ↦ ⟨0, hP⟩) := by
  rfl

/-- Full mixed-radix key returned by Algorithm 1 ($\mathcal{S}(B)$) on stream `ω`. -/
def rejectionSampleKey {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (ω : ℕ → Fin (2 ^ sampleBitLen b)) : KeySpace b :=
  invHorner b hb (rejectionSampleVal (radixProd b) (sampleBitLen b) (radixProd_pos hb) ω).val

/-- Definitional unfolding of `rejectionSampleKey`. -/
theorem rejectionSampleKey_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (ω : ℕ → Fin (2 ^ sampleBitLen b)) :
    rejectionSampleKey b hb ω =
      invHorner b hb
        (rejectionSampleVal (radixProd b) (sampleBitLen b) (radixProd_pos hb) ω).val := by rfl

private lemma roundMeasure_ge_eq (P k : ℕ) (hPk : P ≤ 2 ^ k) :
    roundMeasure k {v : Fin (2 ^ k) | P ≤ v.val} =
      ((2 ^ k - P : ℝ≥0∞) / (2 ^ k : ℝ≥0∞)) := by
  rw [roundMeasure_def, Measure.uniformOfFinset_apply]
  have hcard : ∀ (inst : DecidablePred fun x : Fin (2 ^ k) ↦ x ∈ {v : Fin (2 ^ k) | P ≤ v.val}),
      (@Finset.filter _ (fun x : Fin (2 ^ k) ↦ x ∈ {v : Fin (2 ^ k) | P ≤ v.val})
        inst Finset.univ).card = 2 ^ k - P := fun inst ↦ by
    rw [← Nat.card_Ico P (2 ^ k)]
    refine Finset.card_bij (fun (v : Fin (2 ^ k)) _ ↦ v.val)
      (fun v hv ↦ Finset.mem_Ico.mpr ⟨by simp_all, v.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, by simp [(Finset.mem_Ico.mp hn).1], rfl⟩)
  have hsub : ((2 ^ k - P : ℕ) : ℝ≥0∞) = (2 ^ k : ℝ≥0∞) - (P : ℝ≥0∞) :=
    (ENNReal.sub_eq_of_eq_add (by simp)
      (by rw [← Nat.cast_add, Nat.sub_add_cancel hPk, Nat.cast_pow, Nat.cast_ofNat])).symm
  rw [hcard, hsub, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private lemma measurableSet_coord_pred {k : ℕ} (t : ℕ) (p : Fin (2 ^ k) → Prop) :
    MeasurableSet {ω : ℕ → Fin (2 ^ k) | p (ω t)} :=
  measurable_pi_apply t (MeasurableSet.of_discrete (s := {v : Fin (2 ^ k) | p v}))

private lemma measurableSet_forall_lt {k : ℕ} (T : ℕ) (p : Fin (2 ^ k) → Prop) :
    MeasurableSet {ω : ℕ → Fin (2 ^ k) | ∀ t < T, p (ω t)} := by
  have h : {ω : ℕ → Fin (2 ^ k) | ∀ t < T, p (ω t)} =
      ⋂ t ∈ Set.Iio T, {ω : ℕ → Fin (2 ^ k) | p (ω t)} := by ext ω; simp
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable (Set.Iio T)) fun t _ ↦
    measurableSet_coord_pred t p

private lemma measurableSet_exists_coord {k : ℕ} (p : Fin (2 ^ k) → Prop) :
    MeasurableSet {ω : ℕ → Fin (2 ^ k) | ∃ t, p (ω t)} := by
  rw [show {ω : ℕ → Fin (2 ^ k) | ∃ t, p (ω t)} =
    ⋃ t : ℕ, {ω : ℕ → Fin (2 ^ k) | p (ω t)} by ext ω; simp]
  exact MeasurableSet.iUnion fun t ↦ measurableSet_coord_pred t p

/-- Probability that the first `T` rounds of $\mathcal{S}(B)$ all reject equals
`((2 ^ k - P) / 2 ^ k) ^ T`. -/
theorem prob_reject_first_T_rounds (P k T : ℕ) (hPk : P ≤ 2 ^ k) :
    streamMeasure k {ω : ℕ → Fin (2 ^ k) | ∀ t < T, P ≤ (ω t).val} =
      ((2 ^ k - P : ℝ≥0∞) / (2 ^ k : ℝ≥0∞)) ^ T := by
  rw [show {ω : ℕ → Fin (2 ^ k) | ∀ t < T, P ≤ (ω t).val} =
      Set.pi (Finset.range T : Set ℕ) (fun _ ↦ {v : Fin (2 ^ k) | P ≤ v.val}) by ext ω; simp,
    streamMeasure_def, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ roundMeasure k)
      (fun _ _ ↦ MeasurableSet.of_discrete (s := {v : Fin (2 ^ k) | P ≤ v.val})),
    Finset.prod_const, Finset.card_range, roundMeasure_ge_eq P k hPk]

/-- Almost-sure termination of the rejection sampler (`thm:uniformity`): for `0 < P ≤ 2 ^ k`,
Algorithm 1 terminates almost surely (`∀ᵐ ω, ∃ t, (ω t).val < P`). -/
theorem ae_rejectionSampler_terminates (P k : ℕ) (hP : 0 < P) (hPk : P ≤ 2 ^ k) :
    ∀ᵐ ω ∂streamMeasure k, ∃ t, (ω t).val < P := by
  rw [ae_iff]; push Not
  have hinter : {ω : ℕ → Fin (2 ^ k) | ∀ t, P ≤ (ω t).val} =
      ⋂ T : ℕ, {ω : ℕ → Fin (2 ^ k) | ∀ t < T, P ≤ (ω t).val} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h T t _ ↦ h t, fun h t ↦ h (t + 1) t (Nat.lt_succ_self t)⟩
  have htend : Filter.Tendsto
      (fun T : ℕ ↦ streamMeasure k {ω : ℕ → Fin (2 ^ k) | ∀ t < T, P ≤ (ω t).val})
      Filter.atTop (nhds 0) := by
    simp_rw [prob_reject_first_T_rounds P k _ hPk]
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast Nat.sub_lt (Nat.two_pow_pos k) hP
  rw [hinter]
  exact tendsto_nhds_unique
    (tendsto_measure_iInter_atTop (μ := streamMeasure k)
      (fun T ↦ (measurableSet_forall_lt T fun v ↦ P ≤ v.val).nullMeasurableSet)
      (fun _ _ hT _ hω t ht ↦ hω t (lt_of_lt_of_le ht hT)) ⟨0, measure_ne_top _ _⟩) htend

/-- Probability-`1` termination of the rejection sampler (`thm:uniformity`):
`streamMeasure k {ω | ∃ t, (ω t).val < P} = 1`. -/
theorem prob_rejectionSampler_terminates_eq_one (P k : ℕ) (hP : 0 < P) (hPk : P ≤ 2 ^ k) :
    streamMeasure k {ω : ℕ → Fin (2 ^ k) | ∃ t, (ω t).val < P} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_exists_coord fun v ↦ v.val < P)]
  exact ae_iff.mp (ae_rejectionSampler_terminates P k hP hPk)

private lemma measure_ext_of_finset {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.ext fun s _ ↦ ?_
  rw [show s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) by ext x; simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measurable_into_countable {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable β] {f : Ω → β}
    (hf : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f := fun s _ ↦ by
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private lemma measurableSet_firstHit_event {k : ℕ} (P t uVal : ℕ) :
    MeasurableSet {ω : ℕ → Fin (2 ^ k) | (∀ s < t, P ≤ (ω s).val) ∧ (ω t).val = uVal} :=
  MeasurableSet.inter (measurableSet_forall_lt t fun v ↦ P ≤ v.val)
    (measurableSet_coord_pred t fun v ↦ v.val = uVal)

private lemma measurable_rejectionSampleVal (P k : ℕ) (hP : 0 < P) :
    Measurable (rejectionSampleVal P k hP) := by
  classical
  refine measurable_into_countable fun u ↦ ?_
  have hpre : (rejectionSampleVal P k hP) ⁻¹' {u} =
      ({ω | ¬ ∃ t, (ω t).val < P} ∩ {ω | (⟨0, hP⟩ : Fin P) = u}) ∪
        ⋃ t : ℕ, {ω | (∀ s < t, P ≤ (ω s).val) ∧ (ω t).val = u.val} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, rejectionSampleVal_def,
      Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    split_ifs with hex
    · simp only [hex, not_true_eq_false, false_and, false_or, Fin.ext_iff]
      refine ⟨fun hval ↦ ⟨Nat.find hex, fun s hs ↦ Nat.not_lt.mp (Nat.find_min hex hs), hval⟩, ?_⟩
      rintro ⟨t, hmin, ht⟩
      have hfind : Nat.find hex = t :=
        le_antisymm (Nat.find_le (ht ▸ u.isLt))
          (Nat.not_lt.mp fun hlt ↦ by have := hmin _ hlt; have := Nat.find_spec hex; omega)
      rw [hfind, ht]
    · simp only [hex, not_false_eq_true, true_and]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨t, _, ht⟩ ↦ False.elim (hex ⟨t, ht ▸ u.isLt⟩)⟩
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.inter (measurableSet_exists_coord fun v ↦ v.val < P).compl
      (by by_cases h0u : (⟨0, hP⟩ : Fin P) = u <;> simp [h0u]))
    (MeasurableSet.iUnion fun t ↦ measurableSet_firstHit_event P t u.val)

/-- Operational output uniformity on `Fin P` (`thm:uniformity`): pushing `streamMeasure k` forward
along `rejectionSampleVal P k hP` gives the uniform measure on `Fin P`. -/
theorem map_rejectionSampleVal_eq_uniform (P k : ℕ) (hP : 0 < P) (hPk : P ≤ 2 ^ k) :
    (streamMeasure k).map (rejectionSampleVal P k hP) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin P)) := by
  refine measure_ext_of_finset fun u ↦ ?_
  rw [Measure.map_apply (measurable_rejectionSampleVal P k hP) (measurableSet_singleton u)]
  let E : ℕ → Set (ℕ → Fin (2 ^ k)) := fun t ↦
    {ω | (∀ s < t, P ≤ (ω s).val) ∧ (ω t).val = u.val}
  have hE_disj : Pairwise fun t₁ t₂ ↦ Disjoint (E t₁) (E t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [E, Set.mem_ofPred_eq] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.1 t₁ hlt; omega
    · have := h1.1 t₂ hgt; omega
  have hE_val : ∀ t : ℕ,
      streamMeasure k (E t) =
        ((2 ^ k - P : ℝ≥0∞) / (2 ^ k : ℝ≥0∞)) ^ t * ((2 ^ k : ℝ≥0∞)⁻¹) := by
    intro t
    let u' : Fin (2 ^ k) := ⟨u.val, lt_of_lt_of_le u.isLt hPk⟩
    have hpi : E t = Set.pi (↑(insert t (Finset.range t)) : Set ℕ)
        (fun s ↦ if s = t then ({u'} : Set (Fin (2 ^ k))) else {v | P ≤ v.val}) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_range, Set.mem_pi,
        Set.mem_insert_iff, Set.mem_Iio]
      refine ⟨fun ⟨h1, h2⟩ s hs ↦ ?_, fun h ↦ ⟨fun s hs ↦ ?_, ?_⟩⟩
      · rcases hs with rfl | hs
        · simp [u', Fin.ext_iff, h2]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hs)]; exact h1 s hs
      · have hs' := h s (Or.inr hs)
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hs)] at hs'
      · have ht' := h t (Or.inl rfl)
        simp only [↓reduceIte, Set.mem_singleton_iff, Fin.ext_iff, u'] at ht'
        exact ht'
    rw [hpi, streamMeasure_def,
      Measure.infinitePi_pi (μ := fun _ : ℕ ↦ roundMeasure k)
        (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_insert (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hcongr : ∀ x ∈ Finset.range t,
        roundMeasure k (if x = t then ({u'} : Set (Fin (2 ^ k))) else {v | P ≤ v.val}) =
          roundMeasure k {v | P ≤ v.val} := fun x hx ↦
      congrArg (roundMeasure k)
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt (Finset.mem_range.mp hx)))
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range,
      roundMeasure_ge_eq P k hPk, roundMeasure_def,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hae_eq : (rejectionSampleVal P k hP) ⁻¹' {u} =ᵐ[streamMeasure k] ⋃ t : ℕ, E t := by
    classical
    filter_upwards [ae_rejectionSampler_terminates P k hP hPk] with ω hex
    have hval_eq : (rejectionSampleVal P k hP ω).val = (ω (Nat.find hex)).val := by
      rw [rejectionSampleVal_def]; split_ifs; rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, hval_eq,
      Set.mem_iUnion, E, Set.mem_ofPred_eq]
    refine ⟨fun hval ↦ ⟨Nat.find hex, fun s hs ↦ Nat.not_lt.mp (Nat.find_min hex hs), hval⟩, ?_⟩
    rintro ⟨t, hmin, ht⟩
    have hfind : Nat.find hex = t :=
      le_antisymm (Nat.find_le (ht ▸ u.isLt))
        (Nat.not_lt.mp fun hlt ↦ by have := hmin _ hlt; have := Nat.find_spec hex; omega)
    rw [hfind, ht]
  rw [measure_congr hae_eq,
    measure_iUnion hE_disj (fun t ↦ measurableSet_firstHit_event P t u.val)]
  simp_rw [hE_val]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have h2k_ne : (2 ^ k : ℝ≥0∞) ≠ 0 := by positivity
  have hsub1 : (1 : ℝ≥0∞) - (2 ^ k - P : ℝ≥0∞) / (2 ^ k : ℝ≥0∞) =
      (P : ℝ≥0∞) / (2 ^ k : ℝ≥0∞) :=
    ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by simp) h2k_ne)
      (by rw [← ENNReal.add_div, add_tsub_cancel_of_le (by exact_mod_cast hPk),
        ENNReal.div_self h2k_ne (by simp)])
  rw [hsub1, ENNReal.inv_div (Or.inr (by simp)) (Or.inr (Nat.cast_ne_zero.mpr hP.ne')),
    div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Operational output uniformity on `KeySpace b` (`thm:uniformity`): pushing
`streamMeasure (sampleBitLen b)` forward along `rejectionSampleKey b hb` yields the uniform measure
on `KeySpace b`. -/
theorem map_rejectionSampleKey_eq_uniform {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    (streamMeasure (sampleBitLen b)).map (rejectionSampleKey b hb) =
      Measure.uniformOfFinset (Finset.univ : Finset (KeySpace b)) := by
  have hcomp : rejectionSampleKey b hb =
      (fun u : Fin (radixProd b) ↦ (hornerEquiv b hb).symm u) ∘
        rejectionSampleVal (radixProd b) (sampleBitLen b) (radixProd_pos hb) := by
    ext ω; simp [rejectionSampleKey_def]
  have hmeas_inv : Measurable (fun u : Fin (radixProd b) ↦ (hornerEquiv b hb).symm u) :=
    measurable_of_finite _
  rw [hcomp, ← Measure.map_map hmeas_inv
      (measurable_rejectionSampleVal (radixProd b) (sampleBitLen b) (radixProd_pos hb)),
    map_rejectionSampleVal_eq_uniform (radixProd b) (sampleBitLen b) (radixProd_pos hb)
      (radixProd_le_two_pow_sampleBitLen b)]
  refine measure_ext_of_finset fun k ↦ ?_
  rw [Measure.map_apply hmeas_inv (measurableSet_singleton k)]
  have hpre : ((fun u : Fin (radixProd b) ↦ (hornerEquiv b hb).symm u) ⁻¹' {k}) =
      {hornerEquiv b hb k} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.symm_apply_eq]
  rw [hpre, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, card_keySpace]

/-- Acceptance set `{v : Fin (2 ^ k) | v.val < P}` in a single round of $\mathcal{S}(B)$. -/
def acceptSet {L : ℕ} (b : Fin L → ℕ) : Set (Fin (2 ^ sampleBitLen b)) :=
  {v | v.val < radixProd b}

/-- Definitional unfolding of `acceptSet`. -/
theorem acceptSet_def {L : ℕ} (b : Fin L → ℕ) :
    acceptSet b = {v : Fin (2 ^ sampleBitLen b) | v.val < radixProd b} := by rfl

/-- Membership characterization for `acceptSet`. -/
@[simp]
theorem mem_acceptSet_iff {L : ℕ} (b : Fin L → ℕ) (v : Fin (2 ^ sampleBitLen b)) :
    v ∈ acceptSet b ↔ v.val < radixProd b := Iff.rfl

/-- `acceptSet b` is nonempty whenever every base is positive. -/
theorem acceptSet_nonempty {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    (acceptSet b).Nonempty :=
  ⟨⟨0, two_pow_sampleBitLen_pos b⟩, radixProd_pos hb⟩

/-- Witness that `acceptSet b` intersects the support of `PMF.uniformFintype (Fin (2 ^ k))`. -/
theorem acceptSet_exists_mem_support {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    ∃ a ∈ acceptSet b, a ∈ (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).support :=
  ⟨⟨0, two_pow_sampleBitLen_pos b⟩, radixProd_pos hb, by simp⟩

/-- Single-round conditional PMF of $\mathcal{S}(B)$: condition `PMF.uniformFintype (Fin (2 ^ k))`
on `V < P` (`acceptSet b`) and apply `invHorner`. -/
def rejectionSamplerPMF {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) : PMF (KeySpace b) :=
  ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).filter (acceptSet b)
    (acceptSet_exists_mem_support b hb)).map (invHorner b hb)

/-- Definitional unfolding of `rejectionSamplerPMF`. -/
theorem rejectionSamplerPMF_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    rejectionSamplerPMF b hb =
      ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).filter (acceptSet b)
        (acceptSet_exists_mem_support b hb)).map (invHorner b hb) := by rfl

private lemma sum_uniform_acceptSet {L : ℕ} (b : Fin L → ℕ) :
    (∑' v : Fin (2 ^ sampleBitLen b),
      (acceptSet b).indicator (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))) v) =
      (radixProd b : ℝ≥0∞) / (2 ^ sampleBitLen b : ℝ≥0∞) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)]
  have hsum : ∑ v : Fin (2 ^ sampleBitLen b),
      (acceptSet b).indicator (PMF.uniformFintype (Fin (2 ^ sampleBitLen b))) v =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 ^ sampleBitLen b) ↦ v ∈ acceptSet b),
        (2 ^ sampleBitLen b : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ acceptSet b <;> simp [hv, PMF.uniformFintype_apply]
  have hcard : (Finset.univ.filter fun v : Fin (2 ^ sampleBitLen b) ↦ v ∈ acceptSet b).card =
      radixProd b := by
    rw [← Fintype.card_fin (radixProd b), ← Finset.card_univ]
    refine Finset.card_bij (fun (v : Fin (2 ^ sampleBitLen b)) hv ↦
      (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin (radixProd b))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ h; exact Fin.ext (congrArg (fun x : Fin (radixProd b) ↦ x.val) h)
    · intro u _
      refine ⟨⟨u.val, lt_of_lt_of_le u.isLt (radixProd_le_two_pow_sampleBitLen b)⟩, ?_, rfl⟩
      simp [u.isLt]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]

/-- Single-round conditional probability calculation (`thm:uniformity`): conditioned on
`V < P`, every integer `v < P` has probability `(1 / 2^k) / (P / 2^k) = 1 / P`. -/
theorem cond_acceptSet_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (v : Fin (2 ^ sampleBitLen b)) (hv : v.val < radixProd b) :
    ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).filter (acceptSet b)
      (acceptSet_exists_mem_support b hb)) v = (radixProd b : ℝ≥0∞)⁻¹ := by
  rw [PMF.filter_apply, sum_uniform_acceptSet b]
  have hv' : v ∈ acceptSet b := hv
  rw [Set.indicator_of_mem hv', PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))) (Or.inl (by simp)),
    inv_inv, mul_comm (radixProd b : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- Uniformity of `rejectionSamplerPMF` on `KeySpace b` (`thm:uniformity`): `rejectionSamplerPMF`
is the unique uniform distribution on `KeySpace b`. -/
theorem rejectionSamplerPMF_eq_uniformFintype {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    have : Nonempty (KeySpace b) := nonempty_keySpace hb
    rejectionSamplerPMF b hb = PMF.uniformFintype (KeySpace b) := by
  intro _
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  ext k
  rw [rejectionSamplerPMF_def]
  change (PMF.bind (PMF.bind ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).filter (acceptSet b)
    (acceptSet_exists_mem_support b hb)) (PMF.pure ∘ Fin.val)) (PMF.pure ∘ invHorner b hb)) k = _
  rw [PMF.bind_bind]
  simp only [Function.comp_def, PMF.pure_bind]
  rw [PMF.bind_apply]
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero]
  let v₀ : Fin (2 ^ sampleBitLen b) :=
    ⟨hornerForward b k, lt_of_lt_of_le (hornerForward_lt_radixProd hb k)
      (radixProd_le_two_pow_sampleBitLen b)⟩
  rw [tsum_eq_single v₀ fun v hv ↦ by
    by_cases hacc : v.val < radixProd b
    · have hne : invHorner b hb v.val ≠ k := fun h ↦ hv <| Fin.ext <| by
        have h' := congrArg (hornerForward b) h
        rwa [hornerForward_invHorner hb hacc] at h'
      simp [hne.symm]
    · have h0 : ((PMF.uniformFintype (Fin (2 ^ sampleBitLen b))).filter (acceptSet b)
          (acceptSet_exists_mem_support b hb)) v = 0 := by
        rw [PMF.filter_apply, Set.indicator_of_notMem (show v ∉ acceptSet b from hacc), zero_mul]
      simp [h0]]
  simp only [v₀, invHorner_hornerForward hb k, ↓reduceIte]
  rw [cond_acceptSet_apply b hb v₀ (hornerForward_lt_radixProd hb k), PMF.uniformFintype_apply,
    card_keySpace]

/-- The uniform PMF on `KeySpace b` factors as the independent product `PMF.pi` of coordinate
uniform PMFs on `Fin (b i)`. -/
theorem uniformFintype_keySpace_eq_pi {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    have : Nonempty (KeySpace b) := nonempty_keySpace hb
    have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
    PMF.uniformFintype (KeySpace b) = PMF.pi (fun i ↦ PMF.uniformFintype (Fin (b i))) := by
  intro _ _
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
  ext k
  rw [PMF.uniformFintype_apply, PMF.pi_apply, card_keySpace, radixProd_def]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_prod]
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (hb a).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), ih]

/-- Product factorization of `rejectionSamplerPMF` (`thm:uniformity`): `rejectionSamplerPMF b hb`
equals `PMF.pi (fun i ↦ PMF.uniformFintype (Fin (b i)))`. -/
theorem thm_uniformity_pmf_eq {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
    rejectionSamplerPMF b hb = PMF.pi (fun i ↦ PMF.uniformFintype (Fin (b i))) := by
  intro _
  exact (rejectionSamplerPMF_eq_uniformFintype b hb).trans (uniformFintype_keySpace_eq_pi b hb)

/-- Coordinate uniformity and mutual independence (`thm:uniformity`): under
`rejectionSamplerPMF b hb`, each coordinate `k_i` is uniform on `Fin (b i)` and the coordinates
`(k_0, ..., k_{L-1})` are mutually independent (`ProbabilityTheory.iIndepFun`). -/
theorem thm_uniformity_digits_iIndepFun {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
    (∀ i : Fin L, (rejectionSamplerPMF b hb).map (fun k ↦ k i) = PMF.uniformFintype (Fin (b i))) ∧
      ProbabilityTheory.iIndepFun (fun i (k : KeySpace b) ↦ k i)
        (rejectionSamplerPMF b hb).toMeasure := by
  intro _
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
  have hpi : (rejectionSamplerPMF b hb).toMeasure =
      Measure.pi (fun i : Fin L ↦ (PMF.uniformFintype (Fin (b i))).toMeasure) := by
    rw [thm_uniformity_pmf_eq b hb]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [PMF.toMeasure_apply_fintype, ← Finset.sum_attach (Finset.univ : Finset (KeySpace b))]
    have hset : ∑ x ∈ (Finset.univ : Finset (KeySpace b)).attach,
        (Set.univ.pi s).indicator
          (⇑(PMF.pi fun i ↦ PMF.uniformFintype (Fin (b i)))) x.1 =
        ∏ i : Fin L, ∑ y ∈ (Finset.univ : Finset (Fin (b i))),
          (s i).indicator (fun _ ↦ (b i : ℝ≥0∞)⁻¹) y := by
      have h1 : ∀ x ∈ (Finset.univ : Finset (KeySpace b)).attach,
          (Set.univ.pi s).indicator
            (⇑(PMF.pi fun i ↦ PMF.uniformFintype (Fin (b i)))) x.1 =
          ∏ i : Fin L, (s i).indicator (fun _ ↦ (b i : ℝ≥0∞)⁻¹) (x.1 i) := by
        intro x _
        by_cases hx : x.1 ∈ Set.univ.pi s
        · simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hx
          simp [hx, PMF.pi_apply, PMF.uniformFintype_apply]
        · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
          obtain ⟨i₀, hi₀⟩ := hx
          rw [Set.indicator_of_notMem (fun h ↦ hi₀ (Set.mem_pi.mp h i₀ (Set.mem_univ i₀))), Eq.comm]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem hi₀ (fun _ ↦ (b i₀ : ℝ≥0∞)⁻¹))
      rw [Finset.sum_congr rfl h1, Finset.sum_attach (Finset.univ : Finset (KeySpace b))
        (fun x ↦ ∏ i : Fin L, (s i).indicator (fun _ ↦ (b i : ℝ≥0∞)⁻¹) (x i))]
      exact (Fintype.prod_sum fun i y ↦ (s i).indicator (fun _ ↦ (b i : ℝ≥0∞)⁻¹) y).symm
    rw [hset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ s i <;> simp [hy, PMF.uniformFintype_apply]
  refine ⟨fun i ↦ PMF.ext fun y ↦ ?_, ?_⟩
  · have h1 : (rejectionSamplerPMF b hb).map (fun k ↦ k i) y =
        (rejectionSamplerPMF b hb).toMeasure ((fun k : KeySpace b ↦ k i) ⁻¹' {y}) := by
      rw [PMF.map_apply, PMF.toMeasure_apply_fintype,
        tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k i = y
      · simp [hk]
      · simp [hk, Ne.symm hk]
    let fam : ∀ j : Fin L, Set (Fin (b j)) :=
      fun j ↦ if h : j = i then h ▸ ({y} : Set (Fin (b i))) else Set.univ
    have hpre : ((fun k : KeySpace b ↦ k i) ⁻¹' {y}) = Set.univ.pi fam := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      constructor
      · intro hki j
        by_cases hj : j = i
        · subst hj; simp [fam, hki]
        · simp [fam, hj]
      · intro h
        have hi := h i
        simpa [fam] using hi
    rw [h1, hpi, hpre, Measure.pi_pi]
    have hprod : (∏ j : Fin L, (PMF.uniformFintype (Fin (b j))).toMeasure (fam j)) =
        (PMF.uniformFintype (Fin (b i))).toMeasure {y} := by
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by
        simp [fam, hj, measure_univ]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [fam]
    rw [hprod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      PMF.uniformFintype_apply]
  · rw [hpi]
    exact ProbabilityTheory.iIndepFun_pi fun i ↦ measurable_id.aemeasurable

/-- Perfect-secrecy preconditions (`cor:correct`): Algorithm 1 (`alg:sample`) satisfies all
preconditions for MR-OTP perfect secrecy. For any plaintext distribution `msgPMF : PMF (KeySpace b)`
and key drawn from `rejectionSamplerPMF b hb`, the ciphertext `C = mrOtpEncrypt b hb M K` is uniform
on `KeySpace b`, independent of `M` (`M ⟂ᵢ[P] C`, `mutualInfoRV M C P = 0`,
`condEntropyRVReal M C P = shannonEntropyRVReal M P`), and satisfies Shannon perfect secrecy
`Pr[M = m | C = c] = Pr[M = m]` for all `m, c`. -/
theorem cor_correct_mrotp_secrecy {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (msgPMF : PMF (KeySpace b)) :
    have : Nonempty (KeySpace b) := nonempty_keySpace hb
    let joint := mrOtpJointPMF b hb msgPMF (rejectionSamplerPMF b hb)
    let P : Measure (KeySpace b × KeySpace b) := joint.toMeasure
    let M : KeySpace b × KeySpace b → KeySpace b := Prod.fst
    let C : KeySpace b × KeySpace b → KeySpace b := Prod.snd
    joint.map Prod.snd = PMF.uniformFintype (KeySpace b) ∧
      M ⟂ᵢ[P] C ∧
      InformationTheory.mutualInfoRV M C P = 0 ∧
      InformationTheory.condEntropyRVReal M C P = InformationTheory.shannonEntropyRVReal M P ∧
      ∀ m c : KeySpace b, joint (m, c) / (joint.map Prod.snd) c = msgPMF m := by
  intro _ joint P M C
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have hjoint_val : ∀ m c : KeySpace b,
      joint (m, c) = msgPMF m * (Fintype.card (KeySpace b) : ℝ≥0∞)⁻¹ := fun m c ↦ by
    dsimp only [joint]
    rw [mrOtpJointPMF_apply, rejectionSamplerPMF_eq_uniformFintype b hb, PMF.uniformFintype_apply]
  have hcard_ne : (Fintype.card (KeySpace b) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [card_keySpace]; exact radixProd_ne_zero hb)
  have hcard_top : (Fintype.card (KeySpace b) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htsum_msg : ∑ m : KeySpace b, msgPMF m = 1 := by
    have h1 := msgPMF.tsum_coe
    rwa [tsum_eq_sum (s := (Finset.univ : Finset (KeySpace b)))
      (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1
  have hcip : joint.map Prod.snd = PMF.uniformFintype (KeySpace b) := by
    ext c
    rw [PMF.map_apply,
      tsum_eq_sum (s := (Finset.univ : Finset (KeySpace b × KeySpace b)))
        (fun x hx ↦ absurd (Finset.mem_univ x) hx),
      Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun m _ ↦ by
        simp [Ne.symm hc']) (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp only [↓reduceIte, hjoint_val]
    rw [← Finset.sum_mul, htsum_msg, one_mul, PMF.uniformFintype_apply]
  have hpost : ∀ m c : KeySpace b, joint (m, c) / (joint.map Prod.snd) c = msgPMF m := fun m c ↦ by
    rw [hcip, PMF.uniformFintype_apply, hjoint_val, div_eq_mul_inv, inv_inv, mul_assoc,
      ENNReal.inv_mul_cancel hcard_ne hcard_top, mul_one]
  have hind : M ⟂ᵢ[P] C := by
    classical
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hlhs : P (M ⁻¹' s ∩ C ⁻¹' t) =
        ∑ m : KeySpace b, ∑ c : KeySpace b, if m ∈ s ∧ c ∈ t then joint (m, c) else 0 := by
      rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hm : m ∈ s <;> by_cases hc : c ∈ t <;> simp [M, C, hm, hc]
    have hM : P (M ⁻¹' s) = ∑ m : KeySpace b, if m ∈ s then msgPMF m else 0 := by
      rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ s
      · simp only [hm, ↓reduceIte, Set.mem_preimage, Set.indicator_of_mem, hjoint_val,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_right_comm,
          ENNReal.mul_inv_cancel hcard_ne hcard_top, one_mul, M]
      · simp [M, hm]
    have hC : P (C ⁻¹' t) =
        ∑ c : KeySpace b, if c ∈ t then (Fintype.card (KeySpace b) : ℝ≥0∞)⁻¹ else 0 := by
      rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c ∈ t
      · simp only [hc, ↓reduceIte, Set.mem_preimage, Set.indicator_of_mem, hjoint_val,
          ← Finset.sum_mul, htsum_msg, one_mul, C]
      · simp [C, hc]
    rw [hlhs, hM, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hm : m ∈ s <;> by_cases hc : c ∈ t <;> simp [hm, hc, hjoint_val]
  exact ⟨hcip, hind,
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr hind,
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr hind,
    hpost⟩

/-- Worked rejection-sampling example (`ex:full`): for `B = (7, 13, 5)`, `P = 455`, `k = 9`:
- Round 1 bits `110101011` evaluate to `427 < 455` (accepted) and decompose as `(6, 7, 2)`.
- Hypothetical rejection bits `111111110` evaluate to `510 ≥ 455` (rejected). -/
theorem ex_full :
    let b : Fin 3 → ℕ := ![7, 13, 5]
    let hb : ∀ i : Fin 3, 0 < b i := fun i ↦ by fin_cases i <;> decide
    let bitsAccept : Fin 9 → Bool :=
      ![true, true, false, true, false, true, false, true, true]
    let bitsReject : Fin 9 → Bool :=
      ![true, true, true, true, true, true, true, true, false]
    bitsToNat bitsAccept = 427 ∧
      bitsToNat bitsAccept < radixProd b ∧
      (fun i ↦ (invHorner b hb (bitsToNat bitsAccept) i).val) = ![6, 7, 2] ∧
      bitsToNat bitsReject = 510 ∧
      radixProd b ≤ bitsToNat bitsReject := by
  intro b hb bitsAccept bitsReject
  have hacc : bitsToNat bitsAccept = 427 := by decide
  have hrej : bitsToNat bitsReject = 510 := by decide
  have hP : radixProd b = 455 := by simp [b, radixProd_def, Fin.prod_univ_three]
  refine ⟨hacc, by omega, ?_, hrej, by omega⟩
  rw [hacc]
  exact ex_decomposition.2.2.2.2.1

/-! ### Section 3.3: Expected Bit Cost, Acceptance Rates, Lemire & Draper–Saad Comparisons
(`prop:cost`, `rem:acceptance`, `rem:lemire`) -/

/-- Per-round acceptance probability `p = P / 2^k` packaged as a `unitInterval` element. -/
def acceptProbUnitInterval {L : ℕ} (b : Fin L → ℕ) : unitInterval :=
  ⟨(radixProd b : ℝ) / (2 ^ sampleBitLen b : ℝ),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast radixProd_le_two_pow_sampleBitLen b)⟩

/-- Definitional unfolding of `acceptProbUnitInterval`. -/
theorem acceptProbUnitInterval_def {L : ℕ} (b : Fin L → ℕ) :
    acceptProbUnitInterval b =
      ⟨(radixProd b : ℝ) / (2 ^ sampleBitLen b : ℝ),
        div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity)).mpr
          (by exact_mod_cast radixProd_le_two_pow_sampleBitLen b)⟩ := by rfl

/-- Real value of `acceptProbUnitInterval`. -/
@[simp]
theorem acceptProbUnitInterval_val {L : ℕ} (b : Fin L → ℕ) :
    (acceptProbUnitInterval b : ℝ) = (radixProd b : ℝ) / (2 ^ sampleBitLen b : ℝ) := by rfl

/-- When `2 ≤ radixProd b`, `acceptProbUnitInterval b` is at least `1 / 2`. -/
theorem half_le_acceptProbUnitInterval {L : ℕ} (b : Fin L → ℕ)
    (hP : 2 ≤ radixProd b) : (1 : ℝ) / 2 ≤ (acceptProbUnitInterval b : ℝ) :=
  half_le_radixProd_div_two_pow_sampleBitLen hP

/-- Expected number of `k`-bit rounds consumed by $\mathcal{S}(B)$ (`1 + E[Geometric(p)]`). -/
def expectedRounds {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) : ℝ :=
  have := radixProd_pos hb
  1 + ∫ x, x ∂((geometricMeasure (acceptProbUnitInterval b)).map (Nat.cast : ℕ → ℝ))

/-- Definitional unfolding of `expectedRounds`. -/
theorem expectedRounds_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    expectedRounds b hb =
      1 + ∫ x, x ∂((geometricMeasure (acceptProbUnitInterval b)).map (Nat.cast : ℕ → ℝ)) := by
  rfl

/-- Expected number of random bits consumed by $\mathcal{S}(B)$ (`k * expectedRounds b hb`). -/
def expectedBits {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) : ℝ :=
  (sampleBitLen b : ℝ) * expectedRounds b hb

/-- Definitional unfolding of `expectedBits`. -/
theorem expectedBits_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    expectedBits b hb = (sampleBitLen b : ℝ) * expectedRounds b hb := by rfl

/-- Expected rejection-sampling rounds (`prop:cost`): for every positive base sequence `b`,
`expectedRounds b hb = 2 ^ k / P`. -/
theorem prop_cost_expected_rounds {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    expectedRounds b hb = (2 ^ sampleBitLen b : ℝ) / (radixProd b : ℝ) := by
  rw [expectedRounds_def, TauCeti.Probability.integral_id_map_cast_geometricMeasure,
    acceptProbUnitInterval_val]
  have hP : (radixProd b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (radixProd_ne_zero hb)
  have h2k : (2 ^ sampleBitLen b : ℝ) ≠ 0 := by positivity
  field_simp [hP, h2k]
  ring

/-- Expected bit cost bound (`prop:cost`): whenever `1 ≤ L` and `∀ i, 2 ≤ b i`, the expected number
of rounds is at most `2` and the expected bit consumption satisfies
`expectedBits b hb = k * (2 ^ k / P) ≤ 2 * k`. -/
theorem prop_cost_bound {L : ℕ} (hL : 1 ≤ L) (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i) :
    let hb0 := pos_of_two_le hb
    expectedRounds b hb0 ≤ 2 ∧
      expectedBits b hb0 =
        (sampleBitLen b : ℝ) * ((2 ^ sampleBitLen b : ℝ) / (radixProd b : ℝ)) ∧
      expectedBits b hb0 ≤ 2 * (sampleBitLen b : ℝ) := by
  intro hb0
  have hP2 : 2 ≤ radixProd b := two_le_radixProd hL hb
  have hrounds_eq := prop_cost_expected_rounds b hb0
  have hrounds_le : expectedRounds b hb0 ≤ 2 := by
    rw [hrounds_eq, div_le_iff₀ (by exact_mod_cast radixProd_pos hb0)]
    exact_mod_cast two_pow_sampleBitLen_le_two_mul_radixProd hP2
  refine ⟨hrounds_le, by rw [expectedBits_def, hrounds_eq], ?_⟩
  rw [expectedBits_def, mul_comm]
  exact mul_le_mul_of_nonneg_right hrounds_le (Nat.cast_nonneg _)

/-- Practical acceptance rates and expected rounds (`rem:acceptance`) for the four natural alphabet
families `(4)^L`, `(26)^5`, `(26, 10, 8)`, and `(20)^4`. -/
theorem rem_acceptance_examples (L : ℕ) :
    (let b4 : Fin L → ℕ := fun _ ↦ 4
     let hb4 : ∀ i : Fin L, 0 < b4 i := fun _ ↦ by decide
     radixProd b4 = 2 ^ (2 * L) ∧
       sampleBitLen b4 = 2 * L ∧
       (acceptProbUnitInterval b4 : ℝ) = 1 ∧
       expectedRounds b4 hb4 = 1) ∧
    (let b26 : Fin 5 → ℕ := fun _ ↦ 26
     let hb26 : ∀ i : Fin 5, 0 < b26 i := fun _ ↦ by decide
     radixProd b26 = 11881376 ∧
       sampleBitLen b26 = 24 ∧
       (acceptProbUnitInterval b26 : ℝ) = 11881376 / 16777216 ∧
       (70 : ℝ) / 100 < (acceptProbUnitInterval b26 : ℝ) ∧
       expectedRounds b26 hb26 < 3 / 2) ∧
    (let bmix : Fin 3 → ℕ := ![26, 10, 8]
     let hbmix : ∀ i : Fin 3, 0 < bmix i := fun i ↦ by fin_cases i <;> decide
     radixProd bmix = 2080 ∧
       sampleBitLen bmix = 12 ∧
       (acceptProbUnitInterval bmix : ℝ) = 2080 / 4096 ∧
       (1 : ℝ) / 2 < (acceptProbUnitInterval bmix : ℝ) ∧
       expectedRounds bmix hbmix < 2) ∧
    (let b20 : Fin 4 → ℕ := fun _ ↦ 20
     let hb20 : ∀ i : Fin 4, 0 < b20 i := fun _ ↦ by decide
     radixProd b20 = 160000 ∧
       sampleBitLen b20 = 18 ∧
       (acceptProbUnitInterval b20 : ℝ) = 160000 / 262144 ∧
       (60 : ℝ) / 100 < (acceptProbUnitInterval b20 : ℝ) ∧
       expectedRounds b20 hb20 < 7 / 4) := by
  have hcase : ∀ {M : ℕ} (b : Fin M → ℕ) (hb : ∀ i, 0 < b i) (P k : ℕ),
      radixProd b = P → 2 ^ (k - 1) < P → P ≤ 2 ^ k →
      sampleBitLen b = k ∧
        (acceptProbUnitInterval b : ℝ) = (P : ℝ) / (2 ^ k : ℝ) ∧
        expectedRounds b hb = (2 ^ k : ℝ) / (P : ℝ) := by
    intro M b hb P k hP hlo hhi
    have hk : sampleBitLen b = k := by
      rw [sampleBitLen_def, hP]
      refine le_antisymm ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhi) ?_
      by_contra hlt; push Not at hlt
      have h1 := Nat.le_pow_clog Nat.one_lt_two P
      have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show Nat.clog 2 P ≤ k - 1 by omega)
      omega
    exact ⟨hk, by rw [acceptProbUnitInterval_val, hP, hk],
      by rw [prop_cost_expected_rounds, hP, hk]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b4 hb4
    have hP : radixProd b4 = 2 ^ (2 * L) := by
      rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hk : sampleBitLen b4 = 2 * L := by
      rw [sampleBitLen_def, hP, Nat.clog_pow _ _ Nat.one_lt_two]
    exact ⟨hP, hk, by rw [acceptProbUnitInterval_val, hP, hk]; norm_num,
      by rw [prop_cost_expected_rounds, hP, hk]; norm_num⟩
  · intro b26 hb26
    have hP : radixProd b26 = 11881376 := by
      rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
    obtain ⟨hk, hacc, hr⟩ := hcase b26 hb26 11881376 24 hP (by norm_num) (by norm_num)
    exact ⟨hP, hk, by rw [hacc]; norm_num, by rw [hacc]; norm_num, by rw [hr]; norm_num⟩
  · intro bmix hbmix
    have hP : radixProd bmix = 2080 := by simp [bmix, radixProd_def, Fin.prod_univ_three]
    obtain ⟨hk, hacc, hr⟩ := hcase bmix hbmix 2080 12 hP (by norm_num) (by norm_num)
    exact ⟨hP, hk, by rw [hacc]; norm_num, by rw [hacc]; norm_num, by rw [hr]; norm_num⟩
  · intro b20 hb20
    have hP : radixProd b20 = 160000 := by
      rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
    obtain ⟨hk, hacc, hr⟩ := hcase b20 hb20 160000 18 hP (by norm_num) (by norm_num)
    exact ⟨hP, hk, by rw [hacc]; norm_num, by rw [hacc]; norm_num, by rw [hr]; norm_num⟩

/-- Lemire's multiplication-based acceptance count (`rem:lemire`): for every `0 < P ≤ 2 ^ k`, the
set of `k`-bit integers `v : Fin (2 ^ k)` whose low `k` bits `(v * P) % 2^k` satisfy
`2 ^ k - P ≤ (v * P) % 2 ^ k` is in bijection with `Fin P` via the high `k`-bit word
`v ↦ (v * P) / 2 ^ k`, hence has exact cardinality `P`. -/
theorem lemire_accept_card_eq (P k : ℕ) (hP : 0 < P) (hPk : P ≤ 2 ^ k) :
    (Finset.univ.filter fun v : Fin (2 ^ k) ↦ 2 ^ k - P ≤ (v.val * P) % 2 ^ k).card = P := by
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  conv_rhs => rw [← Fintype.card_fin P, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (v : Fin (2 ^ k)) _ ↦
      (⟨(v.val * P) / 2 ^ k, Nat.div_lt_of_lt_mul
        (mul_comm P (2 ^ k) ▸ Nat.mul_lt_mul_of_pos_right v.isLt hP)⟩ : Fin P))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hdiv : (v₁.val * P) / 2 ^ k = (v₂.val * P) / 2 ^ k := congrArg Fin.val heq
    have hdm₁ := Nat.div_add_mod (v₁.val * P) (2 ^ k)
    have hdm₂ := Nat.div_add_mod (v₂.val * P) (2 ^ k)
    have hmod₁ : (v₁.val * P) % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2k
    have hmod₂ : (v₂.val * P) % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2k
    rw [hdiv] at hdm₁
    by_cases h12 : v₁.val ≤ v₂.val
    · by_cases h21 : v₂.val ≤ v₁.val
      · exact Fin.ext (le_antisymm h12 h21)
      · have hle : (v₁.val + 1) * P ≤ v₂.val * P :=
          Nat.mul_le_mul_right P (Nat.succ_le_of_lt (Nat.lt_of_not_ge h21))
        rw [Nat.add_one_mul] at hle; omega
    · have hle : (v₂.val + 1) * P ≤ v₁.val * P :=
        Nat.mul_le_mul_right P (Nat.succ_le_of_lt (Nat.lt_of_not_ge h12))
      rw [Nat.add_one_mul] at hle; omega
  · intro x _
    let A := (x.val + 1) * 2 ^ k - P
    have hx1 : x.val + 1 ≤ P := x.isLt
    have hAP : A + P = (x.val + 1) * 2 ^ k :=
      Nat.sub_add_cancel (le_trans hPk (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    let v : ℕ := (A + P - 1) / P
    have hvP_le : v * P ≤ A + P - 1 := Nat.div_mul_le_self _ _
    have hvP_gt : A + P - 1 < v * P + P := by
      have hlt := Nat.lt_mul_div_succ (A + P - 1) hP
      rwa [mul_comm, Nat.add_one_mul] at hlt
    have hmul : v * P < 2 ^ k * P := by
      have : (x.val + 1) * 2 ^ k ≤ 2 ^ k * P :=
        mul_comm (2 ^ k) P ▸ Nat.mul_le_mul_right _ hx1
      omega
    have hx1_mul : (x.val + 1) * 2 ^ k = x.val * 2 ^ k + 2 ^ k := Nat.add_one_mul x.val (2 ^ k)
    have hdiv : (v * P) / 2 ^ k = x.val := Nat.div_eq_of_lt_le (by omega) (by omega)
    refine ⟨⟨v, Nat.lt_of_mul_lt_mul_right hmul⟩, ?_, Fin.ext hdiv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdm := Nat.div_add_mod (v * P) (2 ^ k)
    have hsub_add : 2 ^ k - P + P = 2 ^ k := Nat.sub_add_cancel hPk
    rw [hdiv, mul_comm (2 ^ k)] at hdm; omega

/-- Lemire's exact rejection count and probability (`rem:lemire`): for every `0 < P ≤ 2 ^ k`:
1. The rejected `k`-bit integers `v : Fin (2 ^ k)` satisfying `(v * P) % 2 ^ k < 2 ^ k - P`
   have exact cardinality `2 ^ k - P` (and `2 ^ k - P = (2 ^ k - P) % 2 ^ k` whenever `P < 2 ^ k`).
2. When `2 ^ k ≤ 2 * P`, the rejection probability `(2 ^ k - P : ℝ) / 2 ^ k` is at most `1 / 2`. -/
theorem lemire_reject_card_eq (P k : ℕ) (hP : 0 < P) (hPk : P ≤ 2 ^ k) :
    (Finset.univ.filter fun v : Fin (2 ^ k) ↦ (v.val * P) % 2 ^ k < 2 ^ k - P).card =
      2 ^ k - P ∧
    (P < 2 ^ k → 2 ^ k - P = (2 ^ k - P) % 2 ^ k) ∧
    (2 ^ k ≤ 2 * P → ((2 ^ k - P : ℕ) : ℝ) / (2 ^ k : ℝ) ≤ 1 / 2) := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ k))))
    (p := fun v : Fin (2 ^ k) ↦ 2 ^ k - P ≤ (v.val * P) % 2 ^ k)
  simp_rw [not_le] at hcomp
  rw [lemire_accept_card_eq P k hP hPk, Finset.card_univ, Fintype.card_fin] at hcomp
  refine ⟨by omega, fun hlt ↦ (Nat.mod_eq_of_lt (by omega)).symm, fun h2P ↦ ?_⟩
  rw [div_le_div_iff₀ (by positivity) two_pos, one_mul]
  exact_mod_cast (show (2 ^ k - P) * 2 ≤ 2 ^ k by omega)

/-- Comparison with Draper and Saad's entropy-optimal bound (`rem:lemire`): for `2 ≤ P`
(`P = radixProd b`, `k = sampleBitLen b`), Shannon's lower bound `log₂ P` and the expected bit
consumption `k · (2^k / P)` satisfy:
1. `Real.logb 2 P ≤ (k : ℝ)` and `Real.logb 2 P ≤ (k : ℝ) * ((2 ^ k : ℝ) / (P : ℝ))`,
2. `(k : ℝ) / Real.logb 2 P ≤ 1 + 1 / Real.logb 2 P`, and
3. `(k : ℝ) * ((2 ^ k : ℝ) / (P : ℝ)) ≤ 2 * (Real.logb 2 P + 1)`. -/
theorem rem_draper_saad_gap {L : ℕ} (b : Fin L → ℕ) (hP : 2 ≤ radixProd b) :
    let P : ℝ := (radixProd b : ℝ)
    let k : ℝ := (sampleBitLen b : ℝ)
    Real.logb 2 P ≤ k ∧ Real.logb 2 P ≤ k * ((2 ^ sampleBitLen b : ℝ) / P) ∧
      k / Real.logb 2 P ≤ 1 + 1 / Real.logb 2 P ∧
      k * ((2 ^ sampleBitLen b : ℝ) / P) ≤ 2 * (Real.logb 2 P + 1) := by
  intro P k
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hP_ge2 : (2 : ℝ) ≤ P := by dsimp [P]; exact_mod_cast hP
  have hlog_pos : 0 < Real.logb 2 P := (Real.logb_pos_iff one_lt_two hP_pos).mpr (by linarith)
  have hk_ge1 : 1 ≤ sampleBitLen b := one_le_sampleBitLen hP
  have hP_le : P ≤ (2 : ℝ) ^ sampleBitLen b := by
    dsimp [P]; exact_mod_cast radixProd_le_two_pow_sampleBitLen b
  have hlog_le_k : Real.logb 2 P ≤ k := by
    have h2 := Real.logb_le_logb_of_le one_lt_two hP_pos hP_le
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2
  have hratio_ge1 : 1 ≤ (2 ^ sampleBitLen b : ℝ) / P := (one_le_div hP_pos).mpr hP_le
  have hk_le_log_add_one : k ≤ Real.logb 2 P + 1 := by
    have hlog := Real.logb_lt_logb one_lt_two (by positivity)
      (by dsimp [P]; exact_mod_cast two_pow_pred_sampleBitLen_lt_radixProd hP :
        (2 : ℝ) ^ (sampleBitLen b - 1) < P)
    simp only [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hk_ge1, Nat.cast_one] at hlog
    linarith
  have hdiv_le : k / Real.logb 2 P ≤ 1 + 1 / Real.logb 2 P := by
    rw [div_le_iff₀ hlog_pos, add_mul, one_mul, div_mul_cancel₀ _ hlog_pos.ne']
    exact hk_le_log_add_one
  have hratio_le2 : (2 ^ sampleBitLen b : ℝ) / P ≤ 2 := by
    rw [div_le_iff₀ hP_pos]; dsimp [P]
    exact_mod_cast two_pow_sampleBitLen_le_two_mul_radixProd hP
  exact ⟨hlog_le_k, by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _], hdiv_le,
    by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (2 ^ sampleBitLen b : ℝ) / P from by positivity]⟩

end Papers.arxiv_2606_18526
