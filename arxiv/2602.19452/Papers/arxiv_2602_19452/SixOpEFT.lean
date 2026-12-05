module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2602_19452.IntervalRounding
public import Papers.arxiv_2602_19452.ThreeOpEFT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Six-Operation Addition EFT and Compensated Summation Algorithms in Dekker's System

This module formalizes Dekker's six-operation error-free transformation (`add6op`) for binary
floating-point addition without exponent-ordering assumptions, its output-relative and
input-relative compensation error bounds, relative perturbation extraction, and the five concrete
floating-point recursive and compensated summation algorithms from Longfei Gao and Frimpong Baidoo,
*"Dekker's floating point number system and compensated summation algorithms"*
(`arXiv:2602.19452v1`), under standard Lean axioms.

## Main declarations

- `add6op`, `add6op_fst`, `add6op_snd`, `add6op_fst_mem_dekkerSet`, `add6op_snd_mem_dekkerSet`,
  `add6op_zero_left`, `add6op_zero_right`, `add6op_add_neg_self`, `add6op_neg_add_self`.
- `add6op_exact_steps`, `add6op_eft`, `add6op_snd_eq_sub`, `add6op_eq_pair`,
  `add6op_eft_roundWith`, `add6op_eft_rn`, `add6op_snd_eq_sub_rn`, `add6op_rn_eq_pair`.
- `add6op_snd_bounds_output`, `add6op_snd_le_unitRoundoff_mul_add`, `exists_rel_error_add6op`.
- `recSum`, `compSum3op`, `compSum6op`, `compSumDouble6op`, `compSumTriple6op`, together with
  their `_zero`, `_succ`, and `_mem_dekkerSet` lemmas.

## Source correspondence

- `arXiv:2602.19452v1`, Section 3: `\label{DekkerAdditionEFT6op}`,
  `\label{thm:6opEFTadditionDekker}` (Theorem 3.2: `add6op`, `add6op_exact_steps`, `add6op_eft`,
  `add6op_snd_eq_sub`, `add6op_eq_pair`, `add6op_eft_roundWith`, `add6op_eft_rn`);
  `\label{col:bound_zz_by_exponent_e(z)}` (Corollary 3.7, 6op: `add6op_snd_bounds_output`);
  `\label{col:bound_zz_by_(x+y)}` (Corollary 3.9, 6op: `add6op_snd_le_unitRoundoff_mul_add`).
- `arXiv:2602.19452v1`, Section 4: `exists_rel_error_add6op`; `\label{alg:recursive_summation}`
  (`recSum`); `\label{alg:recursive_summation_3op}` (`compSum3op`);
  `\label{alg:recursive_summation_6op}` (`compSum6op`);
  `\label{alg:recursive_summation_double_6op}` (`compSumDouble6op`);
  `\label{alg:recursive_summation_triple_6op}` (`compSumTriple6op`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Dekker's six-operation addition transformation (`add6op`) -/

/-- Dekker's six-operation floating-point addition transformation computing `z = fl (x + y)` and
two-stage compensation `zz = fl (z1 + z2)` via `w = fl (z - x)`, `z1 = fl (y - w)`,
`v = fl (w - z)`, and `z2 = fl (x + v)`. -/
def add6op (fl : ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  let z := fl (x + y)
  let w := fl (z - x)
  let z1 := fl (y - w)
  let v := fl (w - z)
  let z2 := fl (x + v)
  let zz := fl (z1 + z2)
  (z, zz)

theorem add6op_def (fl : ℝ → ℝ) (x y : ℝ) :
    add6op fl x y =
      (let z := fl (x + y); let w := fl (z - x); let z1 := fl (y - w)
       let v := fl (w - z); let z2 := fl (x + v); let zz := fl (z1 + z2); (z, zz)) := by rfl

/-- First output component `(add6op fl x y).1 = fl (x + y)`. -/
@[simp, grind =] theorem add6op_fst (fl : ℝ → ℝ) (x y : ℝ) :
    (add6op fl x y).1 = fl (x + y) := by rfl

/-- Second output component `(add6op fl x y).2` in terms of the five compensation roundings. -/
theorem add6op_snd (fl : ℝ → ℝ) (x y : ℝ) :
    (add6op fl x y).2 = (let z := fl (x + y); let w := fl (z - x); let z1 := fl (y - w)
      let v := fl (w - z); let z2 := fl (x + v); fl (z1 + z2)) := by rfl

/-- First output of `add3op` belongs to `F.dekkerSet` under optimal rounding. -/
theorem add3op_fst_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (x y : ℝ) : (add3op fl x y).1 ∈ F.dekkerSet := by
  rw [add3op_fst]; exact hfl.mem (x + y)
/-- Second output of `add3op` belongs to `F.dekkerSet` under optimal rounding. -/
theorem add3op_snd_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (x y : ℝ) : (add3op fl x y).2 ∈ F.dekkerSet := by
  rw [add3op_snd]; exact hfl.mem _
/-- First output of `add6op` belongs to `F.dekkerSet` under optimal rounding. -/
theorem add6op_fst_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (x y : ℝ) : (add6op fl x y).1 ∈ F.dekkerSet :=
  hfl.mem (x + y)
/-- Second output of `add6op` belongs to `F.dekkerSet` under optimal rounding. -/
theorem add6op_snd_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (x y : ℝ) : (add6op fl x y).2 ∈ F.dekkerSet := hfl.mem _
/-- Both outputs of `add6op` belong to `F.dekkerSet` under optimal rounding. -/
theorem add6op_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (x y : ℝ) :
    (add6op fl x y).1 ∈ F.dekkerSet ∧ (add6op fl x y).2 ∈ F.dekkerSet :=
  ⟨add6op_fst_mem_dekkerSet hfl x y, add6op_snd_mem_dekkerSet hfl x y⟩

private lemma exact_steps_of_flAdd_exact {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hz : fl (x + y) = x + y) :
    let z := fl (x + y); let w := fl (z - x); let z1 := fl (y - w)
    let v := fl (w - z); let z2 := fl (x + v); let zz := fl (z1 + z2)
    z1 = y - w ∧ v = w - z ∧ z2 = x + v ∧ w - z2 = z - x ∧ zz = z1 + z2 := by
  dsimp only
  have hfl0 : fl 0 = 0 := hfl.eq_self F.zero_mem_dekkerSet
  have hw : fl (fl (x + y) - x) = y := by
    rw [show fl (x + y) - x = y by linarith]; exact hfl.eq_self hy
  have hz1 : fl (y - fl (fl (x + y) - x)) = 0 := by rw [hw, sub_self, hfl0]
  have hv : fl (fl (fl (x + y) - x) - fl (x + y)) = -x := by
    rw [hw, hz, show y - (x + y) = -x by ring]; exact hfl.eq_self (F.neg_mem_dekkerSet hx)
  have hz2 : fl (x + fl (fl (fl (x + y) - x) - fl (x + y))) = 0 := by rw [hv, add_neg_cancel, hfl0]
  have hzz : fl (fl (y - fl (fl (x + y) - x)) +
      fl (x + fl (fl (fl (x + y) - x) - fl (x + y)))) = 0 := by rw [hz1, hz2, add_zero, hfl0]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Left zero identity `add3op fl 0 y = (y, 0)` for `y ∈ F.dekkerSet` under faithful rounding. -/
theorem add3op_zero_left {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {y : ℝ} (hy : y ∈ F.dekkerSet) :
    add3op fl 0 y = (y, 0) := by
  ext <;> simp [add3op_fst, add3op_snd, hfl.eq_self hy, hfl.eq_self F.zero_mem_dekkerSet]

/-- Right zero identity `add3op fl x 0 = (x, 0)` for `x ∈ F.dekkerSet` under faithful rounding. -/
theorem add3op_zero_right {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : x ∈ F.dekkerSet) :
    add3op fl x 0 = (x, 0) := by
  ext <;> simp [add3op_fst, add3op_snd, hfl.eq_self hx, hfl.eq_self F.zero_mem_dekkerSet]

/-- Left zero identity `add6op fl 0 y = (y, 0)` for `y ∈ F.dekkerSet` under faithful rounding. -/
theorem add6op_zero_left {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {y : ℝ} (hy : y ∈ F.dekkerSet) :
    add6op fl 0 y = (y, 0) := by
  have hz : fl (0 + y) = 0 + y := by rw [zero_add]; exact hfl.eq_self hy
  obtain ⟨hz1, _, _, hw_z2, hzz⟩ := exact_steps_of_flAdd_exact hfl F.zero_mem_dekkerSet hy hz
  ext; · rw [add6op_fst, hz, zero_add]
  · rw [add6op_snd]; dsimp only; linarith

/-- Right zero identity `add6op fl x 0 = (x, 0)` for `x ∈ F.dekkerSet` under faithful rounding. -/
theorem add6op_zero_right {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : x ∈ F.dekkerSet) :
    add6op fl x 0 = (x, 0) := by
  have hz : fl (x + 0) = x + 0 := by rw [add_zero]; exact hfl.eq_self hx
  obtain ⟨hz1, _, _, hw_z2, hzz⟩ := exact_steps_of_flAdd_exact hfl hx F.zero_mem_dekkerSet hz
  ext; · rw [add6op_fst, hz, add_zero]
  · rw [add6op_snd]; dsimp only; linarith

/-- Exact cancellation `add6op fl x (-x) = (0, 0)` for `x ∈ F.dekkerSet` under faithful rounding. -/
theorem add6op_add_neg_self {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : x ∈ F.dekkerSet) :
    add6op fl x (-x) = (0, 0) := by
  have hz : fl (x + -x) = x + -x := by rw [add_neg_cancel]; exact hfl.eq_self F.zero_mem_dekkerSet
  obtain ⟨hz1, _, _, hw_z2, hzz⟩ := exact_steps_of_flAdd_exact hfl hx (F.neg_mem_dekkerSet hx) hz
  ext; · rw [add6op_fst, hz, add_neg_cancel]
  · rw [add6op_snd]; dsimp only; linarith

/-- Exact cancellation `add6op fl (-x) x = (0, 0)` for `x ∈ F.dekkerSet` under faithful rounding. -/
theorem add6op_neg_add_self {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : x ∈ F.dekkerSet) :
    add6op fl (-x) x = (0, 0) := by
  simpa [neg_neg] using add6op_add_neg_self hfl (F.neg_mem_dekkerSet hx)

/-! ### Unconditional six-operation addition EFT in binary Dekker formats -/

private lemma isOptimalRound_neg_conj_six {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) : IsOptimalRound F.dekkerSet (fun u ↦ -fl (-u)) := by
  rw [isOptimalRound_iff]; intro x; refine ⟨F.neg_mem_dekkerSet (hfl.mem (-x)), fun a ha ↦ ?_⟩
  have hdist := hfl.abs_sub_le (-x) (F.neg_mem_dekkerSet ha)
  rwa [show |-fl (-x) - x| = |fl (-x) - -x| by rw [show -fl (-x) - x = -(fl (-x) - -x) by ring,
    abs_neg], show |a - x| = |-a - -x| by rw [show a - x = -(-a - -x) by ring, abs_neg]]

private lemma binary_zpow_add_one_six {F : DekkerFormat} (hb : F.base = 2) (e : ℤ) :
    (F.base : ℝ) ^ (e + 1) = 2 * (F.base : ℝ) ^ e := by
  rw [zpow_add_one₀ F.base_pos.ne', hb, Nat.cast_ofNat, mul_comm]

private lemma repr_toReal_le_of_exp_le {F : DekkerFormat} (r : DekkerRepr F) {e : ℤ}
    (he : r.exp ≤ e) : r.toReal ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ e := by
  have hM_nn : (0 : ℝ) ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
    have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) ≤ F.mantBound - 1 by omega)
  exact (le_abs_self _).trans <| r.abs_toReal ▸
    (mul_le_mul_of_nonneg_right (by exact_mod_cast r.abs_mant_le_pred)
      (zpow_pos F.base_pos r.exp).le).trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le he) hM_nn)

private lemma z1_exact_of_pos_overflow {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F)
    (hd : rx.exp < ry.exp) (hpos : F.maxVal < rx.toReal + ry.toReal) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal)
    fl (ry.toReal - w) = ry.toReal - w ∧
      ∃ rz1 : DekkerRepr F, ry.exp - 1 ≤ rz1.exp ∧ rz1.toReal = fl (ry.toReal - w) := by
  dsimp only; set z : ℝ := fl (rx.toReal + ry.toReal); set w : ℝ := fl (z - rx.toReal)
  have hry_emax : ry.exp = F.emax := by
    rcases ry.exp_le_emax.lt_or_eq with hlt | heq
    · exfalso
      let B : DekkerRepr F := ⟨F.mantBound - 1, ry.exp + 1,
        by have := F.one_lt_mantBound; exact abs_lt.mpr ⟨by omega, by omega⟩,
        by have := ry.emin_le_exp; omega, by omega⟩
      have hB_le : B.toReal ≤ F.maxVal := (le_abs_self _).trans B.abs_toReal_le_maxVal
      rw [DekkerRepr.toReal_mk, binary_zpow_add_one_six hb ry.exp] at hB_le
      linarith [repr_toReal_le_of_exp_le rx hd.le, repr_toReal_le_of_exp_le ry le_rfl]
    · exact heq
  have hz : z = F.maxVal := hfl.eq_maxVal_of_le hpos.le
  set e1 : ℤ := F.emax - 1
  have he1_lo : F.emin ≤ e1 := by have := F.emin_lt_emax; omega
  have he1_hi : e1 ≤ F.emax := by omega
  have hb_emax : (F.base : ℝ) ^ F.emax = 2 * (F.base : ℝ) ^ e1 := by
    simpa [e1] using binary_zpow_add_one_six hb e1
  have hzx_lo : ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ e1 ≤ z - rx.toReal := by
    rw [hz, F.maxVal_def, hb_emax]
    linarith [repr_toReal_le_of_exp_le rx (show rx.exp ≤ e1 by omega)]
  let r_lo : DekkerRepr F := ⟨F.mantBound - 1, e1,
    by have := F.one_lt_mantBound; exact abs_lt.mpr ⟨by omega, by omega⟩, he1_lo, he1_hi⟩
  have hw_lo : ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ e1 ≤ w :=
    hfl.isFaithfulRound.ge_of_mem (F.mem_dekkerSet_iff.mpr ⟨r_lo, DekkerRepr.toReal_mk ..⟩) hzx_lo
  have hw_le_y : w ≤ ry.toReal :=
    hfl.isFaithfulRound.le_of_mem (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩) (by linarith)
  have hw_hi : w ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax :=
    hw_le_y.trans (repr_toReal_le_of_exp_le ry ry.exp_le_emax)
  have hry_le : ry.mant ≤ F.mantBound - 1 := (le_abs_self _).trans ry.abs_mant_le_pred
  obtain ⟨rw, _, hrw_val, ⟨hrw_exp, hmlo, hmhi⟩ | ⟨hrw_exp, hmlo, _⟩⟩ :=
    F.exists_normal_repr_across_binade (show w ∈ F.dekkerSet from hfl.mem _) F.emin_lt_emax
      (by have := F.normalLower_lt_mantBound; omega) (by omega) hw_lo hw_hi
  · set m1 : ℤ := 2 * ry.mant - (F.mantBound - 1)
    have hdiff : (m1 : ℝ) * (F.base : ℝ) ^ e1 = ry.toReal - w := by
      rw [← hrw_val, ry.toReal_def, rw.toReal_def, hry_emax, hrw_exp, show rw.mant = F.mantBound - 1
        by omega, hb_emax]; push_cast [m1]; ring
    have hm1_nn : 0 ≤ m1 := by
      exact_mod_cast nonneg_of_mul_nonneg_left
        (show (0 : ℝ) ≤ (m1 : ℝ) * (F.base : ℝ) ^ e1 by rw [hdiff]; linarith)
        (zpow_pos F.base_pos e1)
    let rz1 : DekkerRepr F := ⟨m1, e1, by rw [abs_of_nonneg hm1_nn]; omega, he1_lo, he1_hi⟩
    have hz1 : fl (ry.toReal - w) = ry.toReal - w :=
      hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rz1, (DekkerRepr.toReal_mk ..).trans hdiff⟩)
    exact ⟨hz1, rz1, by dsimp [rz1, e1]; omega,
      (DekkerRepr.toReal_mk ..).trans (hdiff.trans hz1.symm)⟩
  · set m1 : ℤ := ry.mant - rw.mant
    have hdiff : (m1 : ℝ) * (F.base : ℝ) ^ F.emax = ry.toReal - w := by
      rw [← hrw_val, ry.toReal_def, rw.toReal_def, hry_emax, hrw_exp]; push_cast [m1]; ring
    have hm1_nn : 0 ≤ m1 := by
      exact_mod_cast nonneg_of_mul_nonneg_left
        (show (0 : ℝ) ≤ (m1 : ℝ) * (F.base : ℝ) ^ F.emax by rw [hdiff]; linarith)
        (zpow_pos F.base_pos F.emax)
    have hrw_pos : 0 < rw.mant := lt_of_lt_of_le F.normalLower_pos hmlo
    let rz1 : DekkerRepr F :=
      ⟨m1, F.emax, by rw [abs_of_nonneg hm1_nn]; omega, F.emin_le_emax, le_rfl⟩
    have hz1 : fl (ry.toReal - w) = ry.toReal - w :=
      hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rz1, (DekkerRepr.toReal_mk ..).trans hdiff⟩)
    exact ⟨hz1, rz1, by dsimp [rz1]; omega,
      (DekkerRepr.toReal_mk ..).trans (hdiff.trans hz1.symm)⟩

private lemma z1_exact_of_overflow {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F)
    (hd : rx.exp < ry.exp) (hovf : F.maxVal < |rx.toReal + ry.toReal|) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal)
    fl (ry.toReal - w) = ry.toReal - w ∧
      ∃ rz1 : DekkerRepr F, ry.exp - 1 ≤ rz1.exp ∧ rz1.toReal = fl (ry.toReal - w) := by
  rcases lt_abs.mp hovf with hpos | hneg
  · exact z1_exact_of_pos_overflow hb hfl rx ry hd hpos
  · obtain ⟨hz1', rz1', hrz1'_exp, hrz1'_val⟩ :=
      z1_exact_of_pos_overflow hb (isOptimalRound_neg_conj_six hfl) rx.neg ry.neg
        (by simpa using hd) (by rw [rx.toReal_neg, ry.toReal_neg]; linarith)
    dsimp only at hz1' hrz1'_val ⊢
    rw [rx.toReal_neg, ry.toReal_neg,
      show -rx.toReal + -ry.toReal = -(rx.toReal + ry.toReal) by ring, neg_neg,
      show -fl (rx.toReal + ry.toReal) - -rx.toReal =
        -(fl (rx.toReal + ry.toReal) - rx.toReal) by ring, neg_neg,
      show -ry.toReal - -fl (fl (rx.toReal + ry.toReal) - rx.toReal) =
        -(ry.toReal - fl (fl (rx.toReal + ry.toReal) - rx.toReal)) by ring, neg_neg]
      at hz1' hrz1'_val
    exact ⟨by linarith, rz1'.neg, by simpa using hrz1'_exp,
      by rw [rz1'.toReal_neg, hrz1'_val, neg_neg]⟩

private lemma exact_steps_of_z1_and_exp_lt {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl)
    (rx ry rz rz1 : DekkerRepr F) (hd : rx.exp < ry.exp) (hf : rx.exp < rz.exp)
    (hrz : rz.toReal = fl (rx.toReal + ry.toReal))
    (hz1_exact : fl (ry.toReal - fl (fl (rx.toReal + ry.toReal) - rx.toReal)) =
      ry.toReal - fl (fl (rx.toReal + ry.toReal) - rx.toReal))
    (hrz1_exp : ry.exp - 1 ≤ rz1.exp)
    (hrz1_val : rz1.toReal = fl (ry.toReal - fl (fl (rx.toReal + ry.toReal) - rx.toReal))) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal); let z1 := fl (ry.toReal - w)
    let v := fl (w - z); let z2 := fl (rx.toReal + v); let zz := fl (z1 + z2)
    z1 = ry.toReal - w ∧ v = w - z ∧ z2 = rx.toReal + v ∧
      w - z2 = z - rx.toReal ∧ zz = z1 + z2 := by
  dsimp only
  set z : ℝ := fl (rx.toReal + ry.toReal); set w : ℝ := fl (z - rx.toReal)
  set z1 : ℝ := fl (ry.toReal - w); set v : ℝ := fl (w - z); set z2 : ℝ := fl (rx.toReal + v)
  obtain ⟨hv_raw, hzz'_raw, rzz', hrzz'_exp, hrzz'_val⟩ :=
    add3op_exact_steps_and_repr hb hfl rz rx.neg (by simpa using hf.le)
  have hsum_zx : rz.toReal + rx.neg.toReal = z - rx.toReal := by
    rw [hrz, rx.toReal_neg, sub_eq_add_neg]
  rw [hsum_zx, hrz] at hv_raw hzz'_raw hrzz'_val
  have hv : v = w - z := hv_raw
  let rz2 : DekkerRepr F := rzz'.neg
  have hrz2_val : rz2.toReal = rx.toReal + v := by
    rw [DekkerRepr.toReal_neg, hrzz'_val, hzz'_raw, rx.toReal_neg]; ring
  have hz2 : z2 = rx.toReal + v :=
    hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rz2, hrz2_val⟩)
  have hw_z2 : w - z2 = z - rx.toReal := by linarith
  have hz12_eq : z1 + z2 = rx.toReal + ry.toReal - z := by linarith
  lift rz1.exp - rx.exp to ℕ using sub_nonneg.mpr (by omega) with k hk
  set mzz : ℤ := rz1.mant * (F.base : ℤ) ^ k + rz2.mant
  have hbx_pos : (0 : ℝ) < (F.base : ℝ) ^ rx.exp := zpow_pos F.base_pos rx.exp
  have hmzz_val : (mzz : ℝ) * (F.base : ℝ) ^ rx.exp = z1 + z2 := by
    have hrz2_exp : rz2.exp = rx.exp := by simpa [rz2] using hrzz'_exp
    rw [← hrz1_val, hz2, ← hrz2_val, rz1.toReal_def, rz2.toReal_def, hrz2_exp,
      show rz1.exp = (k : ℤ) + rx.exp by omega, zpow_add₀ F.base_pos.ne', zpow_natCast]
    push_cast [mzz]; ring
  have hcomp_le : |z1 + z2| ≤ |rx.toReal| := by
    rw [show z1 + z2 = -(z - (rx.toReal + ry.toReal)) by linarith, abs_neg]
    exact (hfl.abs_sub_le (rx.toReal + ry.toReal)
      (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩)).trans_eq
      (by rw [show ry.toReal - (rx.toReal + ry.toReal) = -rx.toReal by ring, abs_neg])
  have hmzz_lt : |mzz| < F.mantBound := by
    rw [← hmzz_val, abs_mul, abs_of_pos hbx_pos, rx.abs_toReal,
      mul_le_mul_iff_left₀ hbx_pos] at hcomp_le
    exact lt_of_le_of_lt (by simpa only [← Int.cast_abs, Int.cast_le] using hcomp_le) rx.abs_mant_lt
  let rzz : DekkerRepr F := ⟨mzz, rx.exp, hmzz_lt, rx.emin_le_exp, rx.exp_le_emax⟩
  have hzz : fl (z1 + z2) = z1 + z2 := hfl.eq_self
    (F.mem_dekkerSet_iff.mpr ⟨rzz, (DekkerRepr.toReal_mk ..).trans hmzz_val⟩)
  exact ⟨hz1_exact, hv, hz2, hw_z2, hzz⟩

/-- Exactness of the intermediate compensation steps in `add6op` for any binary Dekker format
(`F.base = 2`) and arbitrary inputs `x, y ∈ F.dekkerSet`. -/
theorem add6op_exact_steps {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    let z := fl (x + y); let w := fl (z - x); let z1 := fl (y - w)
    let v := fl (w - z); let z2 := fl (x + v); let zz := fl (z1 + z2)
    z1 = y - w ∧ v = w - z ∧ z2 = x + v ∧ w - z2 = z - x ∧ zz = z1 + z2 := by
  by_cases hord : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp
  · obtain ⟨rx, ry, rfl, rfl, hexp⟩ := hord
    obtain ⟨hw, hz1, _⟩ := add3op_exact_steps_and_repr hb hfl rx ry hexp
    dsimp only at hw hz1 ⊢
    set z : ℝ := fl (rx.toReal + ry.toReal); set w : ℝ := fl (z - rx.toReal)
    set z1 : ℝ := fl (ry.toReal - w)
    have hv : fl (w - z) = -rx.toReal := by
      rw [show w - z = -rx.toReal by linarith]
      exact hfl.eq_self (F.neg_mem_dekkerSet hx)
    have hz2 : fl (rx.toReal + fl (w - z)) = 0 := by
      rw [hv, add_neg_cancel]; exact hfl.eq_self F.zero_mem_dekkerSet
    have hzz : fl (z1 + fl (rx.toReal + fl (w - z))) = z1 := by
      rw [hz2, add_zero]; exact hfl.eq_self (hfl.mem _)
    exact ⟨hz1, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨rx, rfl⟩ := F.mem_dekkerSet_iff.mp hx
    have hy_norm_ex : ∃ ry : DekkerRepr F, ry.IsNormal ∧ ry.toReal = y := by
      rcases F.exists_normal_or_emin_repr hy with hnorm | ⟨ry, hry_emin, _, hry_val⟩
      · exact hnorm
      · exact False.elim (hord ⟨rx, ry, rfl, hry_val, hry_emin ▸ rx.emin_le_exp⟩)
    obtain ⟨ry, hry_norm, rfl⟩ := hy_norm_ex
    have hd : rx.exp < ry.exp := by
      by_contra hle; push Not at hle; exact hord ⟨rx, ry, rfl, rfl, hle⟩
    have hemin : F.emin < ry.exp := lt_of_le_of_lt rx.emin_le_exp hd
    rcases le_or_gt |rx.toReal + ry.toReal| F.maxVal with hovf | hovf
    · obtain ⟨rz, hrz_exp, hrz_val⟩ := exists_repr_exp_le_add_one hfl ry rx hd.le
      rw [add_comm] at hrz_val
      rcases le_or_gt rz.exp rx.exp with hcase1 | hf
      · exact exact_steps_of_flAdd_exact hfl.isFaithfulRound hx hy
          (flAdd_exact_of_exp_le_min hfl.isFaithfulRound rx ry rz hovf hrz_val
            (le_min hcase1 (le_trans hcase1 hd.le)))
      · have hhalf := abs_round_sub_le_half_zpow hfl hovf rz hrz_val
        rcases le_or_gt rz.exp ry.exp with hcase3 | hcase4
        · have hzpow_le : (F.base : ℝ) ^ rz.exp ≤ (F.base : ℝ) ^ ry.exp :=
            zpow_le_zpow_right₀ F.one_lt_base_real.le hcase3
          obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hhalf
          obtain ⟨rz1, hrz1_exp, hrz1_val, hz1_exact⟩ :=
            exists_repr_sub_round_of_abs_sub_le_half hb hfl ry hry_norm hemin
              (w_tilde := fl (rx.toReal + ry.toReal) - rx.toReal) (by linarith) (by linarith)
          exact exact_steps_of_z1_and_exp_lt hb hfl rx ry rz rz1 hd hf hrz_val hz1_exact
            hrz1_exp (hrz1_val.trans hz1_exact.symm)
        · have hez : rz.exp = ry.exp + 1 := by omega
          rcases F.one_le_prec.eq_or_lt with ht1 | ht_gt
          · obtain ⟨rz1, hrz1_exp, hrz1_val, hz1_exact⟩ :=
              exists_repr_sub_round_case4_prec_one hb ht1.symm hfl rx ry rz hd
                hemin hry_norm hrz_val hez
            rw [hrz_val] at hrz1_val hz1_exact
            exact exact_steps_of_z1_and_exp_lt hb hfl rx ry rz rz1 hd hf hrz_val hz1_exact
              hrz1_exp (hrz1_val.trans hz1_exact.symm)
          · have hstep : (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp = (F.base : ℝ) ^ ry.exp := by
              rw [hez, binary_zpow_add_one_six hb ry.exp]; ring
            rw [hstep] at hhalf
            obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hhalf
            obtain ⟨rz1, hrz1_exp, hrz1_val, hz1_exact⟩ :=
              exists_repr_sub_round_of_abs_sub_le_one hb ht_gt hfl ry hry_norm
                hemin (w_tilde := fl (rx.toReal + ry.toReal) - rx.toReal)
                (by linarith) (by linarith)
            exact exact_steps_of_z1_and_exp_lt hb hfl rx ry rz rz1 hd hf hrz_val hz1_exact
              hrz1_exp (hrz1_val.trans hz1_exact.symm)
    · obtain ⟨hz1_exact, rz1, hrz1_exp, hrz1_val⟩ :=
        z1_exact_of_overflow hb hfl rx ry hd hovf
      have hrx_lt_emax : rx.exp < F.emax := lt_of_lt_of_le hd ry.exp_le_emax
      rcases lt_abs.mp hovf with hpos | hneg
      · exact exact_steps_of_z1_and_exp_lt hb hfl rx ry (DekkerRepr.maxRepr F) rz1 hd
          (by simpa using hrx_lt_emax)
          ((DekkerRepr.toReal_maxRepr F).trans (hfl.eq_maxVal_of_le hpos.le).symm)
          hz1_exact hrz1_exp hrz1_val
      · have hneg_max : (DekkerRepr.maxRepr F).neg.toReal = fl (rx.toReal + ry.toReal) := by
          rw [DekkerRepr.toReal_neg, DekkerRepr.toReal_maxRepr,
            hfl.eq_neg_maxVal_of_le (by linarith)]
        exact exact_steps_of_z1_and_exp_lt hb hfl rx ry (DekkerRepr.maxRepr F).neg rz1 hd
          (by simpa using hrx_lt_emax) hneg_max hz1_exact hrz1_exp hrz1_val

/-- Dekker's six-operation addition error-free transformation (`z + zz = x + y`) in any binary
Dekker format (`F.base = 2`) for arbitrary inputs `x, y ∈ F.dekkerSet`. -/
theorem add6op_eft {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    (add6op fl x y).1 + (add6op fl x y).2 = x + y := by
  obtain ⟨hz1, _, _, hw_z2, hzz⟩ := add6op_exact_steps hb hfl hx hy
  rw [add6op_fst, add6op_snd]; dsimp only at hz1 hw_z2 hzz ⊢; linarith

/-- Exact rounding-error identity `(add6op fl x y).2 = x + y - fl (x + y)` in binary formats. -/
theorem add6op_snd_eq_sub {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    (add6op fl x y).2 = x + y - fl (x + y) := by
  have heft := add6op_eft hb hfl hx hy; rw [add6op_fst] at heft; linarith

/-- Pair characterization `add6op fl x y = (fl (x + y), x + y - fl (x + y))` in binary formats. -/
theorem add6op_eq_pair {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    add6op fl x y = (fl (x + y), x + y - fl (x + y)) :=
  Prod.ext (add6op_fst fl x y) (add6op_snd_eq_sub hb hfl hx hy)

/-- Specialization of `add6op_eft` to `F.roundWith intRound` for any nearest-integer rounding. -/
theorem add6op_eft_roundWith {F : DekkerFormat} {intRound : ℝ → ℤ}
    (hb : F.base = 2) (hint : IsNearestIntRound intRound) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    (add6op (F.roundWith intRound) x y).1 + (add6op (F.roundWith intRound) x y).2 = x + y :=
  add6op_eft hb (isOptimalRound_roundWith hint) hx hy

/-- Specialization of `add6op_eft` to default round-to-nearest ties-to-even (`F.rn`). -/
theorem add6op_eft_rn {F : DekkerFormat} (hb : F.base = 2) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    (add6op F.rn x y).1 + (add6op F.rn x y).2 = x + y :=
  add6op_eft hb F.isOptimalRound_rn hx hy

/-- Exact rounding-error identity `(add6op F.rn x y).2 = x + y - F.rn (x + y)` for `F.rn`. -/
theorem add6op_snd_eq_sub_rn {F : DekkerFormat} (hb : F.base = 2) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    (add6op F.rn x y).2 = x + y - F.rn (x + y) :=
  add6op_snd_eq_sub hb F.isOptimalRound_rn hx hy

/-- Pair characterization `add6op F.rn x y = (F.rn (x + y), x + y - F.rn (x + y))` for `F.rn`. -/
theorem add6op_rn_eq_pair {F : DekkerFormat} (hb : F.base = 2) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) :
    add6op F.rn x y = (F.rn (x + y), x + y - F.rn (x + y)) :=
  add6op_eq_pair hb F.isOptimalRound_rn hx hy

/-! ### Output-relative, input-relative, and perturbation bounds for `add6op` -/

/-- Output-based half-ULP and unit-roundoff bounds on `(add6op fl x y).2` without overflow. -/
theorem add6op_snd_bounds_output {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal)
    (rz : DekkerRepr F) (hrz : rz.toReal = (add6op fl x y).1) :
    |(add6op fl x y).2| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp ∧
      |(add6op fl x y).2| ≤ F.unitRoundoff * |(add6op fl x y).1| := by
  rw [add6op_snd_eq_sub hb hfl hx hy, abs_sub_comm, add6op_fst]
  exact abs_flAdd_sub_bounds_output hfl hx hy hovf rz (by simpa [add6op_fst] using hrz)

/-- Input-relative bound `|(add6op fl x y).2| ≤ F.unitRoundoff * |x + y|` without overflow. -/
theorem add6op_snd_le_unitRoundoff_mul_add {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal) :
    |(add6op fl x y).2| ≤ F.unitRoundoff * |x + y| := by
  rw [add6op_snd_eq_sub hb hfl hx hy, abs_sub_comm]
  exact abs_flAdd_sub_le_unitRoundoff_mul_input hfl hx hy hovf

/-- Simultaneous relative-perturbation representation `(z, zz) = ((1 + β) * (x + y), -β * (x + y))`
with `|β| ≤ F.unitRoundoff` for non-overflowing `add6op` in binary Dekker formats. -/
theorem exists_rel_error_add6op {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal) :
    ∃ β : ℝ, |β| ≤ F.unitRoundoff ∧
      (add6op fl x y).1 = (1 + β) * (x + y) ∧ (add6op fl x y).2 = -β * (x + y) := by
  obtain ⟨β, hβ, hf⟩ := exists_rel_error_flAdd_dekker hfl hx hy hovf
  refine ⟨β, hβ, by simpa [add6op_fst] using hf, ?_⟩
  rw [add6op_snd_eq_sub hb hfl hx hy, hf]; ring

/-! ### Concrete floating-point recursive and compensated summation algorithms -/

/-- Uncompensated recursive floating-point summation accumulating `s ← fl (s + x_i)`. -/
def recSum (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => fl (recSum fl (Fin.init x) + x (Fin.last n))

@[simp, grind =] theorem recSum_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) : recSum fl x = 0 := by rfl
@[simp, grind =] theorem recSum_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    recSum fl x = fl (recSum fl (Fin.init x) + x (Fin.last n)) := by rfl

/-- The output of `recSum fl x` belongs to `F.dekkerSet` under optimal rounding. -/
theorem recSum_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ} (hfl : IsOptimalRound F.dekkerSet fl) :
    ∀ {n : ℕ} (x : Fin n → ℝ), recSum fl x ∈ F.dekkerSet
  | 0, _ => F.zero_mem_dekkerSet
  | _ + 1, _ => hfl.mem _

/-- Kahan's recursive floating-point summation with three-operation (`add3op`) compensation. -/
def compSum3op (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, x =>
    let se := compSum3op fl (Fin.init x); let y := fl (se.2 + x (Fin.last n)); add3op fl se.1 y

@[simp, grind =] theorem compSum3op_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) :
    compSum3op fl x = (0, 0) := by rfl
@[simp, grind =] theorem compSum3op_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    compSum3op fl x = (let se := compSum3op fl (Fin.init x)
      let y := fl (se.2 + x (Fin.last n)); add3op fl se.1 y) := by rfl

/-- Both state components `(s, e)` of `compSum3op fl x` belong to `F.dekkerSet`. -/
theorem compSum3op_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      (compSum3op fl x).1 ∈ F.dekkerSet ∧ (compSum3op fl x).2 ∈ F.dekkerSet
  | 0, _ => ⟨F.zero_mem_dekkerSet, F.zero_mem_dekkerSet⟩
  | _ + 1, _ => ⟨add3op_fst_mem_dekkerSet hfl _ _, add3op_snd_mem_dekkerSet hfl _ _⟩

/-- Recursive floating-point summation with single six-operation (`add6op`) compensation. -/
def compSum6op (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, x =>
    let se := compSum6op fl (Fin.init x); let y := fl (se.2 + x (Fin.last n)); add6op fl se.1 y

@[simp, grind =] theorem compSum6op_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) :
    compSum6op fl x = (0, 0) := by rfl
@[simp, grind =] theorem compSum6op_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    compSum6op fl x = (let se := compSum6op fl (Fin.init x)
      let y := fl (se.2 + x (Fin.last n)); add6op fl se.1 y) := by rfl

/-- Both state components `(s, e)` of `compSum6op fl x` belong to `F.dekkerSet`. -/
theorem compSum6op_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      (compSum6op fl x).1 ∈ F.dekkerSet ∧ (compSum6op fl x).2 ∈ F.dekkerSet
  | 0, _ => ⟨F.zero_mem_dekkerSet, F.zero_mem_dekkerSet⟩
  | _ + 1, _ => add6op_mem_dekkerSet hfl _ _

/-- Recursive floating-point summation with double six-operation (`add6op`) compensation. -/
def compSumDouble6op (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, x =>
    let se := compSumDouble6op fl (Fin.init x); let tv := add6op fl se.1 (x (Fin.last n))
    let w := fl (se.2 + tv.2); add6op fl tv.1 w

@[simp, grind =] theorem compSumDouble6op_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) :
    compSumDouble6op fl x = (0, 0) := by rfl
@[simp, grind =] theorem compSumDouble6op_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    compSumDouble6op fl x = (let se := compSumDouble6op fl (Fin.init x)
      let tv := add6op fl se.1 (x (Fin.last n)); let w := fl (se.2 + tv.2); add6op fl tv.1 w) := by
  rfl

/-- Both state components `(s, e)` of `compSumDouble6op fl x` belong to `F.dekkerSet`. -/
theorem compSumDouble6op_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      (compSumDouble6op fl x).1 ∈ F.dekkerSet ∧ (compSumDouble6op fl x).2 ∈ F.dekkerSet
  | 0, _ => ⟨F.zero_mem_dekkerSet, F.zero_mem_dekkerSet⟩
  | _ + 1, _ => add6op_mem_dekkerSet hfl _ _

/-- Recursive floating-point summation with triple six-operation (`add6op`) compensation. -/
def compSumTriple6op (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, x =>
    let se := compSumTriple6op fl (Fin.init x); let yu := add6op fl se.2 (x (Fin.last n))
    let tv := add6op fl se.1 yu.1; let w := fl (yu.2 + tv.2); add6op fl tv.1 w

@[simp, grind =] theorem compSumTriple6op_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) :
    compSumTriple6op fl x = (0, 0) := by rfl
@[simp, grind =] theorem compSumTriple6op_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    compSumTriple6op fl x =
      (let se := compSumTriple6op fl (Fin.init x); let yu := add6op fl se.2 (x (Fin.last n))
       let tv := add6op fl se.1 yu.1; let w := fl (yu.2 + tv.2); add6op fl tv.1 w) := by rfl

/-- Both state components `(s, e)` of `compSumTriple6op fl x` belong to `F.dekkerSet`. -/
theorem compSumTriple6op_mem_dekkerSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      (compSumTriple6op fl x).1 ∈ F.dekkerSet ∧ (compSumTriple6op fl x).2 ∈ F.dekkerSet
  | 0, _ => ⟨F.zero_mem_dekkerSet, F.zero_mem_dekkerSet⟩
  | _ + 1, _ => add6op_mem_dekkerSet hfl _ _

end Papers.arxiv_2602_19452
