module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17143.AssociateDuality
public import Papers.arxiv_2609_17143.DiscreteHardy
public import Papers.arxiv_2609_17143.WeightedSums

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Lorentz–Zygmund Sequence Spaces

Formalizes Section 5 (Definition 5.2 through Proposition 5.7, `body.tex:607-895`) of Hanuš
Kameník, *On certain fine properties of sequence spaces* (`arXiv:2609.17143`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_17143.lzWeight_pos`, `Papers.arxiv_2609_17143.lzWeight_ne_top`,
  `Papers.arxiv_2609_17143.lzWeight_doubling`,
  `Papers.arxiv_2609_17143.lorentzZygmundNorm_le_mod`,
  `Papers.arxiv_2609_17143.lorentzZygmundNorm_isRearrangementInvariant`,
  `Papers.arxiv_2609_17143.modLorentzZygmundNorm_isRearrangementInvariant`:
  basic weight bounds, comparison `‖a‖_{p,q;α} ≤ ‖a‖_{(p,q;α)}`, and rearrangement invariance.
* `Papers.arxiv_2609_17143.modLorentzZygmundNorm_normLe_lorentzZygmundNorm`,
  `Papers.arxiv_2609_17143.lorentzZygmundNorm_coincides_mod`: equivalence of `ℓ^{p,q;α}` and
  `ℓ^{(p,q;α)}` for `1 < p ≤ ∞`, `1 ≤ q ≤ ∞`.
* `Papers.arxiv_2609_17143.lorentzZygmundNorm_isQuasiBanachSeqNorm`: quasi-Banach sequence norm
  axioms for `0 < p, q ≤ ∞`.
* `Papers.arxiv_2609_17143.modLorentzZygmundNorm_isBanachSeqNorm`,
  `Papers.arxiv_2609_17143.lzWeight_antitone_one`,
  `Papers.arxiv_2609_17143.lorentzZygmundNorm_one_isBanachSeqNorm`,
  `Papers.arxiv_2609_17143.lorentzZygmundNorm_coincides_banachSeqNorm`: Banach sequence space
  axioms and coincidences.
* `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_lt_top`,
  `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_top_gt`,
  `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_top_eq`,
  `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_top_lt`,
  `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_top_top_pos`,
  `Papers.arxiv_2609_17143.fundamentalSeq_lorentzZygmundNorm_top_top_nonpos`:
  asymptotic fundamental sequences across all six parameter regimes.
* `Papers.arxiv_2609_17143.lorentzZygmund_conj_embeds_associate`,
  `Papers.arxiv_2609_17143.lorentzZygmund_associate_coincides`: associate space identifications
  `(ℓ^{p,q;α})' = ℓ^{p',q';-α}`.

## Source correspondence

* Section 5 (`body.tex:628-669`): `lorentzZygmundNorm_le_mod`, Proposition 5.3
  (`modLorentzZygmundNorm_normLe_lorentzZygmundNorm`, `lorentzZygmundNorm_coincides_mod`).
* Section 5 (`body.tex:671-711`): Proposition 5.4.
* Section 5 (`body.tex:713-737`): Proposition 5.5.
* Section 5 (`body.tex:743-758`): Proposition 5.6.
* Section 5 (`body.tex:799-895`): Proposition 5.7.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Basic API for `lzWeight`, `lorentzZygmundNorm`, and `modLorentzZygmundNorm` -/

/-- Strict positivity of the Lorentz–Zygmund weight `lzWeight p q α k`. -/
theorem lzWeight_pos (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) : 0 < lzWeight p q α k := by
  rw [lzWeight_eq_powLogTerm]; exact powLogTerm_pos _ _ (Nat.succ_pos k)

/-- Finiteness (`≠ ∞`) of the Lorentz–Zygmund weight `lzWeight p q α k`. -/
theorem lzWeight_ne_top (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) : lzWeight p q α k ≠ ∞ := by
  rw [lzWeight_eq_powLogTerm]; exact powLogTerm_ne_top _ _ (k + 1)

/-- Strict upper finiteness bound `lzWeight p q α k < ∞`. -/
theorem lzWeight_lt_top (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) : lzWeight p q α k < ∞ :=
  (lzWeight_ne_top p q α k).lt_top

/-- Value of the Lorentz–Zygmund weight at index `0`: `lzWeight p q α 0 = 1`. -/
theorem lzWeight_zero (p q : ℝ≥0∞) (α : ℝ) : lzWeight p q α 0 = 1 := by
  rw [lzWeight_eq_powLogTerm]; exact powLogTerm_one _ _

/-- Power identity `(lzWeight p q α k) ^ r = powLogTerm ((p⁻¹ - q⁻¹) * r) (α * r) (k + 1)`. -/
theorem lzWeight_rpow (p q : ℝ≥0∞) (α r : ℝ) (k : ℕ) : (lzWeight p q α k) ^ r =
    powLogTerm (((p⁻¹).toReal - (q⁻¹).toReal) * r) (α * r) (k + 1) := by
  rw [lzWeight_eq_powLogTerm]; exact powLogTerm_rpow _ _ r (Nat.succ_pos k)

/-- Evaluation of `(lzWeight p q α k) ^ q.toReal` for `0 < q < ∞`. -/
theorem lzWeight_rpow_toReal {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (α : ℝ) (k : ℕ) :
    (lzWeight p q α k) ^ q.toReal =
      powLogTerm (q.toReal * (p⁻¹).toReal - 1) (q.toReal * α) (k + 1) := by
  rw [lzWeight_rpow, sub_mul, ENNReal.toReal_inv q, inv_mul_cancel₀
    (ENNReal.toReal_pos hq0 hqtop).ne', mul_comm _ q.toReal, mul_comm α q.toReal]

private lemma inv_nat_succ_eq_powLogTerm (n : ℕ) :
    (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ = powLogTerm (-1) 0 (n + 1) := by
  rw [powLogTerm_of_pos _ _ (Nat.succ_pos n), Real.rpow_neg_one, Real.rpow_zero, mul_one,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

private lemma powLogTerm_zero_zero (n : ℕ) : powLogTerm 0 0 (n + 1) = 1 := by
  rw [powLogTerm_of_pos _ _ (Nat.succ_pos n)]; simp

private lemma powLogTerm_mul₃ (l₁ l₂ l₃ t₁ t₂ t₃ : ℝ) (k : ℕ) :
    powLogTerm l₁ t₁ k * powLogTerm l₂ t₂ k * powLogTerm l₃ t₃ k =
      powLogTerm (l₁ + l₂ + l₃) (t₁ + t₂ + t₃) k := by
  rw [← powLogTerm_mul, ← powLogTerm_mul]

private lemma lzWeight_top (p : ℝ≥0∞) (α : ℝ) (k : ℕ) :
    lzWeight p ∞ α k = powLogTerm (p⁻¹).toReal α (k + 1) := by
  rw [lzWeight_eq_powLogTerm, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]

private lemma inv_succ_mul_lzWeight (p q : ℝ≥0∞) (α : ℝ) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * lzWeight p q α n =
      powLogTerm ((p⁻¹).toReal - (q⁻¹).toReal - 1) α (n + 1) := by
  rw [inv_nat_succ_eq_powLogTerm, lzWeight_eq_powLogTerm, ← powLogTerm_mul]; congr 1 <;> ring

private lemma inv_toReal_add_inv_toReal_eq_one {p p' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1) :
    (p⁻¹).toReal + (p'⁻¹).toReal = 1 := by
  rw [← ENNReal.toReal_add ((le_self_add.trans_eq hp').trans_lt ENNReal.one_lt_top).ne
    ((le_add_self.trans_eq hp').trans_lt ENNReal.one_lt_top).ne, hp', ENNReal.toReal_one]

/-- Conjugate weight cancellation `lzWeight p q α k * lzWeight p' q' (-α) k = 1`. -/
theorem lzWeight_mul_conj {p p' q q' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1) (hq' : q⁻¹ + q'⁻¹ = 1)
    (α : ℝ) (k : ℕ) : lzWeight p q α k * lzWeight p' q' (-α) k = 1 := by
  rw [lzWeight_eq_powLogTerm, lzWeight_eq_powLogTerm, ← powLogTerm_mul,
    show ((p⁻¹).toReal - (q⁻¹).toReal) + ((p'⁻¹).toReal - (q'⁻¹).toReal) = 0 by
      linarith [inv_toReal_add_inv_toReal_eq_one hp', inv_toReal_add_inv_toReal_eq_one hq'],
    add_neg_cancel, powLogTerm_zero_zero]

private lemma rpow_doubling_bound (lam : ℝ) {x m : ℝ} (hx : 0 < x) (hxm : x ≤ m)
    (hm2 : m ≤ 2 * x) :
    m ^ lam ≤ (2 : ℝ) ^ |lam| * x ^ lam ∧ x ^ lam ≤ (2 : ℝ) ^ |lam| * m ^ lam := by
  have hm0 := hx.trans_le hxm
  rcases le_or_gt 0 lam with h | h
  · rw [abs_of_nonneg h]; exact ⟨(Real.rpow_le_rpow hm0.le hm2 h).trans_eq
      (Real.mul_rpow zero_le_two hx.le), (Real.rpow_le_rpow hx.le hxm h).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hm0.le _) (Real.one_le_rpow one_le_two h))⟩
  · rw [abs_of_neg h]; exact ⟨(Real.rpow_le_rpow_of_nonpos hx hxm h.le).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx.le _)
        (Real.one_le_rpow one_le_two (neg_pos.2 h).le)),
      (show x ^ lam = (2 : ℝ) ^ (-lam) * (2 * x) ^ lam by
        rw [Real.mul_rpow zero_le_two hx.le, ← mul_assoc, ← Real.rpow_add zero_lt_two,
          neg_add_cancel, Real.rpow_zero, one_mul]).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm0 hm2 h.le) (by positivity))⟩

/-- Two-sided dyadic doubling estimate for `lzWeight p q α` at `2 * j` and `2 * j + 1`. -/
theorem lzWeight_doubling (p q : ℝ≥0∞) (α : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j : ℕ,
      lzWeight p q α (2 * j) ≤ (C : ℝ≥0∞) * lzWeight p q α j ∧
      lzWeight p q α (2 * j + 1) ≤ (C : ℝ≥0∞) * lzWeight p q α j ∧
      lzWeight p q α j ≤ (C : ℝ≥0∞) * lzWeight p q α (2 * j) ∧
      lzWeight p q α j ≤ (C : ℝ≥0∞) * lzWeight p q α (2 * j + 1) := by
  let lam := (p⁻¹).toReal - (q⁻¹).toReal; let cR : ℝ := (2 : ℝ) ^ (|lam| + |α|)
  have hcR := Real.rpow_pos_of_pos zero_lt_two (|lam| + |α|)
  let cNN : ℝ≥0 := ⟨cR, hcR.le⟩; refine ⟨cNN, hcR, fun j ↦ ?_⟩
  have hstep (m : ℕ) (hjm : j + 1 ≤ m) (hm2 : m ≤ 2 * (j + 1)) :
      lzWeight p q α (m - 1) ≤ (cNN : ℝ≥0∞) * lzWeight p q α j ∧
      lzWeight p q α j ≤ (cNN : ℝ≥0∞) * lzWeight p q α (m - 1) := by
    have hx1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hxm : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hjm
    have hm2x : (m : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hm2
    have hpow := rpow_doubling_bound lam (by linarith) hxm hm2x
    have hlpos := one_add_log_pos hx1
    have hl_le := add_le_add_right (Real.log_le_log (by linarith) hxm) 1
    have hl_2 : 1 + Real.log (m : ℝ) ≤ 2 * (1 + Real.log ((j + 1 : ℕ) : ℝ)) := by
      have := add_le_add_right (Real.log_le_log (by linarith) hm2x) 1
      rw [Real.log_mul two_ne_zero (by linarith)] at this
      linarith [Real.log_nonneg hx1, Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog := rpow_doubling_bound α hlpos hl_le hl_2
    have hmul {x y u v : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hx : x ≤ 2 ^ |lam| * u)
        (hv : y ≤ 2 ^ |α| * v) : x * y ≤ cR * (u * v) := (mul_le_mul hx hv hy
      (by positivity)).trans_eq (by dsimp only [cR]; rw [Real.rpow_add zero_lt_two]; ring)
    rw [lzWeight_apply, lzWeight_apply,
      show ((m - 1 : ℕ) : ℝ) + 1 = m by exact_mod_cast (by omega : m - 1 + 1 = m),
      show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl,
      show (cNN : ℝ≥0∞) = ENNReal.ofReal cR from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul hcR.le, ← ENNReal.ofReal_mul hcR.le]
    exact ⟨ENNReal.ofReal_le_ofReal (hmul (Real.rpow_nonneg (hlpos.le.trans hl_le) _)
        (Real.rpow_nonneg (by linarith) _) hpow.1 hlog.1),
      ENNReal.ofReal_le_ofReal (hmul (Real.rpow_nonneg hlpos.le _)
        (Real.rpow_nonneg (by linarith) _) hpow.2 hlog.2)⟩
  have h1 := hstep (2 * j + 1) (by omega) (by omega)
  have h2 := hstep (2 * j + 2) (by omega) (by omega)
  exact ⟨by simpa using h1.1, by simpa using h2.1, by simpa using h1.2, by simpa using h2.2⟩

private lemma eLpNorm_count_top (f : ℕ → ℝ≥0∞) :
    eLpNorm f ∞ Measure.count = ⨆ k : ℕ, f k := by
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]; exact eLpNormEssSup_count f

private lemma eLpNorm_count_of_lt_top {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (f : ℕ → ℝ≥0∞) :
    eLpNorm f q Measure.count = (∑' k : ℕ, f k ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop Measurable.of_discrete.aestronglyMeasurable,
    lintegral_count]; rfl

private lemma eLpNorm_count_const_mul (c q : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    eLpNorm (fun k ↦ c * f k) q Measure.count = c * eLpNorm f q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLpNorm_count_top, eLpNorm_count_top, ENNReal.mul_iSup]
  have hpos := ENNReal.toReal_pos hq0 hqtop
  rw [eLpNorm_count_of_lt_top hq0 hqtop, eLpNorm_count_of_lt_top hq0 hqtop]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpos.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

private lemma eLpNorm_count_mul_iSup_of_monotone {fSeq : ℕ → ℕ → ℝ≥0∞} {f : ℕ → ℝ≥0∞}
    (w : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (hmono : Monotone fSeq) (hsup : ∀ k, (⨆ m : ℕ, fSeq m k) = f k) :
    (⨆ m : ℕ, eLpNorm (fun k ↦ fSeq m k * w k) q Measure.count) =
      eLpNorm (fun k ↦ f k * w k) q Measure.count := by
  rw [show (fun k ↦ f k * w k) = fun k ↦ ⨆ m : ℕ, fSeq m k * w k from
    funext fun k ↦ by rw [← ENNReal.iSup_mul, hsup k]]
  exact (MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm (f := fun m k ↦ fSeq m k * w k)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall fun k _ _ hij ↦
      mul_le_mul_of_nonneg_right (hmono hij k) zero_le)).symm

private lemma nat_of_count_lt_top {E : Set ℕ} (hE : (Measure.count : Measure ℕ) E < ∞) :
    ∃ m : ℕ, (Measure.count : Measure ℕ) E = (m : ℝ≥0∞) :=
  have hfin : E.Finite := by_contra fun h ↦ lt_irrefl ∞ (Measure.count_apply_infinite h ▸ hE)
  ⟨hfin.toFinset.card, Measure.count_apply_finite E hfin⟩

/-- Supremum formula for `lorentzZygmundNorm p ∞ α a`. -/
theorem lorentzZygmundNorm_top (p : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) :
    lorentzZygmundNorm p ∞ α a = ⨆ k : ℕ, rearrSeq a k * lzWeight p ∞ α k := by
  rw [lorentzZygmundNorm_apply, eLpNorm_count_top]

/-- Series formula for `lorentzZygmundNorm p q α a` when `0 < q < ∞`. -/
theorem lorentzZygmundNorm_of_lt_top {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (α : ℝ)
    (a : MeasurableSeq) : lorentzZygmundNorm p q α a =
      (∑' k : ℕ, (rearrSeq a k * lzWeight p q α k) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [lorentzZygmundNorm_apply, eLpNorm_count_of_lt_top hq0 hqtop]

/-- Supremum formula for `modLorentzZygmundNorm p ∞ α a`. -/
theorem modLorentzZygmundNorm_top (p : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) :
    modLorentzZygmundNorm p ∞ α a = ⨆ k : ℕ, maxSeq a k * lzWeight p ∞ α k := by
  rw [modLorentzZygmundNorm_apply, eLpNorm_count_top]

/-- Series formula for `modLorentzZygmundNorm p q α a` when `0 < q < ∞`. -/
theorem modLorentzZygmundNorm_of_lt_top {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (α : ℝ)
    (a : MeasurableSeq) : modLorentzZygmundNorm p q α a =
      (∑' k : ℕ, (maxSeq a k * lzWeight p q α k) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [modLorentzZygmundNorm_apply, eLpNorm_count_of_lt_top hq0 hqtop]

/-- Pointwise dominance `lorentzZygmundNorm p q α a ≤ modLorentzZygmundNorm p q α a`. -/
theorem lorentzZygmundNorm_le_mod (p q : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) :
    lorentzZygmundNorm p q α a ≤ modLorentzZygmundNorm p q α a :=
  (lorentzZygmundNorm_apply p q α a).symm ▸ (modLorentzZygmundNorm_apply p q α a).symm ▸
    eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ by
      simpa only [eNorm_eq_self] using mul_le_mul_of_nonneg_right (rearrSeq_le_maxSeq a k) zero_le

/-- Rearrangement invariance of `lorentzZygmundNorm p q α`. -/
theorem lorentzZygmundNorm_isRearrangementInvariant (p q : ℝ≥0∞) (α : ℝ) :
    IsRearrangementInvariant (lorentzZygmundNorm p q α) :=
  isRearrangementInvariant_iff.2 fun _ _ h ↦ by
    simp only [lorentzZygmundNorm_apply, rearrSeq_eq_of_distFn_eq h]

/-- Rearrangement invariance of `modLorentzZygmundNorm p q α`. -/
theorem modLorentzZygmundNorm_isRearrangementInvariant (p q : ℝ≥0∞) (α : ℝ) :
    IsRearrangementInvariant (modLorentzZygmundNorm p q α) :=
  isRearrangementInvariant_iff.2 fun _ _ h ↦ by
    simp only [modLorentzZygmundNorm_apply, maxSeq_apply, rearrSeq_eq_of_distFn_eq h]

private lemma sum_range_powLogTerm_succ (lam tau : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, powLogTerm lam tau (k + 1) =
      ∑ k ∈ Finset.Icc 1 m, powLogTerm lam tau k := by
  rcases m with _ | m <;> [simp; exact (sum_Icc_one_succ_powLogTerm lam tau m).symm]

/-- Value of `lorentzZygmundNorm p q α (charSeq E)` on a set of finite measure `m` when
`0 < q < ∞`. -/
theorem lorentzZygmundNorm_charSeq_of_lt_top {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (α : ℝ) {E : Set ℕ} {m : ℕ} (hE : (Measure.count : Measure ℕ) E = (m : ℝ≥0∞)) :
    lorentzZygmundNorm p q α (charSeq E) =
      (∑ k ∈ Finset.Icc 1 m, powLogTerm (q.toReal * (p⁻¹).toReal - 1) (q.toReal * α) k) ^
        (1 / q.toReal) := by
  have hpos := ENNReal.toReal_pos hq0 hqtop
  rw [lorentzZygmundNorm_of_lt_top hq0 hqtop]; congr 1
  rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
    rw [rearrSeq_charSeq_eq_of_measure_eq hE k,
      ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_range.not.1 hk),
      zero_mul, ENNReal.zero_rpow_of_pos hpos], ← sum_range_powLogTerm_succ]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [rearrSeq_charSeq_eq_of_measure_eq hE k,
      ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_range.1 hk) h, one_mul,
      lzWeight_rpow_toReal hq0 hqtop]

/-- Value of `lorentzZygmundNorm p ∞ α (charSeq E)` on a set of finite measure `m`. -/
theorem lorentzZygmundNorm_charSeq_top (p : ℝ≥0∞) (α : ℝ) {E : Set ℕ} {m : ℕ}
    (hE : (Measure.count : Measure ℕ) E = (m : ℝ≥0∞)) :
    lorentzZygmundNorm p ∞ α (charSeq E) =
      ⨆ k ∈ Finset.Icc 1 m, powLogTerm (p⁻¹).toReal α k := by
  rw [lorentzZygmundNorm_top]; refine le_antisymm (iSup_le fun k ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · rw [rearrSeq_charSeq_eq_of_measure_eq hE k]; split_ifs with hk
    · exact (one_mul _).trans_le ((lzWeight_top p α k).symm ▸ le_iSup₂
        (f := fun j (_ : j ∈ Finset.Icc 1 m) ↦ powLogTerm (p⁻¹).toReal α j)
        (k + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos k, hk⟩))
    · simp
  · exact le_iSup_of_le (j - 1) (by rw [rearrSeq_charSeq_eq_of_measure_eq hE (j - 1),
      ite_eq_left_iff.2 fun h ↦ absurd (by have := Finset.mem_Icc.1 hj; omega : j - 1 < m) h,
      one_mul, lzWeight_top, show j - 1 + 1 = j by have := Finset.mem_Icc.1 hj; omega])

/-! ### Proposition 5.3: Equivalence of `‖·‖_{p,q;α}` and `‖·‖_{(p,q;α)}` -/

private lemma inv_toReal_lt_one_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) : (p⁻¹).toReal < 1 := by
  simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top (ENNReal.inv_lt_one.2 hp)

private lemma modLorentzZygmundNorm_normLe_one {p : ℝ≥0∞} (hp : 1 < p) (α : ℝ) :
    NormLe (modLorentzZygmundNorm p 1 α) (lorentzZygmundNorm p 1 α) := by
  obtain ⟨A, hA, hle⟩ := seqLe_iff.1 (seqApprox_iff.1 (powLogTerm_tsum_lt_neg_one
    (by linarith [inv_toReal_lt_one_of_one_lt hp] : (p⁻¹).toReal - 2 < -1) α)).1
  rw [normLe_iff]; refine ⟨A, hA, fun a ↦ ?_⟩
  rw [modLorentzZygmundNorm_of_lt_top one_ne_zero ENNReal.one_ne_top,
    lorentzZygmundNorm_of_lt_top one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  rw [tsum_congr fun n ↦ by rw [maxSeq_apply, mul_right_comm, inv_succ_mul_lzWeight,
      show (p⁻¹).toReal - (1⁻¹ : ℝ≥0∞).toReal - 1 = (p⁻¹).toReal - 2 by simp; ring],
    tsum_congr (f := fun k ↦ rearrSeq a k * lzWeight p 1 α k) fun _ ↦ mul_comm _ _]
  refine discrete_hardy_one (f := rearrSeq a) fun k ↦ ?_
  have h1 := hle (k + 1) (Nat.succ_pos k); rw [tsum_ge_succ_powLogTerm] at h1
  rwa [show lzWeight p 1 α k = powLogTerm ((p⁻¹).toReal - 2 + 1) α (k + 1) by
    rw [lzWeight_eq_powLogTerm]; congr 1; simp; ring]

private lemma modLorentzZygmundNorm_normLe_top {p : ℝ≥0∞} (hp : 1 < p) (α : ℝ) :
    NormLe (modLorentzZygmundNorm p ∞ α) (lorentzZygmundNorm p ∞ α) := by
  obtain ⟨C, hC, hle⟩ := seqLe_iff.1 (seqApprox_iff.1 (powLogTerm_sum_ge_neg_one
    (by linarith [inv_toReal_lt_one_of_one_lt hp] : -1 < -((p⁻¹).toReal)) (-α))).1
  rw [normLe_iff]; refine ⟨C, hC, fun a ↦ ?_⟩
  rw [modLorentzZygmundNorm_top]; refine iSup_le fun n ↦ ?_
  let M := lorentzZygmundNorm p ∞ α a
  have ha_le (k : ℕ) : rearrSeq a k ≤ M * powLogTerm (-((p⁻¹).toReal)) (-α) (k + 1) := by
    have hk := (le_iSup (fun j ↦ rearrSeq a j * lzWeight p ∞ α j) k).trans_eq
      (lorentzZygmundNorm_top p α a).symm
    exact le_of_eq_of_le (by rw [mul_assoc, lzWeight_top, ← powLogTerm_mul, add_neg_cancel,
      add_neg_cancel, powLogTerm_zero_zero, mul_one]) (mul_le_mul_of_nonneg_right hk zero_le)
  have hsum_le : (∑ k ∈ Finset.range (n + 1), rearrSeq a k) ≤
      (C : ℝ≥0∞) * M * powLogTerm (-((p⁻¹).toReal) + 1) (-α) (n + 1) := by
    refine (Finset.sum_le_sum fun k _ ↦ ha_le k).trans ?_
    rw [← Finset.mul_sum, ← sum_Icc_one_succ_powLogTerm]
    exact (mul_le_mul_of_nonneg_left (hle (n + 1) (Nat.succ_pos n)) zero_le).trans_eq (by ring)
  rw [maxSeq_apply, inv_nat_succ_eq_powLogTerm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le zero_le)
    zero_le).trans_eq ?_
  rw [lzWeight_top, mul_left_comm _ ((C : ℝ≥0∞) * M), mul_assoc ((C : ℝ≥0∞) * M),
    powLogTerm_mul₃, show -1 + (-((p⁻¹).toReal) + 1) + (p⁻¹).toReal = 0 by ring,
    show (0 : ℝ) + (-α) + α = 0 by ring, powLogTerm_zero_zero, mul_one]

/-- Dominance `modLorentzZygmundNorm p q α ≲ lorentzZygmundNorm p q α` for `1 < p ≤ ∞` and
`1 ≤ q ≤ ∞`. -/
theorem modLorentzZygmundNorm_normLe_lorentzZygmundNorm {p q : ℝ≥0∞} (hp : 1 < p) (hq : 1 ≤ q)
    (α : ℝ) : NormLe (modLorentzZygmundNorm p q α) (lorentzZygmundNorm p q α) := by
  rcases eq_or_lt_of_le hq with rfl | hq1; · exact modLorentzZygmundNorm_normLe_one hp α
  rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl | hqtop
  · exact modLorentzZygmundNorm_normLe_top hp α
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'; have hp1 := inv_toReal_lt_one_of_one_lt hp
  let qR := q.toReal; let q' := Real.conjExponent qR
  have hconj := Real.HolderConjugate.conjExponent
    (by simpa [qR] using ENNReal.toReal_strict_mono hqtop.ne hq1 : 1 < qR)
  have hqR0 := zero_lt_one.trans (Real.holderConjugate_iff.1 hconj).1
  have hq'0 := zero_lt_one.trans (Real.holderConjugate_iff.1 hconj.symm).1
  have hinv_sum : 1 / qR + 1 / q' = 1 := by simpa only [← one_div] using hconj.inv_add_inv_eq_one
  have hinv : (1 - q') * (1 / q') = -(1 / qR) := by
    rw [sub_mul, one_mul, mul_one_div, div_self hq'0.ne']; linarith
  let lamU := qR * (p⁻¹).toReal - qR - 1; let lamV := (qR * (p⁻¹).toReal - 1) * (1 - q')
  have hlamV : -1 < lamV := by
    dsimp only [lamV]; nlinarith [hconj.sub_one_mul_conj, mul_lt_of_lt_one_right hqR0 hp1,
      (Real.holderConjugate_iff.1 hconj.symm).1]
  obtain ⟨A₁, hA₁, hU_le⟩ := seqLe_iff.1 (seqApprox_iff.1 (powLogTerm_tsum_lt_neg_one
    (by linarith [mul_lt_of_lt_one_right hqR0 hp1] : lamU < -1) (qR * α))).1
  obtain ⟨A₂, hA₂, hV_le⟩ := seqLe_iff.1 (seqApprox_iff.1
    (powLogTerm_sum_ge_neg_one hlamV (qR * α * (1 - q')))).1
  let A_nn : ℝ≥0 := A₁ ^ (1 / qR) * A₂ ^ (1 / q')
  let q_nn : ℝ≥0 := ⟨qR ^ (1 / qR) * q' ^ (1 / q'), by positivity⟩
  rw [normLe_iff]; refine ⟨q_nn * A_nn, mul_pos (mul_pos (Real.rpow_pos_of_pos hqR0 _)
    (Real.rpow_pos_of_pos hq'0 _)) (mul_pos (NNReal.rpow_pos hA₁) (NNReal.rpow_pos hA₂)),
    fun a ↦ ?_⟩
  let u n := powLogTerm lamU (qR * α) (n + 1)
  let v n := powLogTerm (qR * (p⁻¹).toReal - 1) (qR * α) (n + 1)
  have hM (n : ℕ) : (∑' k : ℕ, if n ≤ k then u k else 0) ^ (1 / qR) *
      (∑ k ∈ Finset.range (n + 1), (v k) ^ (1 - q')) ^ (1 / q') ≤ (A_nn : ℝ≥0∞) := by
    have hU1 := hU_le (n + 1) (Nat.succ_pos n); rw [tsum_ge_succ_powLogTerm] at hU1
    have hU := (ENNReal.rpow_le_rpow hU1 (one_div_nonneg.2 hqR0.le)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hqR0.le),
        powLogTerm_rpow _ _ (1 / qR) (Nat.succ_pos n), show (lamU + 1) * (1 / qR) =
          (p⁻¹).toReal - 1 by dsimp only [lamU]; field_simp [hqR0.ne']; ring,
        show qR * α * (1 / qR) = α by field_simp [hqR0.ne']])
    have hV1 := hV_le (n + 1) (Nat.succ_pos n); rw [sum_Icc_one_succ_powLogTerm] at hV1
    rw [← Finset.sum_congr rfl fun k _ ↦ powLogTerm_rpow _ _ (1 - q') (Nat.succ_pos k)] at hV1
    have hV := (ENNReal.rpow_le_rpow hV1 (one_div_nonneg.2 hq'0.le)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq'0.le),
        powLogTerm_rpow _ _ (1 / q') (Nat.succ_pos n),
        show (lamV + 1) * (1 / q') = 1 - (p⁻¹).toReal by
          dsimp only [lamV]; rw [add_mul, mul_assoc, hinv]; field_simp [hqR0.ne'] at hinv_sum ⊢
          linarith,
        show qR * α * (1 - q') * (1 / q') = -α by
          rw [mul_assoc, mul_assoc, hinv]; field_simp [hqR0.ne']])
    refine (mul_le_mul' hU hV).trans_eq ?_
    rw [mul_mul_mul_comm, ← powLogTerm_mul, show (p⁻¹).toReal - 1 + (1 - (p⁻¹).toReal) = 0 by ring,
      add_neg_cancel, powLogTerm_zero_zero, mul_one,
      ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hqR0.le),
      ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hq'0.le), ← ENNReal.coe_mul]
  rw [modLorentzZygmundNorm_of_lt_top hq0 hqtop.ne, lorentzZygmundNorm_of_lt_top hq0 hqtop.ne,
    ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal (p := q_nn),
    show (∑' n : ℕ, (maxSeq a n * lzWeight p q α n) ^ qR) =
      ∑' n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), rearrSeq a k) ^ qR from tsum_congr fun n ↦ by
      rw [maxSeq_apply, mul_right_comm, inv_succ_mul_lzWeight,
        ENNReal.mul_rpow_of_nonneg _ _ hqR0.le, powLogTerm_rpow _ _ qR (Nat.succ_pos n),
        show ((p⁻¹).toReal - (q⁻¹).toReal - 1) * qR = lamU by
          dsimp only [lamU]; rw [sub_mul, sub_mul, ENNReal.toReal_inv q,
            inv_mul_cancel₀ hqR0.ne', one_mul, mul_comm _ qR]; ring, mul_comm α qR],
    show (∑' n : ℕ, (rearrSeq a n * lzWeight p q α n) ^ qR) =
      ∑' n : ℕ, v n * (rearrSeq a n) ^ qR from tsum_congr fun n ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqR0.le, lzWeight_rpow_toReal hq0 hqtop.ne, mul_comm]]
  exact discrete_hardy_muckenhoupt_of_rpow hconj (fun n ↦ ⟨powLogTerm_pos _ _ (Nat.succ_pos n),
    (powLogTerm_ne_top _ _ (n + 1)).lt_top⟩) hM (f := rearrSeq a)

/-- Coincidence `ℓ^{p,q;α} = ℓ^{(p,q;α)}` for `1 < p ≤ ∞`, `1 ≤ q ≤ ∞`, and `α : ℝ`. -/
theorem lorentzZygmundNorm_coincides_mod {p q : ℝ≥0∞} (hp : 1 < p) (hq : 1 ≤ q) (α : ℝ) :
    SeqCoincides (lorentzZygmundNorm p q α) (modLorentzZygmundNorm p q α) :=
  seqCoincides_iff.2 ⟨seqEmbedsInto_iff.2 (modLorentzZygmundNorm_normLe_lorentzZygmundNorm hp hq α),
    seqEmbedsInto_iff.2 (normLe_iff.2 ⟨1, zero_lt_one, fun a ↦ by
      simpa using lorentzZygmundNorm_le_mod p q α a⟩)⟩

/-! ### Propositions 5.4–5.5: Quasi-Banach and Banach sequence norm properties -/

/-- Definiteness of the Lorentz–Zygmund functional for `0 < q`: `‖a‖_{p,q;α} = 0 ↔ a = 0`. -/
theorem lorentzZygmundNorm_eq_zero_iff {p q : ℝ≥0∞} (hq : 0 < q) (α : ℝ) (a : MeasurableSeq) :
    lorentzZygmundNorm p q α a = 0 ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ by
    simp only [lorentzZygmundNorm_apply, rearrSeq_zero_seq, zero_mul]; exact eLpNorm_zero⟩
  rw [lorentzZygmundNorm_apply, MeasureTheory.eLpNorm_eq_zero_iff hq.ne'] at ha
  have h0 := (mul_eq_zero.1 ((by simpa [Filter.EventuallyEq, Measure.ae_count_iff] using ha :
    ∀ k : ℕ, rearrSeq a k * lzWeight p q α k = 0) 0)).resolve_right (lzWeight_pos p q α 0).ne'
  rw [rearrSeq_zero_eq_iSup] at h0
  ext n; exact (enormSeq_eq_zero_iff a n).1 (nonpos_iff_eq_zero.1 (h0 ▸ le_iSup (enormSeq a) n))

/-- Absolute homogeneity of `lorentzZygmundNorm p q α` under real scalar multiplication. -/
theorem lorentzZygmundNorm_seqSMul (p q : ℝ≥0∞) (α : ℝ) (c : ℝ) (a : MeasurableSeq) :
    lorentzZygmundNorm p q α (seqSMul c a) = ENNReal.ofReal |c| * lorentzZygmundNorm p q α a := by
  rw [lorentzZygmundNorm_apply, lorentzZygmundNorm_apply, ← eLpNorm_count_const_mul]
  congr 1; ext k; rw [rearrSeq_seqSMul, mul_assoc]

/-- Monotonicity of `lorentzZygmundNorm p q α` on nonnegative sequences. -/
theorem lorentzZygmundNorm_mono_nonneg (p q : ℝ≥0∞) (α : ℝ) {a b : MeasurableSeq}
    (ha : ∀ n, 0 ≤ a n) (hab : a ≤ b) :
    lorentzZygmundNorm p q α a ≤ lorentzZygmundNorm p q α b := by
  rw [lorentzZygmundNorm_apply, lorentzZygmundNorm_apply]
  exact eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ by
    simpa only [eNorm_eq_self] using
      mul_le_mul_of_nonneg_right (rearrSeq_mono_of_nonneg ha hab k) zero_le

private lemma lorentzZygmundNorm_charSeq_lt_top (p q : ℝ≥0∞) (α : ℝ) {E : Set ℕ}
    (hE : (Measure.count : Measure ℕ) E < ∞) : lorentzZygmundNorm p q α (charSeq E) < ∞ := by
  obtain ⟨m, hm⟩ := nat_of_count_lt_top hE
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [lorentzZygmundNorm_apply, eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact (lorentzZygmundNorm_charSeq_top p α hm).symm ▸
      (iSup₂_le fun _ hk ↦ Finset.single_le_sum (fun _ _ ↦ zero_le) hk).trans_lt
        (ENNReal.sum_lt_top.2 fun k _ ↦ (powLogTerm_ne_top _ _ k).lt_top)
  · exact (lorentzZygmundNorm_charSeq_of_lt_top hq0 hqtop α hm).symm ▸
      ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.2 fun k _ ↦ (powLogTerm_ne_top _ _ k).lt_top).ne

/-- For `0 < p, q ≤ ∞` and `α : ℝ`, `lorentzZygmundNorm p q α` is a rearrangement-invariant
quasi-Banach sequence norm (`IsQuasiBanachSeqNorm`). -/
theorem lorentzZygmundNorm_isQuasiBanachSeqNorm {p q : ℝ≥0∞} (_ : 0 < p) (hq : 0 < q) (α : ℝ) :
    IsQuasiBanachSeqNorm (lorentzZygmundNorm p q α) where
  eq_zero_iff := lorentzZygmundNorm_eq_zero_iff hq α
  map_seqSMul := lorentzZygmundNorm_seqSMul p q α
  exists_add_le := by
    obtain ⟨Cw, hCw, hdoub⟩ := lzWeight_doubling p q α
    let C : ℝ≥0 := (ENNReal.LpAddConst q).toNNReal * (2 : ℝ≥0) ^ (1 / q.toReal) * Cw
    refine ⟨C, mul_pos (mul_pos (ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero q)
      (ENNReal.LpAddConst_lt_top q).ne) (NNReal.rpow_pos zero_lt_two)) hCw, fun a b ↦ ?_⟩
    have hpt (u : MeasurableSeq) (n : ℕ) : rearrSeq u (n / 2) * lzWeight p q α n ≤
        (Cw : ℝ≥0∞) * (rearrSeq u (n / 2) * lzWeight p q α (n / 2)) := by
      rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ zero_le
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · rw [show 2 * j / 2 = j by omega]; exact (hdoub j).1
      · rw [show (2 * j + 1) / 2 = j by omega]; exact (hdoub j).2.1
    have hdil (u : MeasurableSeq) :
        eLpNorm (fun n : ℕ ↦ rearrSeq u (n / 2) * lzWeight p q α n) q Measure.count ≤
          (2 : ℝ≥0∞) ^ (1 / q.toReal) * (Cw : ℝ≥0∞) * lorentzZygmundNorm p q α u := by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · rw [eLpNorm_count_top, lorentzZygmundNorm_top, ENNReal.toReal_top, div_zero,
          ENNReal.rpow_zero, one_mul]
        exact iSup_le fun n ↦ (hpt u n).trans (mul_le_mul_of_nonneg_left
          (le_iSup (fun k ↦ rearrSeq u k * lzWeight p ∞ α k) (n / 2)) zero_le)
      · have hqpos := ENNReal.toReal_pos hq.ne' hqtop
        rw [eLpNorm_count_of_lt_top hq.ne' hqtop, lorentzZygmundNorm_of_lt_top hq.ne' hqtop]
        have hbr (f : ℕ → ℕ) (hf : ∀ j, f j / 2 = j) :
            (∑' j : ℕ, (rearrSeq u (f j / 2) * lzWeight p q α (f j)) ^ q.toReal) ≤
              (Cw : ℝ≥0∞) ^ q.toReal * ∑' j : ℕ, (rearrSeq u j * lzWeight p q α j) ^ q.toReal :=
          ENNReal.tsum_mul_left.symm ▸ tsum_le_tsum fun j ↦ by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hqpos.le]
            exact ENNReal.rpow_le_rpow (by simpa [hf j] using hpt u (f j)) hqpos.le
        refine (ENNReal.rpow_le_rpow ((tsum_even_add_odd CompleteLattice.summable
            CompleteLattice.summable).symm.trans_le ((add_le_add (hbr (2 * ·) fun j ↦ by omega)
            (hbr (fun j ↦ 2 * j + 1) fun j ↦ by omega)).trans_eq (show _ = 2 *
              (Cw : ℝ≥0∞) ^ q.toReal * ∑' j : ℕ, (rearrSeq u j * lzWeight p q α j) ^ q.toReal
              by ring))) (one_div_nonneg.2 hqpos.le)).trans_eq ?_
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hqpos.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
    rw [lorentzZygmundNorm_apply]
    refine (((eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
      simpa only [eNorm_eq_self, Pi.add_apply, ← add_mul] using
        mul_le_mul_of_nonneg_right (rearrSeq_add_le a b n) zero_le).trans
      (eLpNorm_add_le' q)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hdil a) (hdil b)) zero_le)).trans_eq ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top q).ne,
      ENNReal.coe_rpow_of_nonneg _ (div_nonneg zero_le_one ENNReal.toReal_nonneg),
      ENNReal.coe_ofNat]; ring
  map_absSeq := fun a ↦ by simp only [lorentzZygmundNorm_apply, rearrSeq_absSeq]
  mono_nonneg := fun _ _ ha hab ↦ lorentzZygmundNorm_mono_nonneg p q α ha hab
  iSup_of_monotone := fun aSeq a h0 hmono hlim ↦ by
    obtain ⟨hm, _⟩ := tendsto_rearrSeq_of_monotone h0 hmono hlim; simp_rw [lorentzZygmundNorm_apply]
    exact eLpNorm_count_mul_iSup_of_monotone (lzWeight p q α) q hm
      (iSup_rearrSeq_of_monotone h0 hmono hlim)
  charSeq_lt_top := fun _ hE ↦ lorentzZygmundNorm_charSeq_lt_top p q α hE
  sum_le_of_measure_lt_top := fun E hE ↦ sum_le_of_measure_lt_top_of_ri
    (fun c hc a ↦ by rw [lorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
    (fun _ _ ha hab ↦ lorentzZygmundNorm_mono_nonneg p q α ha hab)
    (lorentzZygmundNorm_isRearrangementInvariant p q α) (pos_iff_ne_zero.2 fun h0 ↦
      charSeq_singleton_ne_zero 0 ((lorentzZygmundNorm_eq_zero_iff hq α _).1 h0))
    (lorentzZygmundNorm_charSeq_lt_top p q α (by simp)) E hE

/-- Absolute homogeneity of `modLorentzZygmundNorm p q α` under real scalar multiplication. -/
theorem modLorentzZygmundNorm_seqSMul (p q : ℝ≥0∞) (α : ℝ) (c : ℝ) (a : MeasurableSeq) :
    modLorentzZygmundNorm p q α (seqSMul c a) =
      ENNReal.ofReal |c| * modLorentzZygmundNorm p q α a := by
  rw [modLorentzZygmundNorm_apply, modLorentzZygmundNorm_apply, ← eLpNorm_count_const_mul]
  congr 1; ext n; simp_rw [maxSeq_apply, rearrSeq_seqSMul, ← Finset.mul_sum]; ring

/-- Monotonicity of `modLorentzZygmundNorm p q α` on nonnegative sequences. -/
theorem modLorentzZygmundNorm_mono_nonneg (p q : ℝ≥0∞) (α : ℝ) {a b : MeasurableSeq}
    (ha : ∀ n, 0 ≤ a n) (hab : a ≤ b) :
    modLorentzZygmundNorm p q α a ≤ modLorentzZygmundNorm p q α b := by
  rw [modLorentzZygmundNorm_apply, modLorentzZygmundNorm_apply]
  exact eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
    simpa only [eNorm_eq_self, maxSeq_apply] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ rearrSeq_mono_of_nonneg ha hab k)
        zero_le) zero_le

private lemma eLpNorm_inv_succ_mul_lzWeight_lt_top {p q : ℝ≥0∞} (hq : 1 ≤ q) {α : ℝ}
    (hparam : 1 < p ∨ (p = 1 ∧ α < -((q⁻¹).toReal))) :
    eLpNorm (fun n ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * lzWeight p q α n) q Measure.count < ∞ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'; simp_rw [inv_succ_mul_lzWeight]
  rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl | hqtop
  · rw [eLpNorm_count_top]; simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hparam ⊢
    rcases hparam with hp1 | ⟨rfl, hα⟩
    · obtain ⟨N, _, hanti⟩ := powLogTerm_eventually_anti
        (by linarith [inv_toReal_lt_one_of_one_lt hp1] : (p⁻¹).toReal - 1 < 0) α
      refine (iSup_le fun n ↦ ?_).trans_lt ((Finset.sup_lt_iff (s := Finset.range (N + 1))
        (f := powLogTerm ((p⁻¹).toReal - 1) α) ENNReal.zero_lt_top).2 fun k _ ↦
        (powLogTerm_ne_top _ _ k).lt_top)
      rcases le_or_gt (n + 1) N with hn | hn
      exacts [Finset.le_sup (Finset.mem_range.2 (by omega)),
        (hanti le_rfl hn.le).trans (Finset.le_sup (Finset.mem_range.2 (by omega)))]
    · simp only [inv_one, ENNReal.toReal_one, sub_self]
      refine (iSup_le fun n ↦ ?_).trans_lt ENNReal.one_lt_top
      rw [powLogTerm_of_pos _ _ (Nat.succ_pos n), Real.rpow_zero, one_mul]
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
        (one_add_log_ge_one (by exact_mod_cast Nat.succ_pos n)) (by simpa using hα.le : α ≤ 0))
  · have hqpos := ENNReal.toReal_pos hq0 hqtop.ne
    rw [eLpNorm_count_of_lt_top hq0 hqtop.ne]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hqpos.le) ?_
    have hcond : q.toReal * (p⁻¹).toReal - q.toReal - 1 < -1 ∨
        (q.toReal * (p⁻¹).toReal - q.toReal - 1 = -1 ∧ q.toReal * α < -1) := by
      rcases hparam with hp1 | ⟨rfl, hα⟩
      · exact Or.inl (by linarith [mul_lt_of_lt_one_right hqpos (inv_toReal_lt_one_of_one_lt hp1)])
      · rw [ENNReal.toReal_inv] at hα
        exact Or.inr ⟨by simp, by simpa [hqpos.ne'] using mul_lt_mul_of_pos_left hα hqpos⟩
    exact (((tsum_congr fun n ↦ by
      rw [powLogTerm_rpow _ _ q.toReal (Nat.succ_pos n), sub_mul, sub_mul,
        ENNReal.toReal_inv q, inv_mul_cancel₀ hqpos.ne', one_mul, mul_comm _ q.toReal,
        mul_comm α q.toReal]; congr 1; ring).trans_le
      (le_add_self.trans_eq (tsum_eq_zero_add' CompleteLattice.summable).symm)).trans_lt
      (powLogTerm_tsum_lt_top hcond)).ne

private lemma modLorentzZygmundNorm_lt_top_of_sum_le {p q : ℝ≥0∞} (hq : 1 ≤ q) {α : ℝ}
    (hparam : 1 < p ∨ (p = 1 ∧ α < -((q⁻¹).toReal))) {a : MeasurableSeq} {M : ℝ≥0∞} (hM : M < ∞)
    (hsum : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), rearrSeq a k) ≤ M) :
    modLorentzZygmundNorm p q α a < ∞ := by
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hM (eLpNorm_inv_succ_mul_lzWeight_lt_top hq hparam))
  rw [modLorentzZygmundNorm_apply, ← eLpNorm_count_const_mul]
  exact eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
    simpa only [eNorm_eq_self, maxSeq_apply, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum n) zero_le) zero_le

private lemma sum_range_le_of_support_range {u : ℕ → ℝ≥0∞} {N : ℕ} {B : ℝ≥0∞}
    (hzero : ∀ k, N ≤ k → u k = 0) (hle : ∀ k < N, u k ≤ B) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), u k) ≤ (N : ℝ≥0∞) * B :=
  (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left (n + 1) N))).trans
    ((Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk ↦
      hzero k (not_lt.1 (Finset.mem_range.not.1 hk))).symm.trans_le
      ((Finset.sum_le_sum fun k hk ↦ hle k (Finset.mem_range.1 hk)).trans_eq (by simp)))

private lemma modLorentzZygmundNorm_charSeq_lt_top {p q : ℝ≥0∞} (hq : 1 ≤ q) {α : ℝ}
    (hparam : 1 < p ∨ (p = 1 ∧ α < -((q⁻¹).toReal))) {E : Set ℕ}
    (hE : (Measure.count : Measure ℕ) E < ∞) :
    modLorentzZygmundNorm p q α (charSeq E) < ∞ := by
  obtain ⟨m, hm⟩ := nat_of_count_lt_top hE
  exact modLorentzZygmundNorm_lt_top_of_sum_le hq hparam
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.one_lt_top)
    (sum_range_le_of_support_range (N := m) (B := 1)
      (fun k hk ↦ by rw [rearrSeq_charSeq_eq_of_measure_eq hm k,
        ite_eq_right_iff.2 fun h ↦ absurd h hk.not_gt])
      fun k hk ↦ by rw [rearrSeq_charSeq_eq_of_measure_eq hm k,
        ite_eq_left_iff.2 fun h ↦ absurd hk h])

/-- For `1 ≤ q ≤ ∞` and either `1 < p ≤ ∞` or `(p = 1 ∧ α < -(q⁻¹).toReal)`,
`modLorentzZygmundNorm p q α` is a Banach sequence norm (`IsBanachSeqNorm`). -/
theorem modLorentzZygmundNorm_isBanachSeqNorm {p q : ℝ≥0∞} (hq : 1 ≤ q) {α : ℝ}
    (hparam : 1 < p ∨ (p = 1 ∧ α < -((q⁻¹).toReal))) :
    IsBanachSeqNorm (modLorentzZygmundNorm p q α) where
  eq_zero_iff := fun a ↦ ⟨fun ha ↦ (lorentzZygmundNorm_eq_zero_iff (zero_lt_one.trans_le hq) α
      a).1 (nonpos_iff_eq_zero.1 ((lorentzZygmundNorm_le_mod p q α a).trans_eq ha)),
    fun h ↦ h ▸ by
      simp only [modLorentzZygmundNorm_apply, maxSeq_apply, rearrSeq_zero_seq,
        Finset.sum_const_zero, mul_zero, zero_mul]; exact eLpNorm_zero⟩
  map_seqSMul := modLorentzZygmundNorm_seqSMul p q α
  map_add_le := fun a b ↦ by
    rw [modLorentzZygmundNorm_apply, modLorentzZygmundNorm_apply, modLorentzZygmundNorm_apply]
    exact (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ by
      simpa only [eNorm_eq_self, Pi.add_apply, ← add_mul] using
        mul_le_mul_of_nonneg_right (maxSeq_add_le a b k) zero_le).trans (eLpNorm_add_le hq)
  map_absSeq := fun a ↦ by simp only [modLorentzZygmundNorm_apply,
    show maxSeq (absSeq a) = maxSeq a from funext fun n ↦ by simp [maxSeq_apply]]
  mono_nonneg := fun _ _ ha hab ↦ modLorentzZygmundNorm_mono_nonneg p q α ha hab
  iSup_of_monotone := fun aSeq a h0 hmono hlim ↦ by
    obtain ⟨hm, _⟩ := tendsto_rearrSeq_of_monotone h0 hmono hlim
    have hsum_sup (N : ℕ) : (⨆ m : ℕ, ∑ k ∈ Finset.range N, rearrSeq (aSeq m) k) =
        ∑ k ∈ Finset.range N, ⨆ m : ℕ, rearrSeq (aSeq m) k := by
      induction N with | zero => simp | succ N ih =>
      simp_rw [Finset.sum_range_succ, ← ih, ENNReal.iSup_add, ENNReal.add_iSup]
      exact le_antisymm (iSup_le fun m ↦ le_iSup₂_of_le m m le_rfl)
        (iSup₂_le fun m₁ m₂ ↦ le_iSup_of_le (max m₁ m₂) (add_le_add
          (Finset.sum_le_sum fun k _ ↦ hm (le_max_left _ _) k) (hm (le_max_right _ _) N)))
    simp_rw [modLorentzZygmundNorm_apply]
    exact eLpNorm_count_mul_iSup_of_monotone (lzWeight p q α) q (fun i j hij n ↦ by
      dsimp only; rw [maxSeq_apply, maxSeq_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hm hij k) zero_le)
      fun n ↦ by simp_rw [maxSeq_apply, ← ENNReal.mul_iSup, hsum_sup,
        iSup_rearrSeq_of_monotone h0 hmono hlim]
  charSeq_lt_top := fun _ hE ↦ modLorentzZygmundNorm_charSeq_lt_top hq hparam hE
  sum_le_of_measure_lt_top := fun E hE ↦ sum_le_of_measure_lt_top_of_ri
    (fun c hc a ↦ by rw [modLorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
    (fun _ _ ha hab ↦ modLorentzZygmundNorm_mono_nonneg p q α ha hab)
    (modLorentzZygmundNorm_isRearrangementInvariant p q α) (pos_iff_ne_zero.2 fun h0 ↦
      charSeq_singleton_ne_zero 0 ((lorentzZygmundNorm_eq_zero_iff (zero_lt_one.trans_le hq) α _).1
        (nonpos_iff_eq_zero.1 ((lorentzZygmundNorm_le_mod p q α _).trans_eq h0))))
    (modLorentzZygmundNorm_charSeq_lt_top hq hparam (by simp)) E hE

/-- Antitonicity of the `q = 1` Lorentz–Zygmund weight `lzWeight p 1 α` when `1 ≤ p` and
`α ≤ 0`. -/
theorem lzWeight_antitone_one {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα : α ≤ 0) :
    Antitone (lzWeight p 1 α) := fun i j hij ↦ by
  have hlam : (p⁻¹).toReal - (1⁻¹ : ℝ≥0∞).toReal ≤ 0 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.succ_pos i
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
  rw [lzWeight_apply, lzWeight_apply]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) hijR hlam)
    (Real.rpow_le_rpow_of_nonpos (one_add_log_nat_pos i)
      (add_le_add_right (Real.log_le_log (by linarith) hijR) 1) hα)
    (Real.rpow_nonneg (one_add_log_nat_pos j).le _) (Real.rpow_nonneg (by linarith) _))

private lemma abel_sum_range_ennreal (x w : ℕ → ℝ≥0∞) (hw : Antitone w) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), x k * w k =
      (∑ m ∈ Finset.range N, (w m - w (m + 1)) * ∑ k ∈ Finset.range (m + 1), x k) +
        w N * ∑ k ∈ Finset.range (N + 1), x k := by
  induction N with | zero => simp [mul_comm] | succ N ih =>
    rw [Finset.sum_range_succ (fun k ↦ x k * w k) (N + 1), ih,
      Finset.sum_range_succ (fun m ↦ (w m - w (m + 1)) * ∑ k ∈ Finset.range (m + 1), x k) N,
      Finset.sum_range_succ x (N + 1), show w N * ∑ k ∈ Finset.range (N + 1), x k =
        ((w N - w (N + 1)) + w (N + 1)) * ∑ k ∈ Finset.range (N + 1), x k by
        rw [tsub_add_cancel_of_le (hw (Nat.le_succ N))]]; ring

/-- Exact triangle inequality and Banach sequence norm property (`IsBanachSeqNorm`) for
`lorentzZygmundNorm p 1 α` when `1 ≤ p ≤ ∞` and `α ≤ 0`. -/
theorem lorentzZygmundNorm_one_isBanachSeqNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα : α ≤ 0) :
    IsBanachSeqNorm (lorentzZygmundNorm p 1 α) := by
  have hq := lorentzZygmundNorm_isQuasiBanachSeqNorm (zero_lt_one.trans_le hp) zero_lt_one α
  refine ⟨hq.eq_zero_iff, hq.map_seqSMul, fun a b ↦ ?_, hq.map_absSeq, hq.mono_nonneg,
    hq.iSup_of_monotone, hq.charSeq_lt_top, hq.sum_le_of_measure_lt_top⟩
  have hanti := lzWeight_antitone_one hp hα
  have hsum_eq (u : MeasurableSeq) : lorentzZygmundNorm p 1 α u =
      ∑' k : ℕ, rearrSeq u k * lzWeight p 1 α k := by
    rw [lorentzZygmundNorm_of_lt_top one_ne_zero ENNReal.one_ne_top]; simp
  rw [hsum_eq (a + b), hsum_eq a, hsum_eq b, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_; rcases M with _ | N; · simp
  rw [abel_sum_range_ennreal _ _ hanti N]
  refine ((add_le_add (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (sum_rearrSeq_add_le a b m) zero_le)
    (mul_le_mul_of_nonneg_left (sum_rearrSeq_add_le a b N) zero_le)).trans_eq (by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [abel_sum_range_ennreal _ _ hanti N, abel_sum_range_ennreal _ _ hanti N]; ring)).trans
    (add_le_add (sum_le_tsum (Finset.range (N + 1))) (sum_le_tsum (Finset.range (N + 1))))

/-- Whenever `(1 < p ∧ 1 ≤ q) ∨ (q = 1 ∧ 1 ≤ p ∧ α ≤ 0)`, `lorentzZygmundNorm p q α`
coincides with a rearrangement-invariant Banach sequence norm. -/
theorem lorentzZygmundNorm_coincides_banachSeqNorm {p q : ℝ≥0∞} {α : ℝ}
    (hparam : (1 < p ∧ 1 ≤ q) ∨ (q = 1 ∧ 1 ≤ p ∧ α ≤ 0)) :
    ∃ normY : MeasurableSeq → ℝ≥0∞,
      IsBanachSeqNorm normY ∧ IsRearrangementInvariant normY ∧
        SeqCoincides (lorentzZygmundNorm p q α) normY := by
  rcases hparam with ⟨hp, hq⟩ | ⟨rfl, hp, hα⟩
  · exact ⟨modLorentzZygmundNorm p q α, modLorentzZygmundNorm_isBanachSeqNorm hq (Or.inl hp),
      modLorentzZygmundNorm_isRearrangementInvariant p q α,
      lorentzZygmundNorm_coincides_mod hp hq α⟩
  · exact ⟨lorentzZygmundNorm p 1 α, lorentzZygmundNorm_one_isBanachSeqNorm hp hα,
      lorentzZygmundNorm_isRearrangementInvariant p 1 α, SeqCoincides.refl _⟩

/-! ### Proposition 5.6: Asymptotic behavior of fundamental sequences `φ_{ℓ^{p,q;α}}` -/

private lemma seqApprox_of_eq_on {u v : ℕ → ℝ≥0∞} (h : ∀ n : ℕ, 1 ≤ n → u n = v n) :
    SeqApprox u v := seqApprox_iff.2
  ⟨seqLe_iff.2 ⟨1, zero_lt_one, fun n hn ↦ by rw [ENNReal.coe_one, one_mul, h n hn]⟩,
   seqLe_iff.2 ⟨1, zero_lt_one, fun n hn ↦ by rw [ENNReal.coe_one, one_mul, h n hn]⟩⟩

private lemma seqApprox_rpow {u v : ℕ → ℝ≥0∞} (h : SeqApprox u v) {r : ℝ} (hr : 0 < r) :
    SeqApprox (fun n ↦ u n ^ r) (fun n ↦ v n ^ r) := by
  rw [seqApprox_iff, seqLe_iff, seqLe_iff] at h ⊢
  have hstep {C : ℝ≥0} {x y : ℕ → ℝ≥0∞} (hxy : ∀ n, 1 ≤ n → x n ≤ C * y n)
      (n : ℕ) (hn : 1 ≤ n) : x n ^ r ≤ (C ^ r : ℝ≥0) * y n ^ r := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.coe_rpow_of_nonneg _ hr.le]
      using ENNReal.rpow_le_rpow (hxy n hn) hr.le
  exact ⟨⟨h.1.choose ^ r, NNReal.rpow_pos h.1.choose_spec.1, hstep h.1.choose_spec.2⟩,
    ⟨h.2.choose ^ r, NNReal.rpow_pos h.2.choose_spec.1, hstep h.2.choose_spec.2⟩⟩

private lemma fundamentalSeq_lz_of_lt_top {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (α : ℝ)
    (n : ℕ) : fundamentalSeq (lorentzZygmundNorm p q α) n = (∑ k ∈ Finset.Icc 1 n,
      powLogTerm (q.toReal * (p⁻¹).toReal - 1) (q.toReal * α) k) ^ (1 / q.toReal) :=
  (fundamentalSeq_apply _ _).trans (lorentzZygmundNorm_charSeq_of_lt_top hq0 hqtop α
    (by rw [Measure.count_apply_finset, Finset.card_range]))

private lemma fundamentalSeq_lz_top (p : ℝ≥0∞) (α : ℝ) (n : ℕ) :
    fundamentalSeq (lorentzZygmundNorm p ∞ α) n = ⨆ k ∈ Finset.Icc 1 n,
      powLogTerm (p⁻¹).toReal α k :=
  (fundamentalSeq_apply _ _).trans (lorentzZygmundNorm_charSeq_top p α
    (by rw [Measure.count_apply_finset, Finset.card_range]))

private lemma fundamentalSeq_seqApprox_of_sum {p q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q < ∞)
    (α : ℝ) {u v : ℕ → ℝ≥0∞}
    (hsum : SeqApprox (fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      powLogTerm (q.toReal * (p⁻¹).toReal - 1) (q.toReal * α) k) u)
    (heq : ∀ n : ℕ, 1 ≤ n → u n ^ (1 / q.toReal) = v n) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm p q α)) v := by
  have h1 := seqApprox_rpow hsum (one_div_pos.2 (ENNReal.toReal_pos hq0.ne' hqtop.ne))
  exact (show (fun n ↦ (∑ k ∈ Finset.Icc 1 n, powLogTerm (q.toReal * (p⁻¹).toReal - 1)
    (q.toReal * α) k) ^ (1 / q.toReal)) = fundamentalSeq (lorentzZygmundNorm p q α) from
    funext fun n ↦ (fundamentalSeq_lz_of_lt_top hq0.ne' hqtop.ne α n).symm) ▸
    h1.trans (seqApprox_of_eq_on heq)

/-- Fundamental sequence asymptotics for `0 < p < ∞`, `0 < q ≤ ∞`, `α : ℝ`:
`φ_{ℓ^{p,q;α}}(n) ≈ n^{1/p} (1 + log n)^α`. -/
theorem fundamentalSeq_lorentzZygmundNorm_lt_top {p q : ℝ≥0∞} (hp0 : 0 < p) (hptop : p < ∞)
    (hq0 : 0 < q) (α : ℝ) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm p q α))
      (fun n ↦ powLogTerm (p⁻¹).toReal α n) := by
  have hp_inv_pos : 0 < (p⁻¹).toReal :=
    ENNReal.toReal_inv p ▸ inv_pos.2 (ENNReal.toReal_pos hp0.ne' hptop.ne)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · obtain ⟨n₀, hn₀, hmono⟩ := powLogTerm_eventually_mono hp_inv_pos α
    let f := powLogTerm (p⁻¹).toReal α
    let M : ℝ≥0 := (Finset.Ico 1 n₀).sup fun k ↦ (f k).toNNReal
    have hf0 : 0 < (f n₀).toNNReal :=
      ENNReal.toNNReal_pos (powLogTerm_pos _ _ hn₀).ne' (powLogTerm_ne_top _ _ n₀)
    let C : ℝ≥0 := max 1 (M / (f n₀).toNNReal)
    refine seqApprox_iff.2 ⟨seqLe_of_eventually (n₀ := n₀) (fun n hn ↦
        ⟨(fundamentalSeq_lt_top (lorentzZygmundNorm_isQuasiBanachSeqNorm hp0 hq0 α) n).ne,
          (powLogTerm_pos _ _ (Finset.mem_Ico.1 hn).1).ne'⟩)
      ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun n hn ↦ ?_⟩,
      seqLe_iff.2 ⟨1, zero_lt_one, fun n hn ↦ by
        rw [ENNReal.coe_one, one_mul, fundamentalSeq_lz_top]
        exact le_iSup₂ (f := fun k (_ : k ∈ Finset.Icc 1 n) ↦ f k) n
          (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)⟩⟩
    rw [fundamentalSeq_lz_top]; refine iSup₂_le fun k hk ↦ ?_
    rcases lt_or_ge k n₀ with hkn | hkn
    · have hle : (f k).toNNReal ≤ C * (f n₀).toNNReal := (div_le_iff₀ hf0).1
        ((div_le_div_of_nonneg_right (Finset.le_sup (Finset.mem_Ico.2 ⟨(Finset.mem_Icc.1 hk).1,
          hkn⟩)) hf0.le).trans (le_max_right 1 (M / (f n₀).toNNReal)))
      exact (ENNReal.coe_toNNReal (powLogTerm_ne_top _ _ k)).symm ▸ (ENNReal.coe_le_coe.2 hle).trans
        (by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (powLogTerm_ne_top _ _ n₀)]
            exact mul_le_mul_of_nonneg_left (hmono le_rfl hn) zero_le)
    · exact (hmono hkn (Finset.mem_Icc.1 hk).2).trans
        (le_mul_of_one_le_left zero_le (ENNReal.coe_le_coe.2 (le_max_left _ _)))
  · have hqpos := ENNReal.toReal_pos hq0.ne' hqtop
    refine fundamentalSeq_seqApprox_of_sum hq0 (lt_top_iff_ne_top.2 hqtop) α
      (powLogTerm_sum_ge_neg_one (by linarith [mul_pos hqpos hp_inv_pos]) (q.toReal * α))
      fun n hn ↦ ?_
    rw [powLogTerm_rpow _ _ (1 / q.toReal) hn, sub_add_cancel]
    congr 1 <;> field_simp [hqpos.ne']

/-- Fundamental sequence asymptotics for `p = ∞`, `0 < q < ∞`, `α > -1/q`:
`φ_{ℓ^{∞,q;α}}(n) ≈ (1 + log n)^{α + 1/q}`. -/
theorem fundamentalSeq_lorentzZygmundNorm_top_gt {q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q < ∞)
    {α : ℝ} (hα : -((q⁻¹).toReal) < α) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm ∞ q α))
      (fun n ↦ powLogTerm 0 (α + (q⁻¹).toReal) n) := by
  have hqpos := ENNReal.toReal_pos hq0.ne' hqtop.ne
  refine fundamentalSeq_seqApprox_of_sum hq0 hqtop α (by
    simp_rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_sub]
    exact powLogTerm_sum_neg_one_gt_neg_one
      (by rw [ENNReal.toReal_inv] at hα; simpa [hqpos.ne'] using mul_lt_mul_of_pos_left hα hqpos))
    fun n hn ↦ by
      rw [powLogTerm_rpow _ _ (1 / q.toReal) hn, zero_mul, ENNReal.toReal_inv]
      congr 1; field_simp [hqpos.ne']

/-- Fundamental sequence asymptotics for `p = ∞`, `0 < q < ∞`, `α = -1/q`:
`φ_{ℓ^{∞,q;α}}(n) ≈ (1 + log(1 + log n))^{-α}`. -/
theorem fundamentalSeq_lorentzZygmundNorm_top_eq {q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q < ∞)
    {α : ℝ} (hα : α = -((q⁻¹).toReal)) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm ∞ q α))
      (fun n ↦ if n = 0 then 0 else
        ENNReal.ofReal ((1 + Real.log (1 + Real.log (n : ℝ))) ^ (-α))) := by
  have hqpos := ENNReal.toReal_pos hq0.ne' hqtop.ne
  refine fundamentalSeq_seqApprox_of_sum hq0 hqtop α (by
    simp_rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_sub,
      show q.toReal * α = -1 by rw [hα, ENNReal.toReal_inv, mul_neg, mul_inv_cancel₀ hqpos.ne']]
    exact powLogTerm_sum_neg_one_neg_one) fun n hn ↦ by
      simp only [Nat.ne_of_gt hn, ↓reduceIte,
        show 1 / q.toReal = -α by rw [hα, neg_neg, ENNReal.toReal_inv, one_div],
        ENNReal.ofReal_rpow_of_pos (one_add_log_one_add_log_pos (Nat.one_le_cast.2 hn))]

/-- Fundamental sequence asymptotics for `p = ∞`, `0 < q < ∞`, `α < -1/q`:
`φ_{ℓ^{∞,q;α}}(n) ≈ 1`. -/
theorem fundamentalSeq_lorentzZygmundNorm_top_lt {q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q < ∞)
    {α : ℝ} (hα : α < -((q⁻¹).toReal)) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm ∞ q α)) (fun _ ↦ 1) := by
  have hqpos := ENNReal.toReal_pos hq0.ne' hqtop.ne
  have htsum := powLogTerm_tsum_lt_top (Or.inr ⟨rfl, by
    rw [ENNReal.toReal_inv] at hα; simpa [hqpos.ne'] using mul_lt_mul_of_pos_left hα hqpos⟩)
  let S : ℝ≥0∞ := (∑' k : ℕ, powLogTerm (-1) (q.toReal * α) k) ^ (1 / q.toReal)
  have hS_pos : 0 < S := ENNReal.rpow_pos (lt_of_lt_of_le (powLogTerm_pos _ _ le_rfl)
    (le_tsum (powLogTerm (-1) (q.toReal * α)) 1)) htsum.ne
  lift S to ℝ≥0 using (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hqpos.le) htsum.ne).ne
    with C hC
  rw [seqApprox_iff, seqLe_iff, seqLe_iff]
  simp_rw [fundamentalSeq_lz_of_lt_top hq0.ne' hqtop.ne, ENNReal.inv_top, ENNReal.toReal_zero,
    mul_zero, zero_sub]
  exact ⟨⟨C, ENNReal.coe_pos.1 (hC ▸ hS_pos), fun n _ ↦ by
      rw [mul_one, hC]
      exact ENNReal.rpow_le_rpow (sum_le_tsum (Finset.Icc 1 n)) (one_div_nonneg.2 hqpos.le)⟩,
    ⟨1, zero_lt_one, fun n hn ↦ by simpa using ENNReal.rpow_le_rpow ((powLogTerm_one (-1)
      (q.toReal * α)).symm.trans_le (Finset.single_le_sum (f := powLogTerm (-1) (q.toReal * α))
      (fun _ _ ↦ zero_le) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))) (one_div_nonneg.2 hqpos.le)⟩⟩

/-- Fundamental sequence asymptotics for `p = q = ∞` and `α > 0`:
`φ_{ℓ^{∞,∞;α}}(n) ≈ (1 + log n)^α`. -/
theorem fundamentalSeq_lorentzZygmundNorm_top_top_pos {α : ℝ} (hα : 0 < α) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm ∞ ∞ α)) (fun n ↦ powLogTerm 0 α n) :=
  seqApprox_of_eq_on fun n hn ↦ by
    rw [fundamentalSeq_lz_top, ENNReal.inv_top, ENNReal.toReal_zero]
    refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (le_iSup₂
      (f := fun k (_ : k ∈ Finset.Icc 1 n) ↦ powLogTerm 0 α k) n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩))
    have hk_mem := Finset.mem_Icc.1 hk
    rw [powLogTerm_of_pos _ _ hk_mem.1, powLogTerm_of_pos _ _ hn, Real.rpow_zero, one_mul,
      Real.rpow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (one_add_log_pos
      (Nat.one_le_cast.2 hk_mem.1)).le (add_le_add_right (Real.log_le_log
      (Nat.cast_pos.2 hk_mem.1) (Nat.cast_le.2 hk_mem.2)) 1) hα.le)

/-- Fundamental sequence asymptotics for `p = q = ∞` and `α ≤ 0`:
`φ_{ℓ^{∞,∞;α}}(n) ≈ 1`. -/
theorem fundamentalSeq_lorentzZygmundNorm_top_top_nonpos {α : ℝ} (hα : α ≤ 0) :
    SeqApprox (fundamentalSeq (lorentzZygmundNorm ∞ ∞ α)) (fun _ ↦ 1) :=
  seqApprox_of_eq_on fun n hn ↦ by
    rw [fundamentalSeq_lz_top, ENNReal.inv_top, ENNReal.toReal_zero]
    refine le_antisymm (iSup₂_le fun k hk ↦ ?_) ((powLogTerm_one 0 α).symm ▸ le_iSup₂
      (f := fun k (_ : k ∈ Finset.Icc 1 n) ↦ powLogTerm 0 α k) 1 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))
    rw [powLogTerm_of_pos _ _ (Finset.mem_Icc.1 hk).1, Real.rpow_zero, one_mul]
    exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
      (one_add_log_ge_one (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1)) hα)

/-! ### Proposition 5.7: Associate spaces of Lorentz–Zygmund spaces -/

private lemma gt_one_of_inv_add_inv_lt_top {p p' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1) (hp_lt : p < ∞) :
    1 < p' :=
  lt_of_le_of_ne (ENNReal.inv_le_one.1 (le_add_self.trans_eq hp')) fun h ↦ hp_lt.ne
    (ENNReal.inv_eq_zero.1 ((ENNReal.add_left_inj ENNReal.one_ne_top).1
      ((by rwa [← h, inv_one] at hp' : p⁻¹ + 1 = 1).trans (zero_add 1).symm)))

private lemma holder_of_inv_add_inv_lt {q q' : ℝ≥0∞} (hq' : q⁻¹ + q'⁻¹ = 1) (hq1 : 1 < q)
    (hqtop : q < ∞) : 1 < q' ∧ q' < ∞ ∧ q.toReal.HolderConjugate q'.toReal := by
  refine ⟨gt_one_of_inv_add_inv_lt_top hq' hqtop, lt_top_iff_ne_top.2 fun h ↦
      hq1.ne' (ENNReal.inv_eq_one.1 (by simpa [h] using hq')),
    Real.holderConjugate_iff.2 ⟨by simpa using ENNReal.toReal_strict_mono hqtop.ne hq1, by
      rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv]; exact inv_toReal_add_inv_toReal_eq_one hq'⟩⟩

private lemma exists_injOn_range_le_enorm {a : MeasurableSeq} (t : ℕ → ℝ≥0∞)
    (ht : ∀ i : ℕ, t i < rearrSeq a i ∨ (t i = 0 ∧ rearrSeq a i = 0)) (m : ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f (Finset.range m) ∧ ∀ i < m, t i ≤ enormSeq a (f i) := by
  induction m with
  | zero => exact ⟨id, by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨f, hf_inj, hf_le⟩ := ih
    obtain ⟨n, hnS, hn_le⟩ : ∃ n ∉ (Finset.range m).image f, t m ≤ enormSeq a n := by
      rcases ht m with hlt | ⟨ht0, _⟩
      · rw [rearrSeq_eq_iSup_finset] at hlt
        obtain ⟨F, hlt'⟩ := lt_iSup_iff.1 hlt; obtain ⟨_, hFlt⟩ := lt_iSup_iff.1 hlt'
        obtain ⟨n, hnF, hnS⟩ := Finset.not_subset.1
          (show ¬ F ⊆ (Finset.range m).image f from fun h ↦ by
            have := (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq
              (Finset.card_range m)); omega)
        exact ⟨n, hnS, hFlt.le.trans (iInf₂_le n hnF)⟩
      · obtain ⟨n, hnS⟩ := Infinite.exists_notMem_finset ((Finset.range m).image f)
        exact ⟨n, hnS, ht0 ▸ zero_le⟩
    refine ⟨fun i ↦ if i = m then n else f i, fun i hi j hj hij ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Finset.coe_range, mem_Iio] at hi hj hij; split_ifs at hij with him hjm
      exacts [him.trans hjm.symm,
        absurd (hij ▸ Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))) hnS,
        absurd (hij.symm ▸ Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))) hnS,
        hf_inj (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) hij]
    · dsimp only; split_ifs with him; exacts [him ▸ hn_le, hf_le i (by omega)]

private def aTruncLZ (a : MeasurableSeq) (N : ℕ) : MeasurableSeq :=
  fun k ↦ if k < N then min (rearrMeasSeq a k) (N : EReal) else 0

private lemma aTruncLZ_nonneg (a : MeasurableSeq) (N k : ℕ) : 0 ≤ aTruncLZ a N k := by
  dsimp only [aTruncLZ]; split_ifs
  exacts [le_min (rearrMeasSeq_nonneg a k) (EReal.coe_nonneg.2 (Nat.cast_nonneg N)), le_rfl]

private lemma aTruncLZ_mono (a : MeasurableSeq) : Monotone (aTruncLZ a) := fun N M hNM k ↦ by
  dsimp only [aTruncLZ]; split_ifs with hN hM hM
  exacts [min_le_min_left _ (Nat.cast_le.2 hNM), absurd (hN.trans_le hNM) hM,
    le_min (rearrMeasSeq_nonneg a k) (EReal.coe_nonneg.2 (Nat.cast_nonneg M)), le_rfl]

private lemma enormSeq_aTruncLZ_le_nat (a : MeasurableSeq) (N k : ℕ) :
    enormSeq (aTruncLZ a N) k ≤ N := by
  rw [enormSeq_eq_toENNReal (aTruncLZ_nonneg a N k),
    show (N : ℝ≥0∞) = ((N : ℝ≥0) : EReal).toENNReal from EReal.toENNReal_coe.symm]
  refine EReal.toENNReal_le_toENNReal (by
    dsimp only [aTruncLZ]; push_cast; split_ifs
    exacts [min_le_right _ _, EReal.coe_nonneg.2 (Nat.cast_nonneg (α := ℝ) N)])

private lemma aTruncLZ_tendsto (a : MeasurableSeq) (k : ℕ) :
    Tendsto (fun N ↦ aTruncLZ a N k) atTop (𝓝 (rearrMeasSeq a k)) := by
  suffices (⨆ N : ℕ, aTruncLZ a N k) = rearrMeasSeq a k from
    this ▸ tendsto_atTop_iSup fun i j hij ↦ aTruncLZ_mono a hij k
  have hcoe (r : ℝ) (hr : (r : EReal) ≤ rearrMeasSeq a k) :
      (r : EReal) ≤ ⨆ N : ℕ, aTruncLZ a N k := by
    let N := max (k + 1) ⌈r⌉₊
    have hrN : (r : EReal) ≤ N := by
      exact_mod_cast (Nat.le_ceil r).trans (Nat.cast_le.2 (le_max_right _ _))
    refine (le_min hr hrN).trans (le_trans ?_ (le_iSup _ N))
    simp [aTruncLZ, show k < N by omega]
  refine le_antisymm (iSup_le fun N ↦ by
    dsimp only [aTruncLZ]; split_ifs; exacts [min_le_left _ _, rearrMeasSeq_nonneg a k]) ?_
  cases h : rearrMeasSeq a k with
  | bot => exact absurd (h ▸ rearrMeasSeq_nonneg a k) (by simp)
  | coe r => exact hcoe r (h ▸ le_rfl)
  | top => cases hx : ⨆ N : ℕ, aTruncLZ a N k with
    | bot => exact absurd (hx ▸ (aTruncLZ_nonneg a 0 k).trans
        (le_iSup (fun N ↦ aTruncLZ a N k) 0)) (by simp)
    | top => rfl
    | coe r =>
      exact absurd (EReal.coe_le_coe_iff.1 (hx ▸ hcoe (r + 1) (h ▸ le_top))) (by linarith)

private lemma aTruncLZ_rearrSeq (a : MeasurableSeq) (N k : ℕ) :
    rearrSeq (aTruncLZ a N) k = enormSeq (aTruncLZ a N) k := by
  rw [enormSeq_eq_toENNReal (aTruncLZ_nonneg a N k), ← rearrSeq_of_antitone
    (aTruncLZ_nonneg a N) (fun i j hij ↦ by
      dsimp only [aTruncLZ]; split_ifs with hj hi hi
      exacts [min_le_min_right _ (antitone_rearrMeasSeq a hij), absurd (hij.trans_lt hj) hi,
        le_min (rearrMeasSeq_nonneg a i) (EReal.coe_nonneg.2 (Nat.cast_nonneg N)), le_rfl]) k,
    EReal.toENNReal_coe]

private lemma sum_range_aTruncLZ_le (a : MeasurableSeq) (N n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), rearrSeq (aTruncLZ a N) k) ≤ (N * N : ℝ≥0∞) :=
  sum_range_le_of_support_range (N := N) (B := N)
    (fun k hk ↦ by rw [aTruncLZ_rearrSeq, enormSeq_apply]; simp [aTruncLZ, not_lt.2 hk])
    (fun k _ ↦ (aTruncLZ_rearrSeq a N k).symm ▸ enormSeq_aTruncLZ_le_nat a N k) n

private lemma associateNorm_aTruncLZ_le {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hri : IsRearrangementInvariant normX)
    (a : MeasurableSeq) (N : ℕ) :
    associateNorm normX (aTruncLZ a N) ≤ associateNorm normX a := by
  rw [associateNorm_apply, associateNorm_apply]
  refine iSup₂_le fun g hg ↦ ENNReal.le_of_forall_lt_one_mul_le fun c hc1 ↦ ?_
  lift c to ℝ≥0 using (hc1.trans ENNReal.one_lt_top).ne with δ hδ
  have hle_r (i : ℕ) : enormSeq (aTruncLZ a N) i ≤ rearrSeq a i := by
    rw [enormSeq_eq_toENNReal (aTruncLZ_nonneg a N i), ← enormSeq_rearrMeasSeq a,
      enormSeq_eq_toENNReal (rearrMeasSeq_nonneg a i)]
    exact EReal.toENNReal_le_toENNReal (by
      dsimp only [aTruncLZ]; split_ifs; exacts [min_le_left _ _, rearrMeasSeq_nonneg a i])
  have ht (i : ℕ) : (δ : ℝ≥0∞) * enormSeq (aTruncLZ a N) i < rearrSeq a i ∨
      ((δ : ℝ≥0∞) * enormSeq (aTruncLZ a N) i = 0 ∧ rearrSeq a i = 0) := by
    rcases eq_or_ne (rearrSeq a i) 0 with h0 | hpos
    · exact Or.inr ⟨by rw [nonpos_iff_eq_zero.1 ((hle_r i).trans_eq h0), mul_zero], h0⟩
    · rcases eq_or_ne (enormSeq (aTruncLZ a N) i) 0 with h0 | hbpos
      · exact Or.inl (by rw [h0, mul_zero]; exact pos_iff_ne_zero.2 hpos)
      · exact Or.inl ((mul_comm _ _).trans_lt ((ENNReal.mul_lt_mul_right hbpos
          ((enormSeq_aTruncLZ_le_nat a N i).trans_lt (ENNReal.natCast_lt_top N)).ne hc1).trans_le
          (by rw [mul_one]; exact hle_r i)))
  obtain ⟨f, hf_inj, hf_le⟩ := exists_injOn_range_le_enorm
    (fun i ↦ (δ : ℝ≥0∞) * enormSeq (aTruncLZ a N) i) ht N
  let g' : MeasurableSeq := fun n ↦
    if h : ∃ i ∈ Finset.range N, f i = n then ((enormSeq g h.choose : ℝ≥0∞) : EReal) else 0
  have hg'_enorm (i : ℕ) (hi : i ∈ Finset.range N) : enormSeq g' (f i) = enormSeq g i := by
    have hex : ∃ j ∈ Finset.range N, f j = f i := ⟨i, hi, rfl⟩
    dsimp only [g']; rw [enormSeq_apply, dite_eq_left hex, ereal_abs_coe_ennreal,
      hf_inj (Finset.mem_coe.2 hex.choose_spec.1) (Finset.mem_coe.2 hi) hex.choose_spec.2]
  let gN : MeasurableSeq := fun k ↦ if k < N then absSeq g k else 0
  have hdist : distFn g' = distFn gN := by
    ext lam; rw [distFn_apply, distFn_apply]
    let F := (Finset.range N).filter fun i ↦ (lam : ℝ≥0∞) < enormSeq g i
    rw [show {n : ℕ | (lam : ℝ≥0∞) < enormSeq g' n} = (F.image f : Set ℕ) by
        ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range, F]
        refine ⟨fun hn ↦ ?_, fun ⟨i, ⟨hi, hlt⟩, heq⟩ ↦
          heq ▸ (hg'_enorm i (Finset.mem_range.2 hi)).symm ▸ hlt⟩
        rcases em (∃ i ∈ Finset.range N, f i = n) with ⟨i, hi, rfl⟩ | hex
        · exact ⟨i, ⟨Finset.mem_range.1 hi, (hg'_enorm i hi) ▸ hn⟩, rfl⟩
        · dsimp only [g'] at hn; rw [enormSeq_apply, dite_eq_right hex] at hn; simp at hn,
      show {k : ℕ | (lam : ℝ≥0∞) < enormSeq gN k} = (F : Set ℕ) by
        ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, F]
        by_cases hk : k < N <;> simp [gN, hk, enormSeq_apply, absSeq_apply, ereal_abs_coe_ennreal],
      Measure.count_apply_finset, Measure.count_apply_finset,
      Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have hg'_norm : normX g' ≤ 1 := ((isRearrangementInvariant_iff.1 hri) hdist).trans_le
    ((hX.mono_nonneg (fun k ↦ by dsimp only [gN]; split_ifs; exacts [absSeq_nonneg g k, le_rfl])
      fun k ↦ by dsimp only [gN]; split_ifs; exacts [le_rfl, absSeq_nonneg g k]).trans
      ((hX.map_absSeq g).symm.trans_le hg))
  calc (δ : ℝ≥0∞) * ∑' i : ℕ, enormSeq (aTruncLZ a N) i * enormSeq g i
      = ∑ i ∈ Finset.range N, ((δ : ℝ≥0∞) * enormSeq (aTruncLZ a N) i) * enormSeq g i := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          simp [enormSeq_apply, aTruncLZ, Finset.mem_range.not.1 hk], Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ n ∈ (Finset.range N).image f, enormSeq a n * enormSeq g' n := by
        rw [Finset.sum_image fun _ hi _ hj ↦ hf_inj hi hj]
        exact Finset.sum_le_sum fun i hi ↦ (hg'_enorm i hi) ▸
          mul_le_mul_of_nonneg_right (hf_le i (Finset.mem_range.1 hi)) zero_le
    _ ≤ _ := (sum_le_tsum _).trans (le_iSup₂_of_le g' hg'_norm le_rfl)

private lemma associateNorm_rearrMeasSeq_le {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hri : IsRearrangementInvariant normX)
    (a : MeasurableSeq) : associateNorm normX (rearrMeasSeq a) ≤ associateNorm normX a :=
  (associateNorm_iSup_of_monotone normX (aTruncLZ_nonneg a 0) (aTruncLZ_mono a)
    (aTruncLZ_tendsto a)).symm ▸ iSup_le fun N ↦ associateNorm_aTruncLZ_le hX hri a N

private lemma tsum_mul_le_eLpNorm_count_mul {q q' : ℝ≥0∞} (hq' : q⁻¹ + q'⁻¹ = 1)
    (f g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k * g k) ≤ eLpNorm f q' Measure.count * eLpNorm g q Measure.count := by
  rcases eq_or_ne q 1 with rfl | hq1
  · obtain rfl : q' = ∞ := by simpa using hq'
    rw [eLpNorm_count_top, eLpNorm_count_of_lt_top one_ne_zero ENNReal.one_ne_top]
    simpa [← ENNReal.tsum_mul_left] using
      tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_right (le_iSup f k) zero_le
  rcases eq_or_ne q ∞ with rfl | hqtop
  · obtain rfl : q' = 1 := by simpa using hq'
    rw [eLpNorm_count_of_lt_top one_ne_zero ENNReal.one_ne_top, eLpNorm_count_top]
    simpa [← ENNReal.tsum_mul_right] using
      tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (le_iSup g k) zero_le
  have hq_gt : 1 < q := lt_of_le_of_ne (ENNReal.inv_le_one.1 (le_self_add.trans_eq hq')) hq1.symm
  obtain ⟨hq'_gt, hq'_lt, hconj⟩ := holder_of_inv_add_inv_lt hq' hq_gt hqtop.lt_top
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj.symm (f := f) (g := g)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp_rw [lintegral_count] at hh
  rwa [eLpNorm_count_of_lt_top (zero_lt_one.trans hq'_gt).ne' hq'_lt.ne,
    eLpNorm_count_of_lt_top (zero_lt_one.trans hq_gt).ne' hqtop]

/-- Continuous embedding `ℓ^{p',q';-α} ↪ (ℓ^{p,q;α})'` for conjugate exponents
`1 ≤ p, p', q, q' ≤ ∞` and `α : ℝ`. -/
theorem lorentzZygmund_conj_embeds_associate {p p' q q' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1)
    (hq' : q⁻¹ + q'⁻¹ = 1) (α : ℝ) :
    SeqEmbedsInto (lorentzZygmundNorm p' q' (-α))
      (associateNorm (lorentzZygmundNorm p q α)) := by
  rw [seqEmbedsInto_iff, normLe_iff]; refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
  rw [ENNReal.coe_one, one_mul, associateNorm_apply]; refine iSup₂_le fun b hb ↦ ?_
  calc (∑' k : ℕ, enormSeq a k * enormSeq b k)
      ≤ ∑' k : ℕ, rearrSeq a k * rearrSeq b k := tsum_abs_mul_le_tsum_rearrSeq_mul a b
    _ = ∑' k : ℕ, (rearrSeq a k * lzWeight p' q' (-α) k) * (rearrSeq b k * lzWeight p q α k) :=
        tsum_congr fun k ↦ by
          rw [← mul_mul_mul_comm, mul_comm (lzWeight p' q' (-α) k), lzWeight_mul_conj hp' hq' α k,
            mul_one]
    _ ≤ lorentzZygmundNorm p' q' (-α) a := (by
        simpa only [lorentzZygmundNorm_apply] using tsum_mul_le_eLpNorm_count_mul hq'
          (fun k ↦ rearrSeq a k * lzWeight p' q' (-α) k) (fun k ↦ rearrSeq b k * lzWeight p q α k)
        : _ ≤ lorentzZygmundNorm p' q' (-α) a * lorentzZygmundNorm p q α b).trans
        ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq (mul_one _))

private lemma mul_rpow_sub_one {x : ℝ≥0∞} {r : ℝ} (hx0 : x ≠ 0) (hxtop : x ≠ ∞) :
    x * x ^ (r - 1) = x ^ r := by
  conv_lhs => arg 1; rw [← ENNReal.rpow_one x]
  rw [← ENNReal.rpow_add 1 (r - 1) hx0 hxtop, add_sub_cancel]

private lemma tsum_sum_range_mul (f c : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), f k) * c n) =
      ∑' k : ℕ, f k * ∑' n : ℕ, if k ≤ n then c n else 0 := by
  have h1 (n : ℕ) : (∑ k ∈ Finset.range (n + 1), f k) * c n =
      ∑' k : ℕ, if k ≤ n then f k * c n else 0 := by
    rw [Finset.sum_mul, tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      ite_eq_right_iff.2 fun h ↦ absurd (Finset.mem_range.2 (by omega)) hk]
    exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.2 fun h ↦
      absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) h).symm
  simp_rw [h1]; rw [tsum_comm]; exact tsum_congr fun k ↦ by rw [← ENNReal.tsum_mul_left]; simp

private lemma lorentzZygmund_associate_embeds_i {p p' q q' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1)
    (hq' : q⁻¹ + q'⁻¹ = 1) (hp_lt : p < ∞) (hq_gt : 1 < q) (hq_lt : q < ∞) (α : ℝ) :
    SeqEmbedsInto (associateNorm (lorentzZygmundNorm p q α))
      (lorentzZygmundNorm p' q' (-α)) := by
  have hp_pos := zero_lt_one.trans_le (ENNReal.inv_le_one.1 (le_self_add.trans_eq hp'))
  obtain ⟨hq'_gt, hq'_lt, hconj⟩ := holder_of_inv_add_inv_lt hq' hq_gt hq_lt
  have hq0 := zero_lt_one.trans hq_gt; have hq'_pos := zero_lt_one.trans hq'_gt
  let qR : ℝ := q.toReal; let q'R : ℝ := q'.toReal
  have hqR1 : 1 < qR := by simpa [qR] using ENNReal.toReal_strict_mono hq_lt.ne hq_gt
  have hq'R1 : 1 < q'R := by simpa [q'R] using ENNReal.toReal_strict_mono hq'_lt.ne hq'_gt
  have hqR0 := zero_lt_one.trans hqR1; have hq'R0 := zero_lt_one.trans hq'R1
  have hp_inv_pos : 0 < (p⁻¹).toReal :=
    ENNReal.toReal_inv p ▸ inv_pos.2 (ENNReal.toReal_pos hp_pos.ne' hp_lt.ne)
  have hmul_qq' : qR + q'R = qR * q'R := by
    have h := hconj.inv_add_inv_eq_one
    dsimp only [qR, q'R] at hqR0 hq'R0 ⊢; field_simp [hqR0.ne', hq'R0.ne'] at h; linarith
  have hexp1 : qR * (p⁻¹).toReal * qR + (qR * (p⁻¹).toReal - 1) * (1 - qR) +
      (q'R * (p'⁻¹).toReal - 1 + -1) * qR = q'R * (p'⁻¹).toReal - 1 := by
    rw [show (p'⁻¹).toReal = 1 - (p⁻¹).toReal by linarith [inv_toReal_add_inv_toReal_eq_one hp']]
    linear_combination ((p⁻¹).toReal - 1) * hmul_qq'
  have hexp2 : qR * α * qR + qR * α * (1 - qR) + (-q'R * α) * qR = -q'R * α := by
    linear_combination α * hmul_qq'
  obtain ⟨C₁, hC₁, hsum_le⟩ := seqLe_iff.1 (seqApprox_iff.1 (powLogTerm_sum_ge_neg_one
    (by linarith [mul_pos hqR0 hp_inv_pos] : -1 < qR * (p⁻¹).toReal - 1) (qR * α))).1
  let q_nn : ℝ≥0 := ⟨qR, hqR0.le⟩; let C : ℝ≥0 := q_nn * C₁
  rw [seqEmbedsInto_iff, normLe_iff]; refine ⟨C, mul_pos hqR0 hC₁, fun a ↦ ?_⟩
  rw [(isRearrangementInvariant_iff.1 (lorentzZygmundNorm_isRearrangementInvariant p' q' (-α)))
    (distFn_rearrMeasSeq a).symm, ← (lorentzZygmundNorm_isQuasiBanachSeqNorm
      (lt_of_lt_of_le zero_lt_one (ENNReal.inv_le_one.1 (le_add_self.trans_eq hp'))) hq'_pos
      (-α)).iSup_of_monotone (aTruncLZ_nonneg a 0) (aTruncLZ_mono a) (aTruncLZ_tendsto a)]
  refine iSup_le fun N ↦ ?_
  let bN := aTruncLZ a N; let M := modLorentzZygmundNorm p' q' (-α) bN
  have hM_lt : M < ∞ := modLorentzZygmundNorm_lt_top_of_sum_le hq'_gt.le (Or.inl
    (gt_one_of_inv_add_inv_lt_top hp' hp_lt)) (ENNReal.mul_lt_top (by simp) (by simp))
    (sum_range_aTruncLZ_le a N)
  rcases eq_or_ne M 0 with hM0 | hMpos
  · exact (lorentzZygmundNorm_le_mod p' q' (-α) bN).trans (by change M ≤ _; rw [hM0]; exact zero_le)
  let u := maxSeq bN
  let varrho n := u n ^ (q'R - 1) * powLogTerm (q'R * (p'⁻¹).toReal - 1) (-q'R * α) (n + 1)
  let bTerm k := varrho k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  let g n := ∑' k : ℕ, if n ≤ k then bTerm k else 0
  let gMeas : MeasurableSeq := fun n ↦ (g n : EReal)
  have hg_rearr (n : ℕ) : rearrSeq gMeas n = g n := by
    simpa [gMeas] using congrArg EReal.toENNReal (rearrSeq_of_antitone
      (fun _ ↦ EReal.coe_ennreal_nonneg _) (fun i j hij ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2
        (tsum_le_tsum fun k ↦ by split_ifs <;> first | exact le_rfl | exact zero_le | omega)) n)
  have hMq' : (∑' n : ℕ, u n ^ q'R * powLogTerm (q'R * (p'⁻¹).toReal - 1) (-q'R * α) (n + 1)) =
      M ^ q'R := by
    dsimp only [M, u]; rw [modLorentzZygmundNorm_of_lt_top hq'_pos.ne' hq'_lt.ne,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq'R0.ne', ENNReal.rpow_one]
    exact tsum_congr fun n ↦ by rw [ENNReal.mul_rpow_of_nonneg _ _ hq'R0.le,
      lzWeight_rpow_toReal hq'_pos.ne' hq'_lt.ne, mul_neg, neg_mul]
  have hM_pow : M ^ q'R = ∑' k : ℕ, rearrSeq bN k * g k := by
    have hMq : M ^ q'R = ∑' n : ℕ, u n * varrho n := hMq'.symm.trans (tsum_congr fun n ↦ by
      rcases eq_or_ne (u n) 0 with hu0 | hu_pos
      · simp [hu0, varrho, ENNReal.zero_rpow_of_pos hq'R0]
      · have hu_lt : u n < ∞ := by
          dsimp only [u]; rw [maxSeq_apply]
          exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity))
            ((sum_range_aTruncLZ_le a N n).trans_lt (ENNReal.mul_lt_top (by simp) (by simp)))
        dsimp only [varrho]; rw [← mul_assoc, mul_rpow_sub_one hu_pos hu_lt.ne])
    rw [hMq, tsum_congr fun n ↦ show u n * varrho n = (∑ k ∈ Finset.range (n + 1),
        rearrSeq bN k) * bTerm n by dsimp only [u, bTerm]; rw [maxSeq_apply]; ring,
      tsum_sum_range_mul]
  have hholder_assoc : M ^ q'R ≤
      associateNorm (lorentzZygmundNorm p q α) bN * lorentzZygmundNorm p q α gMeas :=
    (hM_pow.trans (tsum_congr fun k ↦ by
      rw [aTruncLZ_rearrSeq a N k, enormSeq_apply (a := gMeas), ereal_abs_coe_ennreal])).trans_le
      (tsum_enorm_mul_le_associateNorm_mul_norm (lorentzZygmundNorm_eq_zero_iff hq0 α)
        (fun c hc _ ↦ by rw [lorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
        (fun _ ↦ lorentzZygmundNorm_charSeq_lt_top p q α (by simp)) bN gMeas)
  have hg_norm : lorentzZygmundNorm p q α gMeas ≤ (C : ℝ≥0∞) * M ^ (q'R - 1) := by
    let uw n := (lzWeight p q α n) ^ qR
    have hpow : (lorentzZygmundNorm p q α gMeas) ^ qR ≤
        ENNReal.ofReal (qR ^ qR) * ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), uw k) ^ qR *
          (uw n) ^ (1 - qR) * (bTerm n) ^ qR := by
      rw [lorentzZygmundNorm_of_lt_top hq0.ne' hq_lt.ne, ← ENNReal.rpow_mul,
        one_div_mul_cancel hqR0.ne', ENNReal.rpow_one, tsum_congr fun n ↦ by
          rw [hg_rearr n, ENNReal.mul_rpow_of_nonneg _ _ hqR0.le, mul_comm]]
      exact discrete_dual_hardy_partial hqR1.le fun n ↦ ⟨ENNReal.rpow_pos (lzWeight_pos p q α n)
        (lzWeight_ne_top p q α n), ENNReal.rpow_lt_top_of_nonneg hqR0.le (lzWeight_ne_top p q α n)⟩
    have hterm_le (n : ℕ) :
        (∑ k ∈ Finset.range (n + 1), uw k) ^ qR * (uw n) ^ (1 - qR) * (bTerm n) ^ qR ≤
          (C₁ : ℝ≥0∞) ^ qR *
            ((u n) ^ q'R * powLogTerm (q'R * (p'⁻¹).toReal - 1) (-q'R * α) (n + 1)) := by
      have h1 := (ENNReal.rpow_le_rpow (by
        have h := hsum_le (n + 1) (Nat.succ_pos n); rw [sum_Icc_one_succ_powLogTerm] at h
        simp_rw [uw, qR, lzWeight_rpow_toReal hq0.ne' hq_lt.ne]; rwa [sub_add_cancel] at h :
        ∑ k ∈ Finset.range (n + 1), uw k ≤
          (C₁ : ℝ≥0∞) * powLogTerm (qR * (p⁻¹).toReal) (qR * α) (n + 1)) hqR0.le).trans_eq (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR0.le, powLogTerm_rpow _ _ qR (Nat.succ_pos n)])
      have h2 : (uw n) ^ (1 - qR) = powLogTerm ((qR * (p⁻¹).toReal - 1) * (1 - qR))
          ((qR * α) * (1 - qR)) (n + 1) := by
        rw [show uw n = lzWeight p q α n ^ qR from rfl, lzWeight_rpow_toReal hq0.ne' hq_lt.ne,
          powLogTerm_rpow _ _ (1 - qR) (Nat.succ_pos n)]
      have h3 : (bTerm n) ^ qR = u n ^ q'R * powLogTerm ((q'R * (p'⁻¹).toReal - 1 + -1) * qR)
          ((-q'R * α) * qR) (n + 1) := by
        dsimp only [bTerm, varrho]
        rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hqR0.le, ← ENNReal.rpow_mul,
          hconj.symm.sub_one_mul_conj, inv_nat_succ_eq_powLogTerm, ← powLogTerm_mul,
          powLogTerm_rpow _ _ qR (Nat.succ_pos n), add_zero]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 zero_le)
        zero_le).trans_eq (by rw [h2, h3, mul_assoc ((C₁ : ℝ≥0∞) ^ qR),
          mul_assoc ((C₁ : ℝ≥0∞) ^ qR), mul_left_comm _ (u n ^ q'R), powLogTerm_mul₃,
          hexp1, hexp2])
    have hbound := ENNReal.rpow_le_rpow (hpow.trans ((mul_le_mul_of_nonneg_left
      (tsum_le_tsum hterm_le) zero_le).trans_eq (by rw [ENNReal.tsum_mul_left, hMq'])))
      (one_div_nonneg.2 hqR0.le)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hqR0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hqR0.ne', ENNReal.rpow_one] at hbound
    rwa [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hqR0.le,
      mul_one_div_cancel hqR0.ne', Real.rpow_one, show q'R * (1 / qR) = q'R - 1 by
        rw [mul_one_div]; exact hconj.symm.div_conj_eq_sub_one, ← mul_assoc, ← show (C : ℝ≥0∞) =
        ENNReal.ofReal qR * (C₁ : ℝ≥0∞) by
        dsimp only [C]; rw [ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal (p := q_nn)]; rfl]
      at hbound
  have hM_le : M ≤ (C : ℝ≥0∞) * associateNorm (lorentzZygmundNorm p q α) bN :=
    (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hMpos) hM_lt.ne).ne'
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hq'R1.le) hM_lt.ne).ne).1
      ((mul_rpow_sub_one hMpos hM_lt.ne).trans_le ((hholder_assoc.trans
        (mul_le_mul_of_nonneg_left hg_norm zero_le)).trans_eq
          (by rw [mul_left_comm, ← mul_assoc])))
  exact (lorentzZygmundNorm_le_mod p' q' (-α) bN).trans (hM_le.trans (mul_le_mul_of_nonneg_left
    (associateNorm_aTruncLZ_le (lorentzZygmundNorm_isQuasiBanachSeqNorm hp_pos hq0 α)
      (lorentzZygmundNorm_isRearrangementInvariant p q α) a N) zero_le))

private lemma lorentzZygmund_associate_embeds_ii {p p' q' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1)
    (hq' : (1 : ℝ≥0∞)⁻¹ + q'⁻¹ = 1) (hp_lt : p < ∞) {α : ℝ} (hα : α ≤ 0) :
    SeqEmbedsInto (associateNorm (lorentzZygmundNorm p 1 α))
      (lorentzZygmundNorm p' q' (-α)) := by
  obtain rfl : q' = ∞ := by simpa using hq'
  have hp_ge1 : 1 ≤ p := ENNReal.inv_le_one.1 (le_self_add.trans_eq hp')
  have hX := lorentzZygmundNorm_one_isBanachSeqNorm hp_ge1 hα
  obtain ⟨C, hC, hphi⟩ := seqLe_iff.1 (seqApprox_iff.1 (fundamentalSeq_lorentzZygmundNorm_lt_top
    (lt_of_lt_of_le zero_lt_one hp_ge1) hp_lt zero_lt_one α)).1
  rw [seqEmbedsInto_iff, normLe_iff]; refine ⟨C, hC, fun a ↦ ?_⟩
  rw [lorentzZygmundNorm_top]; refine iSup_le fun k ↦ ?_
  let AN := associateNorm (lorentzZygmundNorm p 1 α) a
  have hrearr_sum : (∑ j ∈ Finset.range (k + 1), rearrSeq a j) ≤
      fundamentalSeq (lorentzZygmundNorm p 1 α) (k + 1) * AN := by
    have hholder := tsum_enorm_mul_le_norm_mul_associateNorm hX.eq_zero_iff
      (fun c hc _ ↦ by rw [hX.map_seqSMul, abs_of_nonneg hc])
      (fun m ↦ hX.charSeq_lt_top {m} (by simp)) (charSeq (Finset.range (k + 1) : Set ℕ))
      (rearrMeasSeq a)
    rw [← fundamentalSeq_apply (lorentzZygmundNorm p 1 α), (tsum_eq_sum fun j hj ↦ by
      rw [enormSeq_charSeq, Set.indicator_of_notMem (Finset.mem_coe.not.2 hj), zero_mul]).trans
      (Finset.sum_congr rfl fun j hj ↦ by rw [enormSeq_charSeq,
        Set.indicator_of_mem (Finset.mem_coe.2 hj), Pi.one_apply, one_mul,
        enormSeq_rearrMeasSeq])] at hholder
    exact hholder.trans (mul_le_mul_of_nonneg_left (associateNorm_rearrMeasSeq_le
      hX.isQuasiBanachSeqNorm (lorentzZygmundNorm_isRearrangementInvariant p 1 α) a) zero_le)
  have hmax : maxSeq a k ≤ powLogTerm (-1) 0 (k + 1) *
      ((C : ℝ≥0∞) * powLogTerm (p⁻¹).toReal α (k + 1) * AN) :=
    (maxSeq_apply a k).symm ▸ inv_nat_succ_eq_powLogTerm k ▸ mul_le_mul_of_nonneg_left
      (hrearr_sum.trans (mul_le_mul_of_nonneg_right (hphi (k + 1) (Nat.succ_pos k)) zero_le))
      zero_le
  refine (mul_le_mul_of_nonneg_right ((rearrSeq_le_maxSeq a k).trans hmax) zero_le).trans_eq ?_
  rw [lzWeight_top, show powLogTerm (-1) 0 (k + 1) * ((C : ℝ≥0∞) * powLogTerm (p⁻¹).toReal α
        (k + 1) * AN) * powLogTerm (p'⁻¹).toReal (-α) (k + 1) = (C : ℝ≥0∞) * AN * (powLogTerm (-1)
        0 (k + 1) * powLogTerm (p⁻¹).toReal α (k + 1) * powLogTerm (p'⁻¹).toReal (-α) (k + 1)) by
        ring, powLogTerm_mul₃,
    show -1 + (p⁻¹).toReal + (p'⁻¹).toReal = 0 by linarith [inv_toReal_add_inv_toReal_eq_one hp'],
    show (0 : ℝ) + α + (-α) = 0 by ring, powLogTerm_zero_zero, mul_one]

/-- Identification of the associate space `(ℓ^{p,q;α})' = ℓ^{p',q';-α}` for conjugate exponents
in the three classical parameter regimes. -/
theorem lorentzZygmund_associate_coincides {p p' q q' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1)
    (hq' : q⁻¹ + q'⁻¹ = 1) {α : ℝ}
    (hparam : (1 ≤ p ∧ p < ∞ ∧ 1 < q ∧ q < ∞) ∨
      (1 ≤ p ∧ p < ∞ ∧ q = 1 ∧ α ≤ 0) ∨ (1 < p ∧ q = ∞ ∧ 0 ≤ α)) :
    SeqCoincides (associateNorm (lorentzZygmundNorm p q α)) (lorentzZygmundNorm p' q' (-α)) := by
  rw [seqCoincides_iff]; refine ⟨?_, lorentzZygmund_conj_embeds_associate hp' hq' α⟩
  rcases hparam with ⟨_, hp_lt, hq_gt, hq_lt⟩ | ⟨_, hp_lt, rfl, hα⟩ | ⟨hp_gt, rfl, hα⟩
  · exact lorentzZygmund_associate_embeds_i hp' hq' hp_lt hq_gt hq_lt α
  · exact lorentzZygmund_associate_embeds_ii hp' hq' hp_lt hα
  · obtain rfl : q' = 1 := by simpa using hq'
    let hp'' := add_comm p⁻¹ p'⁻¹ ▸ hp'; let hq'' := add_comm (∞⁻¹ : ℝ≥0∞) (1 : ℝ≥0∞)⁻¹ ▸ hq'
    have hassoc := (show SeqCoincides (associateNorm (lorentzZygmundNorm p' 1 (-α)))
        (lorentzZygmundNorm p ∞ α) from by
      simpa only [neg_neg] using seqCoincides_iff.2 ⟨lorentzZygmund_associate_embeds_ii hp'' hq''
        (lt_top_iff_ne_top.2 fun h ↦ hp_gt.ne' (ENNReal.inv_eq_one.1 (by simpa [h] using hp')))
        (neg_nonpos.2 hα), lorentzZygmund_conj_embeds_associate hp'' hq'' (-α)⟩).associate
      (fun c hc _ ↦ by rw [associateNorm_seqSMul, abs_of_nonneg hc])
      (fun c hc _ ↦ by rw [lorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
    rw [associateNorm_associateNorm_eq_fun (lorentzZygmundNorm_one_isBanachSeqNorm
      (ENNReal.inv_le_one.1 (le_add_self.trans_eq hp')) (neg_nonpos.2 hα))] at hassoc
    exact (seqCoincides_iff.1 hassoc.symm).1

end Papers.arxiv_2609_17143
