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

public import Papers.arxiv_2609_17143.OrliczEstimates
public import Papers.arxiv_2609_17143.YoungExamples

import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Count

/-!
# Characterization of the Intersection of Orlicz and Lorentz–Zygmund Sequence Spaces

Formalizes the main theorem (Theorem 6.5,
`body.tex:1076-1177`) of Hanuš Kameník, *On certain fine properties of sequence spaces*
(`arXiv:2609.17143`), characterizing all parameters `(p, q, α)` and Young functions `A` for which
`ℓ^{p,q;α} = ℓ^A`, together with concrete joint non-vacuity witnesses for all four admissible
regimes and a concrete negative separation example, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.IsLZOrliczIntersectionParam`: exact four-branch parameter and Young
  function characterization predicate for `ℓ^{p,q;α} = ℓ^A`.
* `Papers.arxiv_2609_17143.lorentzZygmund_coincides_orlicz_of_param`: sufficiency direction of
  Theorem 6.5 across all four regimes (using diagonal membership equivalence, associate-space
  duality for negative logarithmic exponents, exponential Orlicz equivalence, and `ℓ^∞` collapse).
* `Papers.arxiv_2609_17143.isLZOrliczIntersectionParam_of_coincides`: necessity direction of
  Theorem 6.5 (using fundamental-sequence quasi-concavity, Lorentz–Zygmund separation, and the
  iterated-logarithm test sequence at the critical regime `p = ∞, q < ∞, α = -1/q`).
* `Papers.arxiv_2609_17143.lorentzZygmund_coincides_orlicz_iff`: Theorem 6.5
  (`SeqCoincides (lorentzZygmundNorm p q α) (seqLuxemburgNorm A) ↔
    IsLZOrliczIntersectionParam p q α A`).
* Concrete joint non-vacuity witnesses for all four regimes (`(2, 2, 1)`, `(1, 1, -1)`,
  `(∞, ∞, 1)`, `(∞, 2, -1)`) and the negative separation example `(2, 1, 0)`.

## Source correspondence

* Section 6 (`body.tex:1076-1177`): Theorem 6.5.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Intersection parameter characterization predicate -/

/-- Exact characterization predicate for when the Lorentz–Zygmund sequence space `ℓ^{p,q;α}`
coincides with the Orlicz sequence space `ℓ^A`:
1. `1 < p < ∞`, `q = p`, `α ∈ ℝ`, and `A(t) ~ t^p (1 - log t)^{α p}`;
2. `p = q = 1`, `α ≤ 0`, and `A(t) ~ t (1 - log t)^α`;
3. `p = q = ∞`, `0 < α`, and `A(t) ~ exp(-t^{-1/α})`;
4. `IsTopLZParam p q α` (`p = ∞, q < ∞, α < -1/q` or `p = q = ∞, α ≤ 0`) and `A ~ 0`. -/
def IsLZOrliczIntersectionParam (p q : ℝ≥0∞) (α : ℝ) (A : ℝ≥0 → ℝ≥0∞) : Prop :=
  (1 < p ∧ p < ∞ ∧ q = p ∧ NearZeroSim A (zygmundProfile p.toReal α)) ∨
  (p = 1 ∧ q = 1 ∧ α ≤ 0 ∧ NearZeroSim A (zygmundProfile 1 α)) ∨
  (p = ∞ ∧ q = ∞ ∧ 0 < α ∧ NearZeroSim A (expZygmundProfile α)) ∨
  (IsTopLZParam p q α ∧ NearZeroSim A 0)

/-- Definitional unfolding of `IsLZOrliczIntersectionParam`. -/
theorem isLZOrliczIntersectionParam_def (p q : ℝ≥0∞) (α : ℝ) (A : ℝ≥0 → ℝ≥0∞) :
    IsLZOrliczIntersectionParam p q α A =
      ((1 < p ∧ p < ∞ ∧ q = p ∧ NearZeroSim A (zygmundProfile p.toReal α)) ∨
       (p = 1 ∧ q = 1 ∧ α ≤ 0 ∧ NearZeroSim A (zygmundProfile 1 α)) ∨
       (p = ∞ ∧ q = ∞ ∧ 0 < α ∧ NearZeroSim A (expZygmundProfile α)) ∨
       (IsTopLZParam p q α ∧ NearZeroSim A 0)) := (rfl)

/-- Simplification equivalence for `IsLZOrliczIntersectionParam`. -/
@[simp, grind =]
theorem isLZOrliczIntersectionParam_iff {p q : ℝ≥0∞} {α : ℝ} {A : ℝ≥0 → ℝ≥0∞} :
    IsLZOrliczIntersectionParam p q α A ↔
      (1 < p ∧ p < ∞ ∧ q = p ∧ NearZeroSim A (zygmundProfile p.toReal α)) ∨
      (p = 1 ∧ q = 1 ∧ α ≤ 0 ∧ NearZeroSim A (zygmundProfile 1 α)) ∨
      (p = ∞ ∧ q = ∞ ∧ 0 < α ∧ NearZeroSim A (expZygmundProfile α)) ∨
      (IsTopLZParam p q α ∧ NearZeroSim A 0) := Iff.rfl

/-! ### Private auxiliary lemmas for sufficiency and necessity -/

private lemma tsum_succ_eq' {f : ℕ → ℝ≥0∞} (hf : f 0 = 0) : (∑' n, f (n + 1)) = ∑' n, f n := by
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable, hf, zero_add]

private lemma coincides_top_top_of_pos {α : ℝ} (hα : 0 < α) {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (expZygmundProfile α)) :
    SeqCoincides (lorentzZygmundNorm ∞ ∞ α) (seqLuxemburgNorm A) :=
  (seqCoincides_iff_forall_lt_top_iff
    (lorentzZygmundNorm_isQuasiBanachSeqNorm ENNReal.zero_lt_top ENNReal.zero_lt_top α)
    (seqLuxemburgNorm_isBanachSeqNorm hA).isQuasiBanachSeqNorm).2
    (lorentzZygmund_top_top_lt_top_iff_orlicz hα hA hsim)

private lemma coincides_diag_of_nonneg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p < ∞) {α : ℝ}
    (hα : 0 ≤ α) {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hsim : NearZeroSim A (zygmundProfile p.toReal α)) :
    SeqCoincides (lorentzZygmundNorm p p α) (seqLuxemburgNorm A) :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  (seqCoincides_iff_forall_lt_top_iff
    (lorentzZygmundNorm_isQuasiBanachSeqNorm hp0 hp0 α)
    (seqLuxemburgNorm_isBanachSeqNorm hA).isQuasiBanachSeqNorm).2
    (lorentzZygmund_diag_lt_top_iff_orlicz hp1 hptop hα hA hsim)

private lemma coincides_diag_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞) {α : ℝ}
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hsim : NearZeroSim A (zygmundProfile p.toReal α)) :
    SeqCoincides (lorentzZygmundNorm p p α) (seqLuxemburgNorm A) := by
  by_cases hα : 0 ≤ α
  · exact coincides_diag_of_nonneg hp1.le hptop hα hA hsim
  · push Not at hα
    have hpr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop.ne hp1
    have hsub : 0 < p.toReal - 1 := sub_pos.2 hpr1
    let pr' : ℝ := p.toReal / (p.toReal - 1)
    have hpr'1 : 1 < pr' := (one_lt_div hsub).2 (by linarith)
    have hpr'_pos : 0 < pr' := zero_lt_one.trans hpr'1
    have hconj : p.toReal.HolderConjugate pr' :=
      Real.holderConjugate_iff.2 ⟨hpr1, by dsimp only [pr']; field_simp; ring⟩
    let p' : ℝ≥0∞ := ENNReal.ofReal pr'
    have hp'_toReal : p'.toReal = pr' := ENNReal.toReal_ofReal hpr'_pos.le
    have hp'1 : 1 < p' := by
      simpa [p'] using (ENNReal.ofReal_lt_ofReal_iff hpr'_pos).2 hpr'1
    have hp'top : p' < ∞ := ENNReal.ofReal_lt_top
    have hp'p : p'⁻¹ + p⁻¹ = 1 := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hp'0 : p' ≠ 0 := (zero_lt_one.trans hp'1).ne'
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hp'0),
        ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hp0),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.toReal_inv, ENNReal.toReal_inv, hp'_toReal]
      have hsum : pr'⁻¹ + p.toReal⁻¹ = 1 := by
        simpa [one_div, add_comm] using hconj.inv_add_inv_eq_one
      rw [hsum, ENNReal.ofReal_one]
    have hsim' : NearZeroSim (youngComplement A) (zygmundProfile p'.toReal (-α)) := by
      rw [hp'_toReal]; exact youngComplement_zygmundProfile_of_one_lt hconj hA hsim
    have hco' : SeqCoincides (lorentzZygmundNorm p' p' (-α))
        (seqLuxemburgNorm (youngComplement A)) :=
      coincides_diag_of_nonneg hp'1.le hp'top (neg_nonneg.2 hα.le) hA.youngComplement hsim'
    have hassoc := hco'.associate
      (fun c hc a ↦ by rw [lorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
      (fun c hc a ↦ by
        rw [(seqLuxemburgNorm_isBanachSeqNorm hA.youngComplement).map_seqSMul, abs_of_nonneg hc])
    have hlz : SeqCoincides (associateNorm (lorentzZygmundNorm p' p' (-α)))
        (lorentzZygmundNorm p p α) := by
      simpa [neg_neg] using lorentzZygmund_associate_coincides (p := p') (p' := p) (q := p')
        (q' := p) (α := -α) hp'p hp'p (Or.inl ⟨hp'1.le, hp'top, hp'1, hp'top⟩)
    exact hlz.symm.trans
      (hassoc.trans (seqLuxemburgNorm_youngComplement_associateNorm_coincides hA))

private lemma coincides_one_one_of_nonpos {α : ℝ} (hα : α ≤ 0) {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 α)) :
    SeqCoincides (lorentzZygmundNorm 1 1 α) (seqLuxemburgNorm A) := by
  rcases eq_or_lt_of_le hα with rfl | hα_neg
  · exact coincides_diag_of_nonneg le_rfl ENNReal.one_lt_top le_rfl hA (by simpa using hsim)
  · have hsim' : NearZeroSim (youngComplement A) (expZygmundProfile (-α)) :=
      youngComplement_zygmundProfile_of_eq_one_neg hα_neg hA hsim
    have hco' : SeqCoincides (lorentzZygmundNorm ∞ ∞ (-α))
        (seqLuxemburgNorm (youngComplement A)) :=
      coincides_top_top_of_pos (neg_pos.2 hα_neg) hA.youngComplement hsim'
    have hassoc := hco'.associate
      (fun c hc a ↦ by rw [lorentzZygmundNorm_seqSMul, abs_of_nonneg hc])
      (fun c hc a ↦ by
        rw [(seqLuxemburgNorm_isBanachSeqNorm hA.youngComplement).map_seqSMul, abs_of_nonneg hc])
    have hlz : SeqCoincides (associateNorm (lorentzZygmundNorm ∞ ∞ (-α)))
        (lorentzZygmundNorm 1 1 α) := by
      simpa [neg_neg] using lorentzZygmund_associate_coincides (p := ∞) (p' := 1) (q := ∞)
        (q' := 1) (α := -α) (by simp) (by simp)
        (Or.inr (Or.inr ⟨ENNReal.one_lt_top, rfl, neg_nonneg.2 hα_neg.le⟩))
    exact hlz.symm.trans
      (hassoc.trans (seqLuxemburgNorm_youngComplement_associateNorm_coincides hA))

private lemma tendsto_pow_mul_one_add_log_atTop' {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * (1 + Real.log x) ^ b) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos ha)).const_mul_atTop
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-|b|)))
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (isLittleO_log_rpow_rpow_atTop |b| (half_pos ha)).bound zero_lt_one] with x hx hb
  have hx1 := (Real.one_le_exp zero_le_one).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  have hpow : (2 : ℝ) ^ (-|b|) * x ^ (-(a / 2)) ≤ (1 + Real.log x) ^ b := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_add_log_ge_one hx1) (neg_abs_le _))
    rw [Real.rpow_neg zero_le_two, Real.rpow_neg hx0.le, ← mul_inv, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (one_add_log_pos hx1) _) ((Real.rpow_le_rpow
      (one_add_log_pos hx1).le (by linarith) (abs_nonneg _)).trans ((Real.mul_rpow (by norm_num)
      (by linarith)).trans_le (mul_le_mul_of_nonneg_left hb (by positivity))))
  exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le a)).trans_eq'
    (by rw [mul_left_comm, ← Real.rpow_add hx0]; ring_nf)

private lemma false_of_fundamentalSeq_powLogTerm {B : ℝ≥0 → ℝ≥0∞} (hB : IsYoungFunction B)
    {a α : ℝ} (hgt : 1 < a ∨ (a = 1 ∧ 0 < α))
    (hφ : SeqApprox (fundamentalSeq (seqLuxemburgNorm B)) (fun n ↦ powLogTerm a α n)) : False := by
  obtain ⟨C, _, hC⟩ := seqLe_iff.1 (seqApprox_iff.1 hφ).2
  have hφ1_lt : fundamentalSeq (seqLuxemburgNorm B) 1 < ∞ :=
    fundamentalSeq_lt_top (seqLuxemburgNorm_isBanachSeqNorm hB).isQuasiBanachSeqNorm 1
  have hM_lt : (C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) 1 < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hφ1_lt
  let M : ℝ := ((C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) 1).toReal
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (a - 1) * (1 + Real.log (n : ℝ)) ^ α ≤ M := by
    intro n hn
    have hqc := fundamentalSeq_quasiConcave (seqLuxemburgNorm_isBanachSeqNorm hB)
      (seqLuxemburgNorm_isRearrangementInvariant hB) hn
    simp only [Nat.cast_one, one_mul] at hqc
    have h1 : powLogTerm a α n ≤ ((C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) 1) * n := by
      calc powLogTerm a α n
          ≤ (C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) n := hC n hn
        _ ≤ (C : ℝ≥0∞) * ((n : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) 1) :=
            mul_le_mul_of_nonneg_left hqc zero_le
        _ = ((C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm B) 1) * (n : ℝ≥0∞) := by ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlog_pos : 0 < 1 + Real.log (n : ℝ) := one_add_log_pos (Nat.one_le_cast.2 hn)
    have h1r : (n : ℝ) ^ a * (1 + Real.log (n : ℝ)) ^ α ≤ M * (n : ℝ) := by
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hM_lt.ne (ENNReal.natCast_ne_top n)) h1
      rw [powLogTerm_of_pos a α hn,
        ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hn_pos.le a)
          (Real.rpow_nonneg hlog_pos.le α)),
        ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
      exact h2
    have hdiv : (n : ℝ) ^ a * (1 + Real.log (n : ℝ)) ^ α / (n : ℝ) ≤ M :=
      (div_le_iff₀ hn_pos).2 h1r
    refine le_trans (le_of_eq ?_) hdiv
    rw [mul_div_right_comm, Real.rpow_sub hn_pos, Real.rpow_one]
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - 1) * (1 + Real.log (n : ℝ)) ^ α) atTop atTop := by
    rcases hgt with ha1 | ⟨rfl, hα⟩
    · exact (tendsto_pow_mul_one_add_log_atTop' (sub_pos.2 ha1) α).comp
        tendsto_natCast_atTop_atTop
    · refine ((tendsto_rpow_atTop hα).comp
        (((tendsto_const_nhds (x := (1 : ℝ))).add_atTop Real.tendsto_log_atTop).comp
          tendsto_natCast_atTop_atTop)).congr' (eventually_atTop.2 ⟨1, fun n _ ↦ by simp⟩)
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_atTop M)).exists_forall_of_atTop
  exact (hN (max 1 N) (le_max_right 1 N)).not_ge (hbound (max 1 N) (le_max_left 1 N))

private lemma one_add_log_iterLog_sq_le {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log (1 + Real.log (x ^ 2)) ≤ 2 * (1 + Real.log (1 + Real.log x)) := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 + Real.log (x ^ 2) ≤ 2 * (1 + Real.log x) := by
    rw [Real.log_pow]; push_cast; linarith
  have h1_pos : 0 < 1 + Real.log (x ^ 2) := by
    rw [Real.log_pow]; push_cast; linarith
  have h2 : Real.log (1 + Real.log (x ^ 2)) ≤ Real.log 2 + Real.log (1 + Real.log x) := by
    calc Real.log (1 + Real.log (x ^ 2))
        ≤ Real.log (2 * (1 + Real.log x)) := Real.log_le_log h1_pos h1
      _ = Real.log 2 + Real.log (1 + Real.log x) :=
          Real.log_mul two_ne_zero (one_add_log_pos hx).ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hll : 0 ≤ Real.log (1 + Real.log x) := Real.log_nonneg (one_add_log_ge_one hx)
  linarith

private lemma false_of_coincides_top_critical {q : ℝ≥0∞} (hq : 0 < q) (hqtop : q < ∞) {α : ℝ}
    (hα : α = -((q⁻¹).toReal)) {B : ℝ≥0 → ℝ≥0∞} (hB : IsYoungFunction B)
    (hco : SeqCoincides (lorentzZygmundNorm ∞ q α) (seqLuxemburgNorm B)) : False := by
  have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqtop.ne
  have hα_neg : α < 0 := by rw [hα, ENNReal.toReal_inv]; exact neg_neg_of_pos (inv_pos.2 hqr_pos)
  have hα_mul : α * q.toReal = -1 := by
    rw [hα, ENNReal.toReal_inv, neg_mul, inv_mul_cancel₀ hqr_pos.ne']
  -- Step 1: Test sequence `a_k = (1 + log(1 + log(k + 1)))^α` (antitone, so `a* = a`)
  let L : ℕ → ℝ := fun n ↦ 1 + Real.log (1 + Real.log (n : ℝ))
  let f : ℕ → ℝ := fun k ↦ L (k + 1) ^ α
  let a : MeasurableSeq := fun k ↦ ((f k : ℝ) : EReal)
  have hL_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ L n := fun n hn ↦
    one_add_log_one_add_log_ge_one (Nat.one_le_cast.2 hn)
  have hL_pos : ∀ n : ℕ, 1 ≤ n → 0 < L n := fun n hn ↦ zero_lt_one.trans_le (hL_ge n hn)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ Real.rpow_pos_of_pos (hL_pos (k + 1) (Nat.succ_pos k)) α
  have hL_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → L i ≤ L j := fun i j hi hij ↦ by
    have hi' : (1 : ℝ) ≤ i := Nat.one_le_cast.2 hi
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    have hlog : 1 + Real.log (i : ℝ) ≤ 1 + Real.log (j : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hi') hij')
    exact add_le_add le_rfl (Real.log_le_log (one_add_log_pos hi') hlog)
  have hf_anti : Antitone f := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (hL_pos (i + 1) (Nat.succ_pos i))
      (hL_mono (Nat.succ_pos i) (Nat.succ_le_succ hij)) hα_neg.le
  have hrearr (k : ℕ) : rearrSeq a k = ENNReal.ofReal (f k) := by
    simpa [a] using congrArg EReal.toENNReal (rearrSeq_of_antitone
      (fun j ↦ EReal.coe_nonneg.2 (hf_pos j).le)
      (fun _ _ hij ↦ EReal.coe_le_coe_iff.2 (hf_anti hij)) k)
  have henorm (k : ℕ) : enormSeq a k = ENNReal.ofReal (f k) := by
    rw [enormSeq_apply, EReal.abs_def]
    simp [abs_of_pos (hf_pos k)]
  -- Step 2: `‖a‖_{∞,q;α} = ∞` via `iteratedLog_tsum_eq_top_of_ge_neg_one`
  have hlz_top : lorentzZygmundNorm ∞ q α a = ∞ := by
    rw [lorentzZygmundNorm_of_lt_top hq.ne' hqtop.ne α a]
    have hterm (k : ℕ) : (rearrSeq a k * lzWeight ∞ q α k) ^ q.toReal =
        iteratedLogTerm (-1) (k + 1) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le, hrearr k,
        ENNReal.ofReal_rpow_of_pos (hf_pos k), lzWeight_rpow_toReal hq.ne' hqtop.ne α k,
        ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_sub, mul_comm q.toReal α, hα_mul,
        powLogTerm_of_pos (-1) (-1) (Nat.succ_pos k), iteratedLogTerm_of_pos (-1) (Nat.succ_pos k),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_pos k).le _)]
      congr 1
      dsimp only [f, L]
      rw [← Real.rpow_mul (hL_pos (k + 1) (Nat.succ_pos k)).le, hα_mul, Real.rpow_neg_one,
        Real.rpow_neg_one, Real.rpow_neg_one]
      ring
    simp_rw [hterm]
    rw [tsum_succ_eq' (iteratedLogTerm_zero (-1)), iteratedLog_tsum_eq_top_of_ge_neg_one le_rfl,
      ENNReal.top_rpow_of_pos (one_div_pos.2 hqr_pos)]
  -- Step 3: Fundamental-sequence upper bound yields `B(C⁻¹ L(n)^α) ≤ n⁻¹` for all `n ≥ 1`
  have hφ := hco.fundamentalSeq_approx.symm.trans (fundamentalSeq_lorentzZygmundNorm_top_eq hq
    hqtop hα)
  obtain ⟨C, hC_pos, hC⟩ := seqLe_iff.1 (seqApprox_iff.1 hφ).1
  have hB_bound (n : ℕ) (hn : 1 ≤ n) :
      B ⟨(C : ℝ)⁻¹ * L n ^ α, mul_nonneg (inv_nonneg.2 C.coe_nonneg)
        (Real.rpow_nonneg (hL_pos n hn).le α)⟩ ≤ (n : ℝ≥0∞)⁻¹ := by
    have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
    have hinv_pos : 0 < (n : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
    have hri_pos : 0 < youngRightInv B ((n : ℝ≥0)⁻¹) := youngRightInv_pos hB hinv_pos
    have hle_enn := hC n hn
    rw [fundamentalSeq_seqLuxemburgNorm hB hn,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn)] at hle_enn
    have hle_real : ((youngRightInv B ((n : ℝ≥0)⁻¹) : ℝ))⁻¹ ≤ (C : ℝ) * L n ^ (-α) := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        hle_enn
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (hL_pos n hn).le (-α))] at h1
      exact h1
    have harg_le : (C : ℝ)⁻¹ * L n ^ α ≤ (youngRightInv B ((n : ℝ≥0)⁻¹) : ℝ) := by
      have hinv_le := inv_anti₀ (inv_pos.2 (NNReal.coe_pos.2 hri_pos)) hle_real
      rw [inv_inv, mul_inv, ← Real.rpow_neg (hL_pos n hn).le, neg_neg] at hinv_le
      exact hinv_le
    have hnn_le : (⟨(C : ℝ)⁻¹ * L n ^ α, mul_nonneg (inv_nonneg.2 C.coe_nonneg)
        (Real.rpow_nonneg (hL_pos n hn).le α)⟩ : ℝ≥0) ≤ youngRightInv B ((n : ℝ≥0)⁻¹) :=
      NNReal.coe_le_coe.1 harg_le
    calc B ⟨(C : ℝ)⁻¹ * L n ^ α, _⟩
        ≤ B (youngRightInv B ((n : ℝ≥0)⁻¹)) := hB.monotone hnn_le
      _ ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := apply_youngRightInv_le hB ((n : ℝ≥0)⁻¹)
      _ = (n : ℝ≥0∞)⁻¹ := by rw [ENNReal.coe_inv hn_ne, ENNReal.coe_natCast]
  -- Step 4: Choose `λ = C * 2^{-α}` and bound `B(a_k / λ) ≤ 1 / (k + 1)^2` for all `k`
  let r : ℝ≥0 := ⟨(2 : ℝ) ^ (-α), Real.rpow_nonneg zero_le_two (-α)⟩
  have hr_pos : 0 < r := NNReal.coe_pos.1 (Real.rpow_pos_of_pos zero_lt_two (-α))
  let lam : ℝ≥0 := C * r
  have hlam_pos : 0 < lam := mul_pos hC_pos hr_pos
  have hsum_lt : (∑' k : ℕ, evalYoung B (enormSeq a k / (lam : ℝ≥0∞))) < ∞ := by
    have hterm_le (k : ℕ) : evalYoung B (enormSeq a k / (lam : ℝ≥0∞)) ≤
        powLogTerm (-2) 0 (k + 1) := by
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk1_sq : 1 ≤ (k + 1) ^ 2 := by nlinarith
      rw [evalYoung_div_eq_coe (by rw [henorm k]; exact ENNReal.ofReal_lt_top) hlam_pos]
      let arg : ℝ≥0 := ⟨(C : ℝ)⁻¹ * L ((k + 1) ^ 2) ^ α, mul_nonneg (inv_nonneg.2 C.coe_nonneg)
        (Real.rpow_nonneg (hL_pos ((k + 1) ^ 2) hk1_sq).le α)⟩
      have harg_le : (enormSeq a k).toNNReal / lam ≤ arg := by
        rw [← NNReal.coe_le_coe]
        change ((enormSeq a k).toNNReal : ℝ) / ((C : ℝ) * (2 : ℝ) ^ (-α)) ≤
          (C : ℝ)⁻¹ * L ((k + 1) ^ 2) ^ α
        rw [henorm k, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hf_pos k).le,
          div_eq_inv_mul, mul_inv, mul_assoc, ← Real.rpow_neg zero_le_two, neg_neg]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 C.coe_nonneg)
        dsimp only [f]
        rw [← Real.mul_rpow zero_le_two (hL_pos (k + 1) hk1).le]
        have hsq_le : L ((k + 1) ^ 2) ≤ 2 * L (k + 1) := by
          have := one_add_log_iterLog_sq_le (x := ((k + 1 : ℕ) : ℝ)) (Nat.one_le_cast.2 hk1)
          simpa [L] using this
        exact Real.rpow_le_rpow_of_nonpos (hL_pos ((k + 1) ^ 2) hk1_sq) hsq_le hα_neg.le
      calc B ((enormSeq a k).toNNReal / lam)
          ≤ B arg := hB.monotone harg_le
        _ ≤ (((k + 1) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := hB_bound ((k + 1) ^ 2) hk1_sq
        _ = powLogTerm (-2) 0 (k + 1) := by
            rw [powLogTerm_of_pos (-2) 0 hk1, Real.rpow_zero, mul_one,
              show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
              Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
            congr 1
            rw [← ENNReal.ofReal_natCast]
            push_cast; rfl
    refine (tsum_le_tsum hterm_le).trans_lt ?_
    rw [tsum_succ_eq' (powLogTerm_zero (-2) 0)]
    exact powLogTerm_tsum_lt_top_of_lt_neg_one (by norm_num) 0
  have hB_fin : seqLuxemburgNorm B a < ∞ :=
    seqLuxemburgNorm_lt_top_of_tsum_div_lt_top hB hlam_pos hsum_lt
  obtain ⟨K, _, hK⟩ := normLe_iff.1 (seqEmbedsInto_iff.1 (seqCoincides_iff.1 hco).2)
  exact (lt_of_le_of_lt (hK a) (ENNReal.mul_lt_top ENNReal.coe_lt_top hB_fin)).ne hlz_top

/-! ### Main Theorem: Characterization of the intersection `ℓ^{p,q;α} = ℓ^A` -/

/-- Sufficiency direction of the intersection characterization: if `(p, q, α, A)` satisfies
`IsLZOrliczIntersectionParam p q α A` with `0 < p`, `0 < q`, and `A` a Young function, then
`ℓ^{p,q;α}` coincides with `ℓ^A`. -/
theorem lorentzZygmund_coincides_orlicz_of_param {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hparam : IsLZOrliczIntersectionParam p q α A) :
    SeqCoincides (lorentzZygmundNorm p q α) (seqLuxemburgNorm A) := by
  rcases hparam with ⟨hp1, hptop, rfl, hsim⟩ | ⟨rfl, rfl, hα, hsim⟩ |
      ⟨rfl, rfl, hα, hsim⟩ | ⟨htop, hsim⟩
  · exact coincides_diag_of_one_lt hp1 hptop hA hsim
  · exact coincides_one_one_of_nonpos hα hA hsim
  · exact coincides_top_top_of_pos hα hA hsim
  · exact (lorentzZygmund_eq_top_of_isTopLZParam hq htop).trans
      (orlicz_coincides_top_of_zeroSup_pos hA ((nearZeroSim_zero_iff_youngZeroSup_pos hA).1 hsim)
        ).symm

/-- Necessity direction of the intersection characterization: if `ℓ^{p,q;α}` coincides with an
Orlicz sequence space `ℓ^B` (for `0 < p`, `0 < q`, and `B` a Young function), then `(p, q, α, B)`
satisfies `IsLZOrliczIntersectionParam p q α B`. -/
theorem isLZOrliczIntersectionParam_of_coincides {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    {B : ℝ≥0 → ℝ≥0∞} (hB : IsYoungFunction B)
    (hco : SeqCoincides (lorentzZygmundNorm p q α) (seqLuxemburgNorm B)) :
    IsLZOrliczIntersectionParam p q α B := by
  rcases lt_trichotomy p 1 with hp_lt1 | rfl | hp_gt1
  · -- Case `0 < p < 1`: violates quasi-concavity of `φ_{ℓ^B}`
    have hptop : p < ∞ := hp_lt1.trans ENNReal.one_lt_top
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop.ne
    have hpr_lt1 : p.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp_lt1
    have hinv_gt1 : 1 < (p⁻¹).toReal := by
      rw [ENNReal.toReal_inv]; exact one_lt_inv_iff₀.2 ⟨hpr_pos, hpr_lt1⟩
    exact False.elim (false_of_fundamentalSeq_powLogTerm hB (Or.inl hinv_gt1)
      (hco.fundamentalSeq_approx.symm.trans
        (fundamentalSeq_lorentzZygmundNorm_lt_top hp hptop hq α)))
  · -- Case `p = 1`
    by_cases hα : 0 < α
    · have hφ := hco.fundamentalSeq_approx.symm.trans
        (fundamentalSeq_lorentzZygmundNorm_lt_top zero_lt_one ENNReal.one_lt_top hq α)
      simp only [inv_one, ENNReal.toReal_one] at hφ
      exact False.elim (false_of_fundamentalSeq_powLogTerm hB (Or.inr ⟨rfl, hα⟩) hφ)
    · push Not at hα
      obtain ⟨A, hA, _, _, _, hAsim⟩ := exists_isYoungFunction_zygmundProfile (Or.inr ⟨rfl, hα⟩)
      have hAco := coincides_one_one_of_nonpos hα hA hAsim
      have hφ : SeqApprox (fundamentalSeq (seqLuxemburgNorm B))
          (fundamentalSeq (seqLuxemburgNorm A)) :=
        hco.fundamentalSeq_approx.symm.trans
          ((fundamentalSeq_lorentzZygmundNorm_lt_top zero_lt_one ENNReal.one_lt_top hq α
            ).trans ((fundamentalSeq_lorentzZygmundNorm_lt_top zero_lt_one
              ENNReal.one_lt_top zero_lt_one α).symm.trans hAco.fundamentalSeq_approx))
      have hBA := orlicz_coincides_of_fundamentalSeq_approx hB hA hφ
      have hlz := (lorentzZygmund_coincides_iff zero_lt_one zero_lt_one hq
        zero_lt_one α α).1 (hco.trans (hBA.trans hAco.symm))
      have hq1 : q = 1 := hlz.elim (fun h ↦ h.2.1) (fun h ↦ by
        rcases isTopLZParam_iff.1 h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact absurd h1 ENNReal.one_ne_top)
      exact Or.inr (Or.inl ⟨rfl, hq1, hα, ((orlicz_coincides_iff_nearZeroSim hB hA).1 hBA).trans
        hAsim⟩)
  · -- Case `1 < p ≤ ∞`
    rcases eq_or_lt_of_le (le_top : p ≤ ∞) with rfl | hptop
    · -- Subcase `p = ∞`
      rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl | hqtop
      · -- Subcase `p = ∞, q = ∞`
        by_cases hα : 0 < α
        · obtain ⟨A, hA, _, _, hAsim⟩ := exists_isYoungFunction_expZygmundProfile hα
          have hAco := coincides_top_top_of_pos hα hA hAsim
          have hBA : SeqCoincides (seqLuxemburgNorm B) (seqLuxemburgNorm A) := hco.symm.trans hAco
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hα,
            ((orlicz_coincides_iff_nearZeroSim hB hA).1 hBA).trans hAsim⟩))
        · push Not at hα
          have htop : IsTopLZParam ∞ ∞ α := isTopLZParam_iff.2 (Or.inr ⟨rfl, rfl, hα⟩)
          obtain ⟨A, hA, hA0, hAsim⟩ := exists_isYoungFunction_nearZeroSim_zero
          have hAco : SeqCoincides (lorentzZygmundNorm ∞ ∞ α) (seqLuxemburgNorm A) :=
            (lorentzZygmund_eq_top_of_isTopLZParam ENNReal.zero_lt_top htop).trans
              (orlicz_coincides_top_of_zeroSup_pos hA hA0).symm
          have hBA : SeqCoincides (seqLuxemburgNorm B) (seqLuxemburgNorm A) := hco.symm.trans hAco
          exact Or.inr (Or.inr (Or.inr ⟨htop,
            ((orlicz_coincides_iff_nearZeroSim hB hA).1 hBA).trans hAsim⟩))
      · -- Subcase `p = ∞, q < ∞`
        rcases lt_trichotomy α (-((q⁻¹).toReal)) with hα_lt | hα_eq | hα_gt
        · have htop : IsTopLZParam ∞ q α := isTopLZParam_iff.2 (Or.inl ⟨rfl, hqtop, hα_lt⟩)
          obtain ⟨A, hA, hA0, hAsim⟩ := exists_isYoungFunction_nearZeroSim_zero
          have hAco : SeqCoincides (lorentzZygmundNorm ∞ q α) (seqLuxemburgNorm A) :=
            (lorentzZygmund_eq_top_of_isTopLZParam hq htop).trans
              (orlicz_coincides_top_of_zeroSup_pos hA hA0).symm
          have hBA : SeqCoincides (seqLuxemburgNorm B) (seqLuxemburgNorm A) := hco.symm.trans hAco
          exact Or.inr (Or.inr (Or.inr ⟨htop,
            ((orlicz_coincides_iff_nearZeroSim hB hA).1 hBA).trans hAsim⟩))
        · exact False.elim (false_of_coincides_top_critical hq hqtop hα_eq hB hco)
        · let α' : ℝ := α + (q⁻¹).toReal
          have hα' : 0 < α' := by dsimp only [α']; linarith
          obtain ⟨A, hA, _, _, hAsim⟩ := exists_isYoungFunction_expZygmundProfile hα'
          have hAco := coincides_top_top_of_pos hα' hA hAsim
          have hφ : SeqApprox (fundamentalSeq (seqLuxemburgNorm B))
              (fundamentalSeq (seqLuxemburgNorm A)) :=
            hco.fundamentalSeq_approx.symm.trans
              ((fundamentalSeq_lorentzZygmundNorm_top_gt hq hqtop hα_gt).trans
                ((fundamentalSeq_lorentzZygmundNorm_top_top_pos hα').symm.trans
                  hAco.fundamentalSeq_approx))
          have hBA := orlicz_coincides_of_fundamentalSeq_approx hB hA hφ
          have hlz := (lorentzZygmund_coincides_iff ENNReal.zero_lt_top ENNReal.zero_lt_top hq
            ENNReal.zero_lt_top α α').1 (hco.trans (hBA.trans hAco.symm))
          rcases hlz with ⟨_, hqinf, _⟩ | ⟨_, htop'⟩
          · exact absurd hqinf hqtop.ne
          · rcases isTopLZParam_iff.1 htop' with ⟨_, hinf, _⟩ | ⟨_, _, hle⟩
            · exact absurd rfl hinf.ne
            · exact absurd hα' (not_lt.2 hle)
    · -- Subcase `1 < p < ∞`
      have hpr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop.ne hp_gt1
      obtain ⟨A, hA, _, _, _, hAsim⟩ := exists_isYoungFunction_zygmundProfile (Or.inl hpr1)
      have hAco := coincides_diag_of_one_lt hp_gt1 hptop hA hAsim
      have hφ : SeqApprox (fundamentalSeq (seqLuxemburgNorm B))
          (fundamentalSeq (seqLuxemburgNorm A)) :=
        hco.fundamentalSeq_approx.symm.trans
          ((fundamentalSeq_lorentzZygmundNorm_lt_top hp hptop hq α).trans
            ((fundamentalSeq_lorentzZygmundNorm_lt_top hp hptop hp α).symm.trans
              hAco.fundamentalSeq_approx))
      have hBA := orlicz_coincides_of_fundamentalSeq_approx hB hA hφ
      have hlz := (lorentzZygmund_coincides_iff hp hp hq hp α α).1 (hco.trans (hBA.trans hAco.symm))
      have hqp : q = p := hlz.elim (fun h ↦ h.2.1) (fun h ↦ by
        rcases isTopLZParam_iff.1 h.1 with ⟨hinf, _⟩ | ⟨hinf, _⟩ <;> exact absurd hinf hptop.ne)
      exact Or.inl ⟨hp_gt1, hptop, hqp,
        ((orlicz_coincides_iff_nearZeroSim hB hA).1 hBA).trans hAsim⟩

/-- Complete characterization of when a Lorentz–Zygmund sequence space coincides with an Orlicz
sequence space: for `p, q ∈ (0, ∞]`, `α ∈ ℝ`, and any Young function `A`,
`ℓ^{p,q;α} = ℓ^A` if and only if `IsLZOrliczIntersectionParam p q α A`. -/
theorem lorentzZygmund_coincides_orlicz_iff {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    SeqCoincides (lorentzZygmundNorm p q α) (seqLuxemburgNorm A) ↔
      IsLZOrliczIntersectionParam p q α A :=
  ⟨isLZOrliczIntersectionParam_of_coincides hp hq hA,
    lorentzZygmund_coincides_orlicz_of_param hp hq hA⟩

/-! ### Joint non-vacuity witnesses for all four regimes and negative separation -/

/-- Non-vacuity witness for the first intersection branch (`1 < p < ∞, q = p`): at
`(p, q, α) = (2, 2, 1)`, there exists a Young function `A` satisfying
`IsLZOrliczIntersectionParam 2 2 1 A` and `ℓ^{2,2;1} = ℓ^A`. -/
theorem exists_orlicz_coincides_lorentzZygmund_two_two_one :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ IsLZOrliczIntersectionParam 2 2 1 A ∧
      SeqCoincides (lorentzZygmundNorm 2 2 1) (seqLuxemburgNorm A) := by
  obtain ⟨A, hA, _, _, _, hsim⟩ := exists_isYoungFunction_zygmundProfile
    (p := (2 : ℝ≥0∞).toReal) (α := 1) (Or.inl (by norm_num))
  have hparam : IsLZOrliczIntersectionParam 2 2 1 A := Or.inl ⟨by norm_num, by norm_num, rfl, hsim⟩
  exact ⟨A, hA, hparam, lorentzZygmund_coincides_orlicz_of_param (by norm_num) (by norm_num) hA
    hparam⟩

/-- Non-vacuity witness for the second intersection branch (`p = q = 1, α ≤ 0`): at
`(p, q, α) = (1, 1, -1)`, there exists a Young function `A` satisfying
`IsLZOrliczIntersectionParam 1 1 (-1) A` and `ℓ^{1,1;-1} = ℓ^A`. -/
theorem exists_orlicz_coincides_lorentzZygmund_one_one_neg_one :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ IsLZOrliczIntersectionParam 1 1 (-1) A ∧
      SeqCoincides (lorentzZygmundNorm 1 1 (-1)) (seqLuxemburgNorm A) := by
  obtain ⟨A, hA, _, _, _, hsim⟩ := exists_isYoungFunction_zygmundProfile (p := 1) (α := -1)
    (Or.inr ⟨rfl, by norm_num⟩)
  have hparam : IsLZOrliczIntersectionParam 1 1 (-1) A :=
    Or.inr (Or.inl ⟨rfl, rfl, by norm_num, hsim⟩)
  exact ⟨A, hA, hparam, lorentzZygmund_coincides_orlicz_of_param zero_lt_one zero_lt_one hA hparam⟩

/-- Non-vacuity witness for the third intersection branch (`p = q = ∞, 0 < α`): at
`(p, q, α) = (∞, ∞, 1)`, there exists a Young function `A` satisfying
`IsLZOrliczIntersectionParam ∞ ∞ 1 A` and `ℓ^{∞,∞;1} = ℓ^A`. -/
theorem exists_orlicz_coincides_lorentzZygmund_top_top_one :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ IsLZOrliczIntersectionParam ∞ ∞ 1 A ∧
      SeqCoincides (lorentzZygmundNorm ∞ ∞ 1) (seqLuxemburgNorm A) := by
  obtain ⟨A, hA, _, _, hsim⟩ := exists_isYoungFunction_expZygmundProfile (α := 1) zero_lt_one
  have hparam : IsLZOrliczIntersectionParam ∞ ∞ 1 A :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, zero_lt_one, hsim⟩))
  exact ⟨A, hA, hparam, lorentzZygmund_coincides_orlicz_of_param ENNReal.zero_lt_top
    ENNReal.zero_lt_top hA hparam⟩

/-- Non-vacuity witness for the fourth intersection branch (`IsTopLZParam p q α, A ~ 0`): at
`(p, q, α) = (∞, 2, -1)`, there exists a Young function `A` satisfying
`IsLZOrliczIntersectionParam ∞ 2 (-1) A` and `ℓ^{∞,2;-1} = ℓ^A`. -/
theorem exists_orlicz_coincides_lorentzZygmund_top_two_neg_one :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ IsLZOrliczIntersectionParam ∞ 2 (-1) A ∧
      SeqCoincides (lorentzZygmundNorm ∞ 2 (-1)) (seqLuxemburgNorm A) := by
  obtain ⟨A, hA, _, hsim⟩ := exists_isYoungFunction_nearZeroSim_zero
  have htop : IsTopLZParam ∞ 2 (-1) := isTopLZParam_iff.2 (Or.inl ⟨rfl, by norm_num, by
    rw [ENNReal.toReal_inv]; norm_num⟩)
  have hparam : IsLZOrliczIntersectionParam ∞ 2 (-1) A := Or.inr (Or.inr (Or.inr ⟨htop, hsim⟩))
  exact ⟨A, hA, hparam, lorentzZygmund_coincides_orlicz_of_param ENNReal.zero_lt_top (by norm_num)
    hA hparam⟩

/-- Negative separation example: the Lorentz space `ℓ^{2,1;0}` does not coincide with any Orlicz
sequence space `ℓ^A`. -/
theorem not_exists_orlicz_coincides_lorentzZygmund_two_one_zero :
    ¬ ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧
      SeqCoincides (lorentzZygmundNorm 2 1 0) (seqLuxemburgNorm A) := by
  rintro ⟨A, hA, hco⟩
  have hparam := isLZOrliczIntersectionParam_of_coincides (by norm_num) zero_lt_one hA hco
  rcases hparam with ⟨_, _, h12, _⟩ | ⟨h21, _⟩ | ⟨h2inf, _⟩ | ⟨htop, _⟩
  · exact absurd h12 (by norm_num)
  · exact absurd h21 (by norm_num)
  · exact absurd h2inf (by norm_num)
  · rcases isTopLZParam_iff.1 htop with ⟨h2inf, _⟩ | ⟨h2inf, _⟩ <;> exact absurd h2inf (by norm_num)

end Papers.arxiv_2609_17143
