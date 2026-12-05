module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AnalyticKummer
public import Papers.arxiv_2611_12688.BilateralPsi02

import PaperLib.Analysis.QCalculus.Basic
import PaperLib.Analysis.QCalculus.QBinomial
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Ismail--Li Family and Ramanujan Entire Specialization (§10)

This module formalizes the Ismail--Li family part of §10 of
`arXiv:2611.12688v1` ("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and
Adri Olde Daalhuis), building on `AnalyticKummer` and `BilateralPsi02`:

- Defines `ismailLiMult` ($p(z; s)$), proves $q$-periodicity in $z$ (`ismailLiMult_q_periodic_z`)
  and $1$-periodicity in $s$ (`ismailLiMult_one_periodic_s`).
- Proves absolute summability (`summable_ismailLiF`), the $q$-difference equation
  `ismailLiF_q_difference`, the discrete $q$-Kummer identities `uKumMeromDiscrete_lam_s_eq_tsum`,
  `uKumDiscrete_lam_s_eq_tsum`, `uKumMeromDiscrete_lam_s_eq_ismailLi`, and
  `uKumDiscrete_lam_s_eq_ismailLi` at $\lambda = -q^{-s}$, and the Ramanujan specialization
  `ismailLiF_zero_eq_ramanujan`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory QCalculus TauCeti
open scoped BigOperators Topology

section Helpers

private lemma q_norm_lt_one_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_b {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma cpow_ofReal_pos_mul_b {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.log_ofReal_mul hr hz,
    add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_log hr.le]

private lemma int_sum_add_const_eq {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (k : ℤ) (f : ℤ → E) : ∑' n : ℤ, f (n + k) = ∑' n : ℤ, f n :=
  Equiv.tsum_eq (Equiv.addRight k) f

private lemma summable_int_iff_nat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℤ → E) :
    Summable f ↔ (Summable (fun n : ℕ ↦ f n) ∧ Summable (fun n : ℕ ↦ f (-(n + 1 : ℕ)))) := by
  have hinj_neg : Function.Injective (fun n : ℕ ↦ (-((n + 1 : ℕ) : ℤ))) := fun a b hab ↦
    Nat.succ.inj (Int.ofNat.inj (neg_inj.mp hab))
  constructor
  · intro h
    exact ⟨h.comp_injective Nat.cast_injective, h.comp_injective hinj_neg⟩
  · rintro ⟨hp, hn⟩
    let fpos : ℤ → E := fun j ↦ if 0 ≤ j then f j else 0
    let fneg : ℤ → E := fun j ↦ if j < 0 then f j else 0
    have hpos : HasSum fpos (∑' n : ℕ, f n) := by
      refine (Nat.cast_injective.hasSum_iff (f := fpos) ?_).mp ?_
      · intro j hj
        refine ite_eq_right_iff.mpr fun h0 ↦ ?_
        exact absurd ⟨j.toNat, by omega⟩ hj
      · convert hp.hasSum using 1
        ext n
        exact ite_eq_left_iff.mpr fun hlt ↦ absurd (Int.natCast_nonneg n) hlt
    have hneg : HasSum fneg (∑' n : ℕ, f (-(n + 1 : ℕ))) := by
      refine (hinj_neg.hasSum_iff (f := fneg) ?_).mp ?_
      · intro j hj
        refine ite_eq_right_iff.mpr fun hlt ↦ ?_
        exact absurd ⟨(-j - 1).toNat, by dsimp; omega⟩ hj
      · convert hn.hasSum using 1
        ext n
        exact ite_eq_left_iff.mpr fun hge ↦ absurd (by omega : (-((n + 1 : ℕ) : ℤ)) < 0) hge
    have heq : f = fun j ↦ fpos j + fneg j := by
      ext j
      by_cases h0 : 0 ≤ j
      · simp [fpos, fneg, h0, not_lt.mpr h0]
      · simp [fpos, fneg, h0, lt_of_not_ge h0]
    rw [heq]
    exact (hpos.add hneg).summable

private lemma summable_norm_pow_mul_qpow_quad_il {r q : ℝ} (hr : 0 ≤ r) (hq0 : 0 < q)
    (hq1 : q < 1) :
    Summable fun m : ℕ ↦ r ^ m * q ^ (m * (m - 1)) := by
  have hK' : ∃ K : ℕ, r * q ^ K ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨0, by norm_num⟩
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hr_pos) hq1
      refine ⟨K, ?_⟩
      calc r * q ^ K ≤ r * ((1 / 2 : ℝ) / r) := by gcongr
        _ = 1 / 2 := mul_div_cancel₀ _ hr_pos.ne'
  obtain ⟨K, hK⟩ := hK'
  rw [← summable_nat_add_iff (K + 1)]
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hle : K ≤ m + (K + 1) - 1 := by omega
  have hqm : q ^ ((m + (K + 1)) * (m + (K + 1) - 1)) ≤ q ^ ((m + (K + 1)) * K) :=
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.mul_le_mul_left _ hle)
  calc r ^ (m + (K + 1)) * q ^ ((m + (K + 1)) * (m + (K + 1) - 1))
      ≤ r ^ (m + (K + 1)) * q ^ ((m + (K + 1)) * K) := by gcongr
    _ = (r * q ^ K) ^ (m + (K + 1)) := by rw [mul_pow, ← pow_mul, mul_comm K (m + (K + 1))]
    _ ≤ (1 / 2 : ℝ) ^ (m + (K + 1)) := by gcongr
    _ = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ m := by rw [pow_add, mul_comm]

private lemma summable_norm_pow_mul_qpow_half_succ {r q : ℝ} (hr : 0 ≤ r)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun m : ℕ ↦ r ^ m * q ^ (m * (m + 1) / 2) := by
  have hK' : ∃ K : ℕ, r * q ^ K ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨0, by norm_num⟩
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hr_pos) hq1
      refine ⟨K, ?_⟩
      calc r * q ^ K ≤ r * ((1 / 2 : ℝ) / r) := by gcongr
        _ = 1 / 2 := mul_div_cancel₀ _ hr_pos.ne'
  obtain ⟨K, hK⟩ := hK'
  rw [← summable_nat_add_iff (2 * K)]
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * K) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hmul := Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 2 * K)).two_dvd
  have hle : (m + 2 * K) * K ≤ (m + 2 * K) * (m + 2 * K + 1) / 2 := by nlinarith
  have hqm : q ^ ((m + 2 * K) * (m + 2 * K + 1) / 2) ≤ q ^ ((m + 2 * K) * K) :=
    pow_le_pow_of_le_one hq0.le hq1.le hle
  calc r ^ (m + 2 * K) * q ^ ((m + 2 * K) * (m + 2 * K + 1) / 2)
      ≤ r ^ (m + 2 * K) * q ^ ((m + 2 * K) * K) := by gcongr
    _ = (r * q ^ K) ^ (m + 2 * K) := by rw [mul_pow, ← pow_mul, mul_comm K (m + 2 * K)]
    _ ≤ (1 / 2 : ℝ) ^ (m + 2 * K) := by gcongr
    _ = (1 / 2 : ℝ) ^ (2 * K) * (1 / 2 : ℝ) ^ m := by rw [pow_add, mul_comm]

private lemma zpow_neg_tri_prod_il (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, x ^ (-((j + 1 : ℕ) : ℤ))) = x ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← zpow_add₀ hx]
    congr 1
    have hmul1 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
    have hmul2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 1)).two_dvd
    zify at hmul1 hmul2 ⊢
    linarith

private lemma cpow_zpow_eq {w : ℂ} (hw : w ≠ 0) (x : ℂ) (n : ℤ) :
    (w ^ x) ^ n = w ^ (x * (n : ℂ)) := by
  have hnat : ∀ m : ℕ, (w ^ x) ^ m = w ^ (x * (m : ℂ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← Complex.cpow_add _ _ hw]
      congr 1; push_cast; ring
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, hnat (m + 1), ← Complex.cpow_neg]
    congr 1; push_cast; ring

end Helpers

section IsmailLi

/-- The $q$-periodic, $s$-periodic multiplier $p(z; s)$ of `main.tex` L1052-1056:
$p(z; s) = q^{-s^2} z^{-s} (q; q)_\infty^2 \theta_q(-z) / (\theta_q(-q^{-s}) \theta_q(-z q^s))$. -/
noncomputable def ismailLiMult (q z s : ℂ) : ℂ :=
  q ^ (-(s ^ 2)) * z ^ (-s) * TauCeti.qPochhammerInf q q ^ 2 * qThetaFn q (-z) /
    (qThetaFn q (-(q ^ (-s))) * qThetaFn q (-z * q ^ s))

/-- Defining formula for `ismailLiMult`. -/
theorem ismailLiMult_def (q z s : ℂ) :
    ismailLiMult q z s =
      q ^ (-(s ^ 2)) * z ^ (-s) * TauCeti.qPochhammerInf q q ^ 2 * qThetaFn q (-z) /
        (qThetaFn q (-(q ^ (-s))) * qThetaFn q (-z * q ^ s)) := by
  unfold ismailLiMult; rfl

/-- $q$-periodicity of `ismailLiMult` in $z$ (`main.tex` L1057):
$p(q z; s) = p(z; s)$ for $0 < q < 1$, $z \ne 0$, and away from the poles
$-q^{-s} \ne -q^m$ and $-z q^s \ne -q^k$. -/
theorem ismailLiMult_q_periodic_z {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0)
    (s : ℂ) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k)) :
    ismailLiMult (q : ℂ) ((q : ℂ) * z) s = ismailLiMult (q : ℂ) z s := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  have hqs_ne : (q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hqms_ne : (q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hden1 : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (neg_ne_zero.mpr hqms_ne) hs_pole
  have hden2 : qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (mul_ne_zero (neg_ne_zero.mpr hz) hqs_ne) hz_pole
  rw [ismailLiMult_def, ismailLiMult_def, cpow_ofReal_pos_mul_b hq0 hz (-s),
    show -((q : ℂ) * z) = (q : ℂ) * (-z) by ring,
    qThetaFn_mul_q hqnorm hq_ne (neg_ne_zero.mpr hz),
    show (q : ℂ) * (-z) * (q : ℂ) ^ s = (q : ℂ) * (-z * (q : ℂ) ^ s) by ring,
    qThetaFn_mul_q hqnorm hq_ne (mul_ne_zero (neg_ne_zero.mpr hz) hqs_ne)]
  have hqns : (q : ℂ) ^ (-s) * (q : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne, neg_add_cancel, Complex.cpow_zero]
  field_simp [hden1, hden2, hz, hqs_ne]
  rw [show (q : ℂ) ^ (-(s ^ 2)) * (q : ℂ) ^ (-s) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 2 *
      qThetaFn (q : ℂ) (-z) * (q : ℂ) ^ s =
      ((q : ℂ) ^ (-s) * (q : ℂ) ^ s) *
        ((q : ℂ) ^ (-(s ^ 2)) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 2 *
          qThetaFn (q : ℂ) (-z)) by ring,
    hqns, one_mul]

/-- $1$-periodicity of `ismailLiMult` in $s$ (`main.tex` L1057):
$p(z; s + 1) = p(z; s)$ for $0 < q < 1$, $z \ne 0$, and away from the poles
$-q^{-s} \ne -q^m$ and $-z q^s \ne -q^k$. -/
theorem ismailLiMult_one_periodic_s {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0)
    (s : ℂ) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k)) :
    ismailLiMult (q : ℂ) z (s + 1) = ismailLiMult (q : ℂ) z s := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  have hqs_ne : (q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hqms_ne : (q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hden1 : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (neg_ne_zero.mpr hqms_ne) hs_pole
  have hden2 : qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (mul_ne_zero (neg_ne_zero.mpr hz) hqs_ne) hz_pole
  have hq_s1 : (q : ℂ) ^ (-((s + 1) ^ 2)) =
      (q : ℂ) ^ (-(s ^ 2)) * (q : ℂ) ^ (-s) * (q : ℂ) ^ (-s) * (q : ℂ)⁻¹ := by
    rw [show -((s + 1) ^ 2) = -(s ^ 2) + (-s + (-s + -1)) by ring,
      Complex.cpow_add _ _ hq_ne, Complex.cpow_add _ _ hq_ne, Complex.cpow_add _ _ hq_ne,
      Complex.cpow_neg_one]; ring
  have hz_s1 : z ^ (-(s + 1)) = z ^ (-s) * z⁻¹ := by
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hz, Complex.cpow_neg_one]
  have hq_ns1 : -((q : ℂ) ^ (-(s + 1))) = (q : ℂ)⁻¹ * (-((q : ℂ) ^ (-s))) := by
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
    ring
  have hth_s1 : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-(s + 1)))) =
      (q : ℂ)⁻¹ * (-((q : ℂ) ^ (-s))) * qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) := by
    have hmul := qThetaFn_mul_q hqnorm hq_ne (mul_ne_zero (inv_ne_zero hq_ne)
      (neg_ne_zero.mpr hqms_ne))
    have harg : (q : ℂ) * ((q : ℂ)⁻¹ * (-((q : ℂ) ^ (-s)))) = -((q : ℂ) ^ (-s)) := by
      field_simp [hq_ne]
    rw [harg] at hmul; rw [hq_ns1, hmul]; field_simp [hq_ne, hqms_ne]
  have hqs_add : (q : ℂ) ^ (s + 1) = (q : ℂ) * (q : ℂ) ^ s := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one, mul_comm]
  have hth_zs1 : qThetaFn (q : ℂ) (-z * (q : ℂ) ^ (s + 1)) =
      (-z * (q : ℂ) ^ s)⁻¹ * qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s) := by
    rw [hqs_add, show -z * ((q : ℂ) * (q : ℂ) ^ s) = (q : ℂ) * (-z * (q : ℂ) ^ s) by ring]
    exact qThetaFn_mul_q hqnorm hq_ne (mul_ne_zero (neg_ne_zero.mpr hz) hqs_ne)
  rw [ismailLiMult_def, ismailLiMult_def, hq_s1, hz_s1, hth_s1, hth_zs1]
  have hqns : (q : ℂ) ^ (-s) * (q : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne, neg_add_cancel, Complex.cpow_zero]
  field_simp [hden1, hden2, hq_ne, hz, hqs_ne, hqms_ne]
  rw [show (q : ℂ) ^ (-s) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 2 *
      qThetaFn (q : ℂ) (-z) * (q : ℂ) ^ s =
      ((q : ℂ) ^ (-s) * (q : ℂ) ^ s) *
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 2 * qThetaFn (q : ℂ) (-z)) by ring,
    hqns, one_mul]

private lemma inv_complexQPochhammer_self_eq {q : ℂ} (w : ℂ) :
    (QCalculus.complexQPochhammer q q w)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ w) q / TauCeti.qPochhammerInf q q := by
  rw [QCalculus.complexQPochhammer_def, inv_div]

private lemma inv_complexQPochhammer_self_add_one {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (w : ℂ) :
    (1 - q ^ w) / QCalculus.complexQPochhammer q q w =
      1 / QCalculus.complexQPochhammer q q (w - 1) := by
  rw [div_eq_mul_one_div, one_div, inv_complexQPochhammer_self_eq, one_div,
    inv_complexQPochhammer_self_eq]
  have harg : q * q ^ (w - 1) = q ^ w := by
    rw [show w - 1 = (-1 : ℂ) + w by ring, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
    field_simp [hq]
  rw [harg, mul_div_assoc', TauCeti.qPochhammerInf_eq_mul_shift hq1 (q ^ w), mul_comm q (q ^ w)]

/-- Absolute summability of the Ismail--Li bilateral series `ismailLiF` for all
$0 < q < 1$, $z \ne 0$, and $s \in \mathbb{C}$. -/
theorem summable_ismailLiF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s)‖ := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  have hz_norm : ∀ n : ℤ,
      ‖z ^ ((n : ℤ) + s)‖ = (‖z‖ ^ s.re * Real.exp (-z.arg * s.im)) * ‖z‖ ^ n := fun n ↦ by
    rw [Complex.norm_cpow_of_ne_zero hz]
    simp only [Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, zero_add]
    rw [Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_intCast, div_eq_mul_inv,
      ← Real.exp_neg]; ring
  have hq_norm : ∀ n : ℤ,
      ‖(q : ℂ) ^ (((n : ℤ) + s) ^ 2)‖ =
        q ^ (s.re ^ 2 - s.im ^ 2) * q ^ (2 * s.re * (n : ℝ)) * q ^ (n ^ 2) := fun n ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    have hre : (((n : ℤ) + s) ^ 2).re =
        (n : ℝ) ^ 2 + 2 * s.re * (n : ℝ) + (s.re ^ 2 - s.im ^ 2) := by simp [sq]; ring
    have hnsq : (n : ℝ) ^ 2 = ((n ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    rw [hre, Real.rpow_add hq0, Real.rpow_add hq0, hnsq, Real.rpow_intCast]; ring
  set B0 : ℝ := max (q ^ (2 * s.re)) (q ^ (-2 * s.re))
  have h2sr_pos : ∀ m : ℕ, q ^ (2 * s.re * (m : ℝ)) ≤ B0 ^ m := fun m ↦ by
    rw [Real.rpow_mul hq0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hq0 _).le (le_max_left _ _) m
  have h2sr_neg : ∀ m : ℕ, q ^ (2 * s.re * (-((m + 1 : ℕ) : ℤ) : ℝ)) ≤ B0 ^ (m + 1) := fun m ↦ by
    rw [show (2 * s.re * (-((m + 1 : ℕ) : ℤ) : ℝ)) = (-2 * s.re) * ((m + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_mul hq0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hq0 _).le (le_max_right _ _) (m + 1)
  set C0 : ℝ := q ^ (s.re ^ 2 - s.im ^ 2) * (‖z‖ ^ s.re * Real.exp (-z.arg * s.im)) /
    ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖
  have h1 : Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ (m : ℤ) * (q : ℂ) ^ (((m : ℤ) + s) ^ 2) * z ^ ((m : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((m : ℤ) + s)‖ := by
    set K1 : ℝ := (1 + q ^ (1 + s.re)) * Real.exp (q * q ^ (1 + s.re) / (1 - q))
    set C1 : ℝ := C0 * K1
    have hmaj : Summable fun m : ℕ ↦ C1 * ((B0 * ‖z‖) ^ m * q ^ (m * (m - 1))) :=
      (summable_norm_pow_mul_qpow_quad_il (by positivity : 0 ≤ B0 * ‖z‖) hq0 hq1).mul_left C1
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [div_eq_mul_inv, inv_complexQPochhammer_self_eq, norm_mul, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_div, hz_norm, hq_norm,
      show ‖z‖ ^ (m : ℤ) = ‖z‖ ^ m by exact zpow_natCast _ _,
      show q ^ ((m : ℤ) ^ 2) = q ^ (m ^ 2) by exact zpow_natCast _ _]
    have hnorm_w : ‖(q : ℂ) * (q : ℂ) ^ ((m : ℤ) + s)‖ ≤ q ^ (1 + s.re) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      simp only [Complex.add_re, Int.cast_natCast, Complex.natCast_re]
      rw [Real.rpow_add hq0, Real.rpow_natCast]
      have h1s : q ^ (1 + s.re) = q * q ^ s.re := by
        rw [Real.rpow_add hq0, Real.rpow_one]
      rw [h1s]
      calc q * (q ^ m * q ^ s.re) = q ^ m * (q * q ^ s.re) := by ring
        _ ≤ 1 * (q * q ^ s.re) := mul_le_mul_of_nonneg_right
            (pow_le_one₀ hq0.le hq1.le) (by positivity)
        _ = q * q ^ s.re := one_mul _
    have hinf_bd : ‖TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ ((m : ℤ) + s)) (q : ℂ)‖ ≤ K1 := by
      refine (TauCeti.norm_qPochhammerInf_le hqnorm _).trans ?_
      have h1a : ‖1 - (q : ℂ) * (q : ℂ) ^ ((m : ℤ) + s)‖ ≤ 1 + q ^ (1 + s.re) :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hnorm_w])
      have hexp : Real.exp (‖(q : ℂ)‖ * ‖(q : ℂ) * (q : ℂ) ^ ((m : ℤ) + s)‖ / (1 - ‖(q : ℂ)‖)) ≤
          Real.exp (q * q ^ (1 + s.re) / (1 - q)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm_w hq0.le) (by linarith))
      exact mul_le_mul h1a hexp (Real.exp_pos _).le (by positivity)
    have hq_sq : q ^ (m ^ 2) ≤ q ^ (m * (m - 1)) :=
      pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith [Nat.sub_le m 1])
    have h2sr := h2sr_pos m
    calc q ^ (s.re ^ 2 - s.im ^ 2) * q ^ (2 * s.re * (m : ℝ)) * q ^ (m ^ 2) *
          (‖z‖ ^ s.re * Real.exp (-z.arg * s.im) * ‖z‖ ^ m) *
          (‖TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ ((m : ℤ) + s)) (q : ℂ)‖ /
            ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖)
        ≤ q ^ (s.re ^ 2 - s.im ^ 2) * B0 ^ m * q ^ (m * (m - 1)) *
            (‖z‖ ^ s.re * Real.exp (-z.arg * s.im) * ‖z‖ ^ m) *
            (K1 / ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖) := by gcongr
      _ = C1 * ((B0 * ‖z‖) ^ m * q ^ (m * (m - 1))) := by
          dsimp only [C1, C0]; rw [mul_pow]; ring
  have h2 : Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (q : ℂ) ^ (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + s) ^ 2 *
          z ^ (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ)
          (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + s)‖ := by
    set K2 : ℝ := C0 * ‖TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ s) (q : ℂ)‖
    set R2 : ℝ := B0 * ‖z‖⁻¹ * (1 + q ^ s.re)
    have hmaj : Summable fun m : ℕ ↦ K2 * (R2 ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_norm_pow_mul_qpow_half_succ (by positivity : 0 ≤ R2) hq0 hq1)).mul_left K2
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [div_eq_mul_inv, inv_complexQPochhammer_self_eq, norm_mul, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_div, hz_norm, hq_norm,
      zpow_neg, zpow_natCast]
    have hcast : (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + s) = -((m + 1 : ℕ) : ℤ) + s := by
      push_cast; rfl
    rw [hcast]
    have hfac_inf : TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ) + s)) (q : ℂ) =
        TauCeti.qPochhammer ((q : ℂ) ^ (-((m : ℕ) : ℤ) + s)) (q : ℂ) (m + 1) *
          TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ s) (q : ℂ) := by
      have harg1 : (q : ℂ) * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ) + s) =
          (q : ℂ) ^ (-((m : ℕ) : ℤ) + s) := by
        rw [show (-((m + 1 : ℕ) : ℤ) + s) = (-1 : ℂ) + (-((m : ℕ) : ℤ) + s) by push_cast; ring,
          Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
        field_simp [hq_ne]
      have harg2 : (q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ (m + 1) = (q : ℂ) * (q : ℂ) ^ s := by
        rw [← Complex.cpow_natCast (q : ℂ) (m + 1), ← Complex.cpow_add _ _ hq_ne,
          show (-((m : ℕ) : ℤ) + s) + ((m + 1 : ℕ) : ℂ) = 1 + s by push_cast; ring,
          Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
      rw [harg1, TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm _ (m + 1), harg2]
    have hqp_bd : ‖TauCeti.qPochhammer ((q : ℂ) ^ (-((m : ℕ) : ℤ) + s)) (q : ℂ) (m + 1)‖ ≤
        (1 + q ^ s.re) ^ (m + 1) * q ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) := by
      rw [TauCeti.qPochhammer_def, norm_prod]
      have hfac_bd : ∀ j ∈ Finset.range (m + 1),
          ‖1 - (q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ j‖ ≤
            (1 + q ^ s.re) * q ^ (-(((m - j : ℕ) : ℤ))) := fun j hj ↦ by
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow_norm : ‖(q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ j‖ =
            q ^ s.re * q ^ (-(((m - j : ℕ) : ℤ))) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hq0.le]
          simp only [Complex.add_re, Complex.neg_re, Int.cast_natCast, Complex.natCast_re]
          rw [← Real.rpow_natCast q j, ← Real.rpow_add hq0,
            show (-((m : ℝ)) + s.re) + (j : ℝ) = s.re + ((-(((m - j : ℕ) : ℤ)) : ℤ) : ℝ) by
              push_cast [Nat.cast_sub hj_le]; ring,
            Real.rpow_add hq0, Real.rpow_intCast]
        have hqge1 : (1 : ℝ) ≤ q ^ (-(((m - j : ℕ) : ℤ))) := by
          rw [zpow_neg, zpow_natCast]
          exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_le_one₀ hq0.le hq1.le⟩
        calc ‖1 - (q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ j‖
            ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ j‖ := norm_sub_le _ _
          _ = 1 + q ^ s.re * q ^ (-(((m - j : ℕ) : ℤ))) := by rw [norm_one, hpow_norm]
          _ ≤ 1 * q ^ (-(((m - j : ℕ) : ℤ))) + q ^ s.re * q ^ (-(((m - j : ℕ) : ℤ))) := by
              rw [one_mul]; gcongr
          _ = (1 + q ^ s.re) * q ^ (-(((m - j : ℕ) : ℤ))) := by ring
      calc (∏ j ∈ Finset.range (m + 1), ‖1 - (q : ℂ) ^ (-((m : ℕ) : ℤ) + s) * (q : ℂ) ^ j‖)
          ≤ ∏ j ∈ Finset.range (m + 1), ((1 + q ^ s.re) * q ^ (-(((m - j : ℕ) : ℤ)))) := by
            gcongr with j hj; exact hfac_bd j hj
        _ = (1 + q ^ s.re) ^ (m + 1) *
              ∏ j ∈ Finset.range (m + 1), q ^ (-(((m - j : ℕ) : ℤ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = (1 + q ^ s.re) ^ (m + 1) * q ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) := by
            congr 1
            have hbij : (∏ j ∈ Finset.range (m + 1), q ^ (-(((m - j : ℕ) : ℤ)))) =
                ∏ k ∈ Finset.range (m + 1), q ^ (-(k : ℤ)) :=
              Finset.prod_bij (fun j _ ↦ m - j)
                (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
                (fun j₁ hj₁ j₂ hj₂ h ↦ by
                  have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
                (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by
                  have := Finset.mem_range.mp hk; omega), by
                  have := Finset.mem_range.mp hk; omega⟩)
                fun _ _ ↦ rfl
            rw [hbij, Finset.prod_range_succ', Nat.cast_zero, neg_zero, zpow_zero, mul_one]
            exact zpow_neg_tri_prod_il q hq0.ne' m
    have hmul_e1 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
    have hmul_e2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hq_exp : q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2 : ℤ) * q ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) =
        q ^ ((m + 1) * (m + 2) / 2) := by
      rw [← zpow_add₀ hq0.ne', ← zpow_natCast q ((m + 1) * (m + 2) / 2)]
      congr 1
      have hsq : (-((m + 1 : ℕ) : ℤ)) ^ 2 = ((m + 1 : ℕ) : ℤ) ^ 2 := neg_sq _
      rw [hsq]
      have hnat_sum : m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) ^ 2 := by
        have hm2 : m * (m + 1) / 2 * 2 = m * (m + 1) := hmul_e1
        have hm3 : (m + 1) * (m + 2) / 2 * 2 = (m + 1) * (m + 2) := hmul_e2
        have h2 : 2 * (m * (m + 1) / 2 + (m + 1) * (m + 2) / 2) = 2 * (m + 1) ^ 2 := by
          linarith [hm2, hm3, show 2 * (m + 1) ^ 2 = m * (m + 1) + (m + 1) * (m + 2) by ring]
        omega
      have hnat_int : ((m + 1 : ℕ) : ℤ) ^ 2 =
          ((m * (m + 1) / 2 : ℕ) : ℤ) + (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
        exact_mod_cast hnat_sum.symm
      rw [hnat_int]; ring
    rw [hfac_inf, norm_mul]
    have h2sr : q ^ (2 * s.re * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) ≤ B0 ^ (m + 1) := by
      simpa using h2sr_neg m
    calc q ^ (s.re ^ 2 - s.im ^ 2) * q ^ (2 * s.re * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) *
          q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2 : ℤ) *
          (‖z‖ ^ s.re * Real.exp (-z.arg * s.im) * (‖z‖ ^ (m + 1))⁻¹) *
          (‖TauCeti.qPochhammer ((q : ℂ) ^ (-((m : ℕ) : ℤ) + s)) (q : ℂ) (m + 1)‖ *
            ‖TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ s) (q : ℂ)‖ /
            ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖)
        ≤ q ^ (s.re ^ 2 - s.im ^ 2) * B0 ^ (m + 1) * q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2 : ℤ) *
            (‖z‖ ^ s.re * Real.exp (-z.arg * s.im) * (‖z‖ ^ (m + 1))⁻¹) *
            (((1 + q ^ s.re) ^ (m + 1) * q ^ (-((m * (m + 1) / 2 : ℕ) : ℤ))) *
              ‖TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ s) (q : ℂ)‖ /
              ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖) := by gcongr
      _ = K2 * (R2 ^ (m + 1) * (q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2 : ℤ) *
            q ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)))) := by
          dsimp only [K2, C0, R2]; rw [mul_pow, mul_pow, inv_pow]; ring
      _ = K2 * (R2 ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2)) := by rw [hq_exp]
  exact (summable_int_iff_nat _).mpr ⟨h1, h2.congr fun m ↦ by push_cast; rfl⟩

/-- $q$-difference equation for `ismailLiF` (`main.tex` L1065):
$F_q(z; s) - F_q(q z; s) + q z F_q(q^2 z; s) = 0$ for all
$0 < q < 1$, $z \ne 0$, $s \in \mathbb{C}$. -/
theorem ismailLiF_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ismailLiF (q : ℂ) z s - ismailLiF (q : ℂ) ((q : ℂ) * z) s +
      (q : ℂ) * z * ismailLiF (q : ℂ) ((q : ℂ) ^ 2 * z) s = 0 := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  have hs1 : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) *
      z ^ ((n : ℤ) + s) / QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) :=
    (summable_ismailLiF hq0 hq1 hz s).of_norm
  have hs2 : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) *
      ((q : ℂ) * z) ^ ((n : ℤ) + s) / QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) :=
    (summable_ismailLiF hq0 hq1 (mul_ne_zero hq_ne hz) s).of_norm
  have hs3 : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) *
      ((q : ℂ) ^ 2 * z) ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) :=
    (summable_ismailLiF hq0 hq1 (mul_ne_zero (pow_ne_zero 2 hq_ne) hz) s).of_norm
  rw [ismailLiF_def, ismailLiF_def, ismailLiF_def, ← mul_sub,
    mul_left_comm ((q : ℂ) * z) (Complex.exp (Real.pi * Complex.I * s)), ← mul_add,
    ← hs1.tsum_sub hs2, ← tsum_mul_left]
  have hterm_sub : (fun n : ℤ ↦
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) -
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * ((q : ℂ) * z) ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s)) =
      fun n : ℤ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1) := by
    ext n
    rw [cpow_ofReal_pos_mul_b hq0 hz ((n : ℤ) + s),
      show (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
          QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) -
        (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) *
          ((q : ℂ) ^ ((n : ℤ) + s) * z ^ ((n : ℤ) + s)) /
          QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) =
        (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) *
          ((1 - (q : ℂ) ^ ((n : ℤ) + s)) /
            QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s)) by ring,
      inv_complexQPochhammer_self_add_one hq_ne hqnorm ((n : ℤ) + s)]
    ring
  have hs_sub : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1) :=
    hterm_sub ▸ (hs1.sub hs2)
  have hshift : (∑' n : ℤ, (q : ℂ) * z *
      ((-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * ((q : ℂ) ^ 2 * z) ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s))) =
      ∑' n : ℤ, -((-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
        QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1)) := by
    rw [← int_sum_add_const_eq (-1)]
    refine tsum_congr fun n ↦ ?_
    have hq2 : ((q : ℂ) ^ 2 * z) ^ ((n + (-1 : ℤ) : ℤ) + s) =
        (q : ℂ) ^ (2 * ((n : ℤ) + s - 1)) * z ^ ((n : ℤ) + s - 1) := by
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
      have hq2c : ((q ^ 2 : ℝ) : ℂ) = (q : ℂ) ^ 2 := by push_cast; rfl
      have hq2w : ∀ w : ℂ, ((q : ℂ) ^ 2) ^ w = (q : ℂ) ^ (2 * w) := fun w ↦ by
        rw [← hq2c, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq2_pos.ne'),
          Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_log hq2_pos.le,
          ← Complex.ofReal_log hq0.le, Real.log_pow, Nat.cast_ofNat]
        congr 1; push_cast; ring
      rw [show ((n + (-1 : ℤ) : ℤ) : ℂ) + s = (n : ℤ) + s - 1 by push_cast; ring, ← hq2c,
        cpow_ofReal_pos_mul_b hq2_pos hz, hq2c, hq2w]
    have hpow_neg1 : (-1 : ℂ) ^ (n + -1 : ℤ) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_neg_one]; ring
    have hpow_z : z * z ^ ((n : ℤ) + s - 1) = z ^ ((n : ℤ) + s) := by
      rw [show (n : ℤ) + s - 1 = (-1 : ℂ) + ((n : ℤ) + s) by ring, Complex.cpow_add _ _ hz,
        Complex.cpow_neg_one]
      field_simp [hz]
    have hpow_q : (q : ℂ) * (q : ℂ) ^ (((n : ℤ) + s - 1) ^ 2) *
        (q : ℂ) ^ (2 * ((n : ℤ) + s - 1)) = (q : ℂ) ^ (((n : ℤ) + s) ^ 2) := by
      rw [mul_assoc, ← Complex.cpow_add _ _ hq_ne,
        show ((n : ℤ) + s - 1) ^ 2 + 2 * ((n : ℤ) + s - 1) = (-1 : ℂ) + ((n : ℤ) + s) ^ 2 by
          ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
      field_simp [hq_ne]
    rw [hq2, show ((n + (-1 : ℤ) : ℤ) : ℂ) + s = (n : ℤ) + s - 1 by push_cast; ring, hpow_neg1]
    calc (q : ℂ) * z * (-((-1 : ℂ) ^ n) * (q : ℂ) ^ (((n : ℤ) + s - 1) ^ 2) *
            ((q : ℂ) ^ (2 * ((n : ℤ) + s - 1)) * z ^ ((n : ℤ) + s - 1)) /
            QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1))
        = -((-1 : ℂ) ^ n * ((q : ℂ) * (q : ℂ) ^ (((n : ℤ) + s - 1) ^ 2) *
              (q : ℂ) ^ (2 * ((n : ℤ) + s - 1))) * (z * z ^ ((n : ℤ) + s - 1)) /
            QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1)) := by ring
      _ = -((-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
            QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s - 1)) := by
          rw [hpow_q, hpow_z]
  rw [hterm_sub, hshift, ← hs_sub.tsum_add hs_sub.neg]
  simp

/-- Discrete $q$-Kummer representation at $\lambda = -q^{-s}$ (`main.tex` L1052-1055):
$\mathrm{U}_{q,-q^{-s}}^{\mathrm{merom}}(0, 0; z / q) =
(p(z; s) / \theta_q(-z)) \sum_{n=-\infty}^\infty q^{(n+s)^2} z^{n+s} / (q; q)_{n+s}$. -/
theorem uKumMeromDiscrete_lam_s_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z s : ℂ} (hz : z ≠ 0) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k))
    (hnz_pole : qThetaFn (q : ℂ) (-z) ≠ 0) :
    uKumMeromDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (z / (q : ℂ)) =
      (ismailLiMult (q : ℂ) z s / qThetaFn (q : ℂ) (-z)) *
        ∑' n : ℤ, (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
          QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  have hlam : -((q : ℂ) ^ (-s)) ≠ 0 := neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne))
  have hx : z / (q : ℂ) ≠ 0 := div_ne_zero hz hq_ne
  have hx_pole : ∀ k : ℤ, -((q : ℂ) ^ (-s)) / (z / (q : ℂ)) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hprod : (-((q : ℂ) ^ (-s)) / (z / (q : ℂ))) * (-z * (q : ℂ) ^ s) = (q : ℂ) := by
      have hqns : (q : ℂ) ^ (-s) * (q : ℂ) ^ s = 1 := by
        rw [← Complex.cpow_add _ _ hq_ne, neg_add_cancel, Complex.cpow_zero]
      field_simp [hq_ne, hz]
      linear_combination hqns
    rw [hk] at hprod
    refine hz_pole (1 - k) ?_
    rw [zpow_sub₀ hq_ne, zpow_one]
    have hqk_ne : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero k hq_ne
    field_simp [hqk_ne]
    linear_combination -hprod
  have hmain := uKumMeromDiscrete_zero_zero hq0 hq1 hlam hx hs_pole hx_pole
  have hlam_div : -(q : ℂ) / (-((q : ℂ) ^ (-s))) = (q : ℂ) ^ (1 + s) := by
    rw [neg_div_neg_eq, div_eq_mul_inv, ← Complex.cpow_neg, neg_neg,
      Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hx_arg : (q : ℂ) ^ 2 * (z / (q : ℂ)) / (-((q : ℂ) ^ (-s))) ^ 2 =
      (q : ℂ) * z * (q : ℂ) ^ (2 * s) := by
    have hq2s : (-((q : ℂ) ^ (-s))) ^ 2 * (q : ℂ) ^ (2 * s) = 1 := by
      rw [neg_sq, sq, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
        show -s + -s + 2 * s = 0 by ring, Complex.cpow_zero]
    calc (q : ℂ) ^ 2 * (z / (q : ℂ)) / (-((q : ℂ) ^ (-s))) ^ 2
        = (q : ℂ) * z * (1 / (-((q : ℂ) ^ (-s))) ^ 2) := by field_simp [hq_ne]
      _ = (q : ℂ) * z * (q : ℂ) ^ (2 * s) := by
          rw [← hq2s]; field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)]
  have hth_eq : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s)) / (z / (q : ℂ))) =
      qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s) := by
    have hqns : (q : ℂ) ^ (-s) * (q : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ hq_ne, neg_add_cancel, Complex.cpow_zero]
    have harg : -((q : ℂ) ^ (-s)) / (z / (q : ℂ)) = (q : ℂ) / (-z * (q : ℂ) ^ s) :=
      calc -((q : ℂ) ^ (-s)) / (z / (q : ℂ))
          = -((q : ℂ) ^ (-s)) * (q : ℂ) / z := div_div_eq_mul_div _ _ _
        _ = -((q : ℂ) ^ (-s) * (q : ℂ) ^ s) * (q : ℂ) / (z * (q : ℂ) ^ s) := by
            field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)]
        _ = (q : ℂ) / (-z * (q : ℂ) ^ s) := by rw [hqns]; ring
    rw [harg, qThetaFn_q_div hqnorm hq_ne (mul_ne_zero (neg_ne_zero.mpr hz)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)))]
  have htriple : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        TauCeti.qPochhammerInf ((q : ℂ) ^ (-s)) (q : ℂ) *
        TauCeti.qPochhammerInf ((q : ℂ) ^ (1 + s)) (q : ℂ) := by
    rw [qThetaFn_def, neg_neg, TauCeti.qTheta_eq_qPochhammerInf_mul hqnorm ((q : ℂ) ^ (-s)),
      ← mul_assoc]
    congr 1
    rw [← Complex.cpow_neg, neg_neg, Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hth_s_ne : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) ≠ 0 :=
    qThetaFn_ne_zero hqnorm hlam hs_pole
  have hth_zs_ne : qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s) ≠ 0 :=
    qThetaFn_ne_zero hqnorm
      (mul_ne_zero (neg_ne_zero.mpr hz) (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne))) hz_pole
  have hqpi_ne : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm
  have hq1s_pole : ∀ k : ℤ, (q : ℂ) ^ (1 + s) ≠ (q : ℂ) ^ k := fun k hk ↦
    hs_pole (1 - k) (by
      rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one] at hk
      have h1 : (q : ℂ) ^ s * (q : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ hq_ne, add_neg_cancel, Complex.cpow_zero]
      have hqs : (q : ℂ) ^ (-s) = (q : ℂ) ^ (1 - k) := by
        calc (q : ℂ) ^ (-s)
            = (q : ℂ) ^ (-s) * ((q : ℂ) * (q : ℂ) ^ s * ((q : ℂ) ^ k)⁻¹) := by
                rw [hk, mul_inv_cancel₀ (zpow_ne_zero k hq_ne), mul_one]
          _ = (q : ℂ) * ((q : ℂ) ^ s * (q : ℂ) ^ (-s)) * ((q : ℂ) ^ k)⁻¹ := by ring
          _ = (q : ℂ) * ((q : ℂ) ^ k)⁻¹ := by rw [h1, mul_one]
          _ = (q : ℂ) ^ (1 - k) := by rw [zpow_sub₀ hq_ne, zpow_one, div_eq_mul_inv]
      rw [hqs])
  have hq1s_inf_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ (1 + s)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hq1s_pole (-(k : ℤ)) (by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq_ne]; linear_combination hk)
  have hqms_inf_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ (-s)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hs_pole (-(k : ℤ)) (by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq_ne]
      linear_combination -hk)
  have hth_nz_eq : ismailLiMult (q : ℂ) z s / qThetaFn (q : ℂ) (-z) =
      (q : ℂ) ^ (-(s ^ 2)) * z ^ (-s) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 2 /
        (qThetaFn (q : ℂ) (-((q : ℂ) ^ (-s))) * qThetaFn (q : ℂ) (-z * (q : ℂ) ^ s)) := by
    rw [ismailLiMult_def]; field_simp [hnz_pole, hth_s_ne, hth_zs_ne]
  rw [hmain, hlam_div, hx_arg, hth_eq, neg_neg, qPsi02Zero_def, div_eq_mul_inv, mul_comm,
    hth_nz_eq, htriple, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hq1sn_inf_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ (1 + s) * (q : ℂ) ^ n) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hq1s_pole (-(n + (k : ℤ))) (by
      rw [zpow_neg, zpow_add₀ hq_ne, zpow_natCast]
      field_simp [zpow_ne_zero n hq_ne, pow_ne_zero k hq_ne]; linear_combination hk)
  have hqpi_int := qPochhammerInt_eq_complexQPochhammer
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)) hq_ne hqnorm hq1sn_inf_ne
  rw [hqpi_int, QCalculus.complexQPochhammer_def, QCalculus.complexQPochhammer_def,
    Complex.cpow_intCast]
  have hshift_q : (q : ℂ) ^ (1 + s) * (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ ((n : ℤ) + s) := by
    rw [← Complex.cpow_intCast (q : ℂ) n, ← Complex.cpow_add _ _ hq_ne,
      show (1 + s) + (n : ℂ) = 1 + ((n : ℤ) + s) by ring,
      Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  rw [hshift_q]
  have hqn2_pow : ((q : ℂ) * z * (q : ℂ) ^ (2 * s)) ^ n =
      (q : ℂ) ^ n * z ^ n * (q : ℂ) ^ (2 * (n : ℂ) * s) := by
    rw [mul_zpow, mul_zpow, cpow_zpow_eq hq_ne (2 * s) n]
    congr 1; congr 1; ring
  have hq_exp' : (q : ℂ) ^ (-(s ^ 2)) * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) =
      (q : ℂ) ^ (n * (n - 1)) * (q : ℂ) ^ n * (q : ℂ) ^ (2 * (n : ℂ) * s) := by
    rw [← Complex.cpow_intCast (q : ℂ) (n * (n - 1)), ← Complex.cpow_intCast (q : ℂ) n,
      ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
    congr 1; push_cast; ring
  have hz_exp' : z ^ (-s) * z ^ ((n : ℤ) + s) = z ^ n := by
    rw [← Complex.cpow_intCast z n, ← Complex.cpow_add _ _ hz]
    congr 1; ring
  have hqsn_ne : TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ ((n : ℤ) + s)) (q : ℂ) ≠ 0 := by
    rwa [← hshift_q]
  rw [hqn2_pow,
    show (q : ℂ) ^ (n * (n - 1)) * ((q : ℂ) ^ n * z ^ n * (q : ℂ) ^ (2 * (n : ℂ) * s)) =
      ((q : ℂ) ^ (n * (n - 1)) * (q : ℂ) ^ n * (q : ℂ) ^ (2 * (n : ℂ) * s)) * z ^ n by ring,
    ← hq_exp', ← hz_exp']
  field_simp [hq1s_inf_ne, hqms_inf_ne, hqpi_ne, hth_zs_ne, hqsn_ne]

/-- Discrete $q$-Kummer representation at $\lambda = -q^{-s}$ (`main.tex` L1052-1055) directly
for `uKumDiscrete`:
$\mathrm{U}_{q,-q^{-s}}(0, 0; z / q) =
(p(z; s) / \theta_q(-z)) \sum_{n=-\infty}^\infty q^{(n+s)^2} z^{n+s} / (q; q)_{n+s}$. -/
theorem uKumDiscrete_lam_s_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z s : ℂ} (hz : z ≠ 0) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k))
    (hnz_pole : qThetaFn (q : ℂ) (-z) ≠ 0) :
    uKumDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (z / (q : ℂ)) =
      (ismailLiMult (q : ℂ) z s / qThetaFn (q : ℂ) (-z)) *
        ∑' n : ℤ, (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
          QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) := by
  rw [← uKumMeromDiscrete_eq_uKumDiscrete]
  exact uKumMeromDiscrete_lam_s_eq_tsum hq0 hq1 hz hs_pole hz_pole hnz_pole

/-- Exact Ismail--Li discrete $q$-Kummer identity (`main.tex` L1056) in the upper half-plane
$0 < \mathrm{Im}(z)$ (where $\log(z e^{-\pi i}) = \log z - \pi i$):
$\mathrm{U}_{q,-q^{-s}}^{\mathrm{merom}}(0, 0; z / q) =
(p(z; s) / \theta_q(-z)) F_q(z e^{-\pi i}; s)$. -/
theorem uKumMeromDiscrete_lam_s_eq_ismailLi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z s : ℂ} (hz_im : 0 < z.im) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k))
    (hnz_pole : qThetaFn (q : ℂ) (-z) ≠ 0) :
    uKumMeromDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (z / (q : ℂ)) =
      (ismailLiMult (q : ℂ) z s / qThetaFn (q : ℂ) (-z)) *
        ismailLiF (q : ℂ) (z * Complex.exp (-Real.pi * Complex.I)) s := by
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  have hsin : 0 < Real.sin z.arg := by
    have h1 := Complex.norm_mul_sin_arg z
    rw [← h1] at hz_im
    exact (mul_pos_iff.mp hz_im).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (not_lt.mpr (norm_nonneg z)))
  have harg_pos : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have hneg_nn : 0 ≤ -z.arg := neg_nonneg.mpr hle
    have hneg_pi : -z.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg z]
    have hsin_le : Real.sin z.arg ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn hneg_pi
      rw [Real.sin_neg] at this; linarith
    linarith
  have harg_lt : z.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi z) fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
  have hlog : Complex.log (z * Complex.exp (-Real.pi * Complex.I)) =
      Complex.log z - Real.pi * Complex.I := by
    have hexp_eq : Complex.exp (Complex.log z - Real.pi * Complex.I) =
        z * Complex.exp (-Real.pi * Complex.I) := by
      rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hz, ← neg_mul]
    rw [← hexp_eq]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
  have hzw : z * Complex.exp (-Real.pi * Complex.I) ≠ 0 :=
    mul_ne_zero hz (Complex.exp_ne_zero _)
  have hpow : ∀ n : ℤ,
      Complex.exp (Real.pi * Complex.I * s) *
          ((-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + s) ^ 2) *
            (z * Complex.exp (-Real.pi * Complex.I)) ^ ((n : ℤ) + s) /
            QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s)) =
        (q : ℂ) ^ (((n : ℤ) + s) ^ 2) * z ^ ((n : ℤ) + s) /
          QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + s) := fun n ↦ by
    rw [Complex.cpow_def_of_ne_zero hzw, Complex.cpow_def_of_ne_zero hz, hlog,
      sub_mul, Complex.exp_sub]
    have hexp_pi : Complex.exp (Real.pi * Complex.I * ((n : ℤ) + s)) =
        (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * s) := by
      rw [mul_add, Complex.exp_add, mul_comm (Real.pi * Complex.I) (n : ℂ),
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hexp_pi]
    have h_exp_ne : Complex.exp (Real.pi * Complex.I * s) ≠ 0 := Complex.exp_ne_zero _
    have hm1_ne : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    field_simp [h_exp_ne, hm1_ne]
  rw [uKumMeromDiscrete_lam_s_eq_tsum hq0 hq1 hz hs_pole hz_pole hnz_pole, ismailLiF_def]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ (hpow n).symm

/-- Exact Ismail--Li discrete $q$-Kummer identity (`main.tex` L1056) directly for
`uKumDiscrete` in the upper half-plane $0 < \mathrm{Im}(z)$:
$\mathrm{U}_{q,-q^{-s}}(0, 0; z / q) =
(p(z; s) / \theta_q(-z)) F_q(z e^{-\pi i}; s)$. -/
theorem uKumDiscrete_lam_s_eq_ismailLi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z s : ℂ} (hz_im : 0 < z.im) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, -z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k))
    (hnz_pole : qThetaFn (q : ℂ) (-z) ≠ 0) :
    uKumDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (z / (q : ℂ)) =
      (ismailLiMult (q : ℂ) z s / qThetaFn (q : ℂ) (-z)) *
        ismailLiF (q : ℂ) (z * Complex.exp (-Real.pi * Complex.I)) s := by
  rw [← uKumMeromDiscrete_eq_uKumDiscrete]
  exact uKumMeromDiscrete_lam_s_eq_ismailLi hq0 hq1 hz_im hs_pole hz_pole hnz_pole

/-- Specialization at $s = 0$ (`main.tex` L1075):
$F_q(z; 0) = \sum_{n=0}^\infty \frac{q^{n^2} (-z)^n}{(q; q)_n}$ (Ramanujan's entire function). -/
theorem ismailLiF_zero_eq_ramanujan {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    ismailLiF (q : ℂ) z 0 =
      ∑' n : ℕ, (q : ℂ) ^ (n ^ 2) * (-z) ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  have hqnorm := q_norm_lt_one_b hq0 hq1
  have hq_ne := q_ne_zero_b hq0
  let G : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) + (0 : ℂ)) ^ 2) *
    z ^ ((n : ℤ) + (0 : ℂ)) / QCalculus.complexQPochhammer (q : ℂ) (q : ℂ) ((n : ℤ) + (0 : ℂ))
  have hsum : Summable G := (summable_ismailLiF hq0 hq1 hz 0).of_norm
  have hneg_zero : ∀ j : ℤ, j < -(0 : ℤ) → G j = 0 := fun j hj ↦ by
    have hm : ∃ m : ℕ, j = -((m + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    dsimp only [G]
    have hqpi0 : TauCeti.qPochhammerInf
        ((q : ℂ) * (q : ℂ) ^ (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (0 : ℂ))) (q : ℂ) = 0 := by
      rw [add_zero, Complex.cpow_intCast, zpow_neg, zpow_natCast]
      have harg : (q : ℂ) * (((q : ℂ) ^ (m + 1))⁻¹) = ((q : ℂ) ^ m)⁻¹ := by
        rw [pow_succ']; field_simp [hq_ne]
      rw [harg, TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm _ m,
        inv_mul_cancel₀ (pow_ne_zero m hq_ne), TauCeti.qPochhammerInf_one_left, mul_zero]
    rw [div_eq_mul_inv, inv_complexQPochhammer_self_eq, hqpi0, zero_div, mul_zero]
  rw [ismailLiF_def, mul_zero, Complex.exp_zero, one_mul]
  change (∑' n : ℤ, G n) = _
  rw [← ((TauCeti.hasSum_int_iff_natCast_sub (k := 0) hneg_zero).mp hsum.hasSum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]
  rw [sub_zero, add_zero, Int.cast_natCast, Complex.cpow_natCast, zpow_natCast,
    show (q : ℂ) ^ ((n : ℂ) ^ 2) = (q : ℂ) ^ (n ^ 2) by
      rw [show ((n : ℂ) ^ 2) = (((n ^ 2 : ℕ) : ℂ)) by push_cast; rfl, Complex.cpow_natCast],
    QCalculus.complexQPochhammer_natCast_of_norm_lt_one hqnorm hqnorm n, neg_pow z n]
  ring

end IsmailLi

end Papers.arxiv_2611_12688
