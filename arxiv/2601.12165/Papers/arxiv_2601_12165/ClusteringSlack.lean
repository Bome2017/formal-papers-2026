module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ObservableWordBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpened Irreducible Cylinder Decay and Universal Slack (`1 ≤ q`)

Formalization of two sharpened exponential bounds on `‖cylIrredWavefn q γ b‖²` valid for **all**
`1 ≤ q`, `1 ≤ N`, and `0 < C_q(γ)`:
- `norm_sq_cylIrredWavefn_extra_decay_le`: extra `-(1/4) D` decay rate from `4 M ≤ 3 D²`
  (`π(√(2/3) - 1/√2) - 0.04 > 1/4`), yielding `norm_cylWavefn_sub_cylWavefnAB_extra_le` so that the
  polynomial prefactor `d^{3/2}` in Corollary 4.3 is absorbed at large `d` without reducing the
  clustering rate `C_q(γ) / 6` in Theorem 1.6.
- `norm_sq_cylIrredWavefn_universal_slack_le`: unified `-(6/5)(N - 1)` particle-count slack for all
  `1 ≤ q`, combining `q ≥ 2` slack (`-(3/2)(N - 1)`) with `q = 1` Pauli strict-monotonicity
  compression (`λ_k - (b_0 + k)`), together with `three_mul_exp_neg_six_fifths_le_one`
  (`3 * exp(-6/5) ≤ 1`) driving Lemma 4.5 for both fermions and bosons.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate ENNReal

section EnhancedIrreducibleBounds

private lemma irred_term_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) {b lam : OrdPartition N}
    (hdom : lam ⪯ rootPart q N b) (hirr : isIrreducible q b lam) :
    Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 / (lam.occFact : ℝ) ≤
      Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (irredSegLen q b : ℝ) +
        ((N : ℝ) - 1) * cylCoeffConst q) := by
  have hx_pos : 0 < 1 - Real.exp (-(4 * (q : ℝ) + 1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hw_sq : ‖wCoeff q b lam‖ ^ 2 ≤
      Real.exp (2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam) /
        (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (abs_wCoeff_le q hN b lam) 2
    rw [div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (N - 1) 2] at hpow
    simpa [← mul_assoc] using hpow
  have hden_eq :
      1 / (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) =
        Real.exp (((N : ℝ) - 1) * cylCoeffConst q) := by
    have hexp_log : (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) =
        Real.exp (((2 * (N - 1) : ℕ) : ℝ) * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1)))) := by
      conv_lhs => rw [← Real.exp_log hx_pos, ← Real.exp_nat_mul]
    rw [hexp_log, one_div, ← Real.exp_neg, cylCoeffConst_def, Nat.cast_mul, Nat.cast_sub hN]
    congr 1; push_cast; ring
  have hocc : (1 : ℝ) ≤ (lam.occFact : ℝ) := by exact_mod_cast lam.occFact_pos
  have hterm_le :
      Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 /
          (lam.occFact : ℝ) ≤
        Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ) +
          2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam + ((N : ℝ) - 1) * cylCoeffConst q) := by
    calc Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 / (lam.occFact : ℝ)
        ≤ Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 :=
          div_le_self (by positivity) hocc
      _ ≤ Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) *
            (Real.exp (2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam) /
              (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1))) :=
          mul_le_mul_of_nonneg_left hw_sq (Real.exp_pos _).le
      _ = Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ) +
            2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam + ((N : ℝ) - 1) * cylCoeffConst q) := by
          rw [div_eq_mul_one_div, hden_eq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine hterm_le.trans (Real.exp_le_exp.mpr ?_)
  have hD_int : (irredSegLen q b : ℤ) ≤ deltaWeight q b lam := by
    have hd := deltaWeight_irred_ge hq hN hdom hirr
    rw [irredSegLen_def, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN,
      Nat.cast_sub b.headVal_le_lastVal]
    exact hd
  have hD_real : (irredSegLen q b : ℝ) ≤ (deltaWeight q b lam : ℝ) := by exact_mod_cast hD_int
  have hΓ_le : 2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam ≤
      2 * (4 * (q : ℝ) + 1) * (deltaWeight q b lam : ℝ) :=
    mul_le_mul_of_nonneg_left (gammaWeight_le_deltaWeight hq hdom) (by positivity)
  have hΔ_le : (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (irredSegLen q b : ℝ) ≤
      (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (deltaWeight q b lam : ℝ) :=
    mul_le_mul_of_nonneg_left hD_real (sub_nonneg.mpr hγ)
  linarith

private lemma four_mul_M_le_three_sq_D' {q N B : ℕ} (hq : 1 ≤ q) (hN : 2 ≤ N)
    (hnot : ¬ (q = 1 ∧ N = 2 ∧ B = 0)) :
    4 * (q * N * (N - 1) / 2 + (N - 1) * B) ≤ 3 * (q * (N - 1) + B) ^ 2 := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  simp only [Nat.add_sub_cancel]
  have hdiv : 4 * (q * (K + 1) * K / 2 + K * B) ≤ 2 * (q * (K + 1) * K) + 4 * K * B := by
    have h2 := Nat.mul_div_le (q * (K + 1) * K) 2
    rw [mul_assoc 4 K B]; omega
  refine hdiv.trans ?_
  by_cases hq1 : q = 1
  · subst hq1
    by_cases hK1 : K = 1
    · subst hK1
      have hB : 1 ≤ B := by by_contra! h0; exact hnot ⟨rfl, rfl, by omega⟩
      nlinarith
    · have hK2 : 2 ≤ K := by omega
      nlinarith
  · have hq2 : 2 ≤ q := by omega
    have haux : 2 * (K + 1) ≤ 3 * q * K := by nlinarith
    have hmul : 2 * (q * (K + 1) * K) ≤ 3 * q ^ 2 * K ^ 2 := by
      calc 2 * (q * (K + 1) * K) = q * K * (2 * (K + 1)) := by ring
        _ ≤ q * K * (3 * q * K) := Nat.mul_le_mul_left _ haux
        _ = 3 * q ^ 2 * K ^ 2 := by ring
    nlinarith

/-- Sharpened irreducible cylinder norm-square bound with `+(1/4)` decay rate bonus (`1 ≤ q`,
`1 ≤ N`, `0 < C_q(γ)`), exploiting `π(√(2/3) - 1/√2) - 0.04 > 1/4`. -/
theorem norm_sq_cylIrredWavefn_extra_decay_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤
      Real.exp (-(cylDecayRate q γ + 1 / 4) * (irredSegLen q b : ℝ)) := by
  have hγ2 := (cylDecayRate_pos_imp hq hγ).le
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [irredCoeffSqSum_length_one hq γ b, irredSegLen_length_one]; simp
  by_cases hspec : q = 1 ∧ N = 2 ∧ b.lastVal = b.headVal
  · rcases hspec with ⟨rfl, rfl, hb⟩
    have hem : IsEmpty
        { lam : OrdPartition 2 // lam ⪯ rootPart 1 2 b ∧ isIrreducible 1 b lam } := by
      refine ⟨fun ⟨lam, hdom, hirr⟩ ↦ ?_⟩
      have hb01 : b 1 = b 0 := by
        have hl := b.lastVal_of_pos (by decide : 0 < 2)
        have hh := b.headVal_of_pos (by decide : 0 < 2)
        rw [hl, hh] at hb; exact hb
      have hhead : b 0 ≤ lam 0 := by
        have h0 := domLE_headVal_le hdom
        rw [(rootPart 1 2 b).headVal_of_pos (by decide), lam.headVal_of_pos (by decide)] at h0
        simpa [rootPart_apply] using h0
      have hmono : lam 0 ≤ lam 1 := lam.monotone (by decide : (0 : Fin 2) ≤ 1)
      have hwt : lam 0 + lam 1 = b 0 + (1 + b 1) := by
        simpa [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply] using hdom.1
      have hlam0 : lam 0 = rootPart 1 2 b 0 := by
        simp only [rootPart_apply, one_mul, Fin.val_zero, zero_add]; omega
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by
        ext j; fin_cases j <;> simp
      have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), lam j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), rootPart 1 2 b j := by
        rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, hlam0]
      exact hirr 1 ((hasRenewalAt_iff_prefixSum_eq hdom le_rfl (by decide : 1 < 2)).mpr hpre)
    rw [irredCoeffSqSum_def, Fintype.sum_empty]; exact (Real.exp_pos _).le
  have hnot : ¬ (q = 1 ∧ N = 2 ∧ b.lastVal - b.headVal = 0) := fun ⟨hq1, hN2', hB0⟩ ↦
    hspec ⟨hq1, hN2', by have := b.headVal_le_lastVal; omega⟩
  let D : ℝ := (irredSegLen q b : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hsum_term : irredCoeffSqSum q γ b ≤
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) *
        Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) := by
    rw [irredCoeffSqSum_def]
    calc ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
          Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ)
      _ ≤ ∑ _lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) :=
          Finset.sum_le_sum fun lam _ ↦ irred_term_le hq hN hγ2 lam.2.1 lam.2.2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  let M : ℕ := q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal)
  have hM_le_real : 2 * (M : ℝ) / 3 ≤ (D / Real.sqrt 2) ^ 2 := by
    have hM_nat : 4 * M ≤ 3 * irredSegLen q b ^ 2 := by
      rw [irredSegLen_def]; exact four_mul_M_le_three_sq_D' hq hN2 hnot
    have hcast : 4 * (M : ℝ) ≤ 3 * D ^ 2 := by dsimp [D]; exact_mod_cast hM_nat
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hsqrt_le : Real.sqrt (2 * (M : ℝ) / 3) ≤ D / Real.sqrt 2 :=
    (Real.sqrt_le_sqrt hM_le_real).trans_eq
      (Real.sqrt_sq (div_nonneg hD_nn (Real.sqrt_nonneg _)))
  have hinj : Function.Injective
      (fun x : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
        (⟨x.1, x.2.1⟩ : { lam : OrdPartition N // lam ⪯ rootPart q N b })) :=
    fun _ _ h ↦ Subtype.ext
      (congrArg (fun y : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦ y.1) h)
  have hcard_exp :
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) ≤
        Real.exp (Real.pi * (D / Real.sqrt 2)) :=
    ((Nat.cast_le.mpr ((Fintype.card_le_of_injective _ hinj).trans
      (card_domLE_rootPart_le q N b))).trans (Nat.Partition.card_partition_le_exp M)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le))
  have hcomb : irredCoeffSqSum q γ b ≤
      Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q +
        Real.pi * (D / Real.sqrt 2)) := by
    refine hsum_term.trans ?_
    calc (Fintype.card _ : ℝ) * Real.exp _
      _ ≤ Real.exp (Real.pi * (D / Real.sqrt 2)) *
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  rw [cylDecayRate_eq_add_cylCoeffConst]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN1_le_D : (N : ℝ) - 1 ≤ D := by
    have h1 : N - 1 ≤ irredSegLen q b :=
      (Nat.le_mul_of_pos_left (N - 1) hq).trans (q_mul_pred_le_irredSegLen q b)
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ D := by dsimp [D]; exact_mod_cast h1
    rwa [Nat.cast_sub hN, Nat.cast_one] at h2
  have hDq_le_D : D / (q : ℝ) ≤ D := div_le_self hD_nn hqR
  have hc_le : cylCoeffConst q ≤ 0.02 :=
    (cylCoeffConst_antitone_on hq).trans cylCoeffConst_one_lt.le
  have hc_term : ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q ≤ 0.04 * D := by
    have hsumD : (N : ℝ) - 1 + D / (q : ℝ) ≤ 2 * D := by linarith
    calc ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q
      _ ≤ (2 * D) * 0.02 := mul_le_mul hsumD hc_le (cylCoeffConst_pos q).le (by positivity)
      _ = 0.04 * D := by ring
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hs23 : (0.816 : ℝ) < Real.sqrt (2 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2 : (1.414 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv_s2 : 1 / Real.sqrt 2 < 0.708 :=
    (one_div_lt_one_div_of_lt (by norm_num) hs2).trans (by norm_num)
  have hgap : (0.29 : ℝ) ≤ Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) := by nlinarith
  have hgapD : (0.29 : ℝ) * D ≤ Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) * D :=
    mul_le_mul_of_nonneg_right hgap hD_nn
  have hdiff_id :
      -(γ ^ 2 - 2 * (4 * (q : ℝ) + 1) + cylCoeffConst q / (q : ℝ) - Real.pi * Real.sqrt (2 / 3) +
          1 / 4) * (irredSegLen q b : ℝ) -
        (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q +
          Real.pi * (D / Real.sqrt 2)) =
        Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) * D - (1 / 4) * D -
          ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q := by
    dsimp [D]; ring
  linarith

/-- Universal `-(6/5)(N - 1)` particle-count slack for irreducible cylinder states (`1 ≤ q`,
`1 ≤ N`, `0 < C_q(γ)`), unifying `q ≥ 2` (`-(3/2)(N - 1)`) and `q = 1` (Pauli strict-monotonicity
compression `lam_k - (b_0 + k)`). -/
theorem norm_sq_cylIrredWavefn_universal_slack_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (6 / 5 : ℝ) * ((N : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [norm_sq_cylIrredWavefn_length_one hq γ b, irredSegLen_length_one]; simp
  rcases eq_or_lt_of_le hq with rfl | hq2
  · -- Fermionic `q = 1` case via `StrictMono` shift `i ↦ lam i - (b.headVal + i)`.
    classical
    have hγ2 := (cylDecayRate_pos_imp le_rfl hγ).le
    rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum, irredCoeffSqSum_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun lam : { lam : OrdPartition N // lam ⪯ rootPart 1 N b ∧ isIrreducible 1 b lam } ↦
          StrictMono lam.1)]
    have hzero_nsm : ∑ lam ∈ Finset.univ.filter
          (fun lam : { lam : OrdPartition N // lam ⪯ rootPart 1 N b ∧ isIrreducible 1 b lam } ↦
            ¬ StrictMono lam.1),
          Real.exp (-(γ ^ 2) * (deltaWeight 1 b lam.1 : ℝ)) * ‖wCoeff 1 b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ) = 0 :=
      Finset.sum_eq_zero fun lam hlam ↦ by
        rw [wCoeff_eq_zero_of_odd_not_strictMono odd_one (Finset.mem_filter.mp hlam).2]; simp
    rw [hzero_nsm, add_zero]
    let K : ℝ := (N : ℝ) - 1
    let B : ℝ := ((b.lastVal - b.headVal : ℕ) : ℝ)
    let D : ℝ := (irredSegLen 1 b : ℝ)
    have hK_nn : 0 ≤ K := sub_nonneg.mpr (by exact_mod_cast hN)
    have hB_nn : 0 ≤ B := Nat.cast_nonneg _
    have hD_eq : D = K + B := by
      simp only [D, irredSegLen_def, one_mul, K, B, Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
    let filt_sm := Finset.univ.filter
      (fun lam : { lam : OrdPartition N // lam ⪯ rootPart 1 N b ∧ isIrreducible 1 b lam } ↦
        StrictMono lam.1)
    have hsum_term : ∑ lam ∈ filt_sm,
          Real.exp (-(γ ^ 2) * (deltaWeight 1 b lam.1 : ℝ)) * ‖wCoeff 1 b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ) ≤
        (filt_sm.card : ℝ) *
          Real.exp (-(γ ^ 2 - 2 * (4 * (1 : ℝ) + 1)) * D + K * cylCoeffConst 1) := by
      calc ∑ lam ∈ filt_sm, _
        _ ≤ ∑ _lam ∈ filt_sm,
              Real.exp (-(γ ^ 2 - 2 * (4 * (1 : ℝ) + 1)) * D + K * cylCoeffConst 1) :=
            Finset.sum_le_sum fun lam _ ↦ by
              simpa [D, K] using irred_term_le le_rfl hN hγ2 lam.2.1 lam.2.2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    let w' : ℕ := ∑ i : Fin N, (b i - b.headVal)
    have hlb_lam : ∀ {lam : OrdPartition N}, lam ⪯ rootPart 1 N b → StrictMono lam →
        ∀ i : Fin N, b.headVal + i.1 ≤ lam i := by
      intro lam hdom hsm ⟨m, hm⟩
      induction m with
      | zero =>
        have h0 := domLE_headVal_le hdom
        rw [(rootPart 1 N b).headVal_of_pos (by omega), lam.headVal_of_pos (by omega)] at h0
        rw [b.headVal_of_pos (by omega)]
        simpa [rootPart_apply] using h0
      | succ m ih =>
        have hlt := hsm (show (⟨m, by omega⟩ : Fin N) < ⟨m + 1, hm⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have hprev := ih (by omega)
        dsimp only at hprev ⊢; omega
    have hmono_sub : ∀ {lam : OrdPartition N} (hdom : lam ⪯ rootPart 1 N b)
        (hsm : StrictMono lam),
        Monotone (fun i : Fin N ↦ lam i - (b.headVal + i.1)) := by
      intro lam hdom hsm i j hij
      have hstep : ∀ (r d : ℕ) (hrd : r + d < N),
          lam ⟨r, by omega⟩ + d ≤ lam ⟨r + d, hrd⟩ := by
        intro r d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hrd
          have h1 := ih (by omega)
          have h2 := hsm (show (⟨r + d, by omega⟩ : Fin N) < ⟨r + (d + 1), hrd⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          omega
      have hij' : i.1 ≤ j.1 := hij
      have hd := hstep i.1 (j.1 - i.1) (by have := j.isLt; omega)
      have hj_eq : (⟨i.1 + (j.1 - i.1), by have := j.isLt; omega⟩ : Fin N) = j :=
        Fin.ext (by dsimp; omega)
      have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
      rw [hj_eq, hi_eq] at hd
      have hli := hlb_lam hdom hsm i
      have hlj := hlb_lam hdom hsm j
      dsimp only; omega
    have hinj_w : Function.Injective (fun x : { x // x ∈ filt_sm } ↦
        (⟨⟨fun i ↦ x.1.1 i - (b.headVal + i.1),
            hmono_sub x.1.2.1 (Finset.mem_filter.mp x.2).2⟩, by
          have hsm := (Finset.mem_filter.mp x.2).2
          have h1 : ∑ i : Fin N, (x.1.1 i - (b.headVal + i.1)) +
              ∑ i : Fin N, (b.headVal + i.1) = x.1.1.weight := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hlb_lam x.1.2.1 hsm i)
          have h2 : w' + ∑ i : Fin N, (b.headVal + i.1) = (rootPart 1 N b).weight := by
            dsimp only [w']
            rw [← Finset.sum_add_distrib, OrdPartition.weight_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbi := b.headVal_le i
            simp only [rootPart_apply, one_mul]; omega
          have hwx : x.1.1.weight = (rootPart 1 N b).weight := x.1.2.1.1
          change ∑ i : Fin N, (x.1.1 i - (b.headVal + i.1)) = w'
          omega⟩ : { nu : OrdPartition N // nu.weight = w' })) := by
      rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ h
      refine Subtype.ext (Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_)))
      have hi : l₁.1 i - (b.headVal + i.1) = l₂.1 i - (b.headVal + i.1) :=
        congrArg (fun z : { nu : OrdPartition N // nu.weight = w' } ↦ z.1 i) h
      have hl₁ := hlb_lam l₁.2.1 (Finset.mem_filter.mp h₁).2 i
      have hl₂ := hlb_lam l₂.2.1 (Finset.mem_filter.mp h₂).2 i
      change l₁.1 i = l₂.1 i
      omega
    let M' : ℕ := (N - 1) * (b.lastVal - b.headVal)
    have hw'_le : w' ≤ M' := by
      obtain ⟨M0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      dsimp only [w', M']
      rw [Fin.sum_univ_succ, b.headVal_of_pos (Nat.succ_pos M0)]
      simp only [show (⟨0, Nat.succ_pos M0⟩ : Fin (M0 + 1)) = 0 from rfl, Nat.sub_self, zero_add]
      calc ∑ i : Fin M0, (b i.succ - b 0) ≤ ∑ _i : Fin M0, (b.lastVal - b 0) :=
            Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (b.le_lastVal i.succ) _
        _ = (M0 + 1 - 1) * (b.lastVal - b 0) := by simp
    have hcard_nat : filt_sm.card ≤ Fintype.card (Nat.Partition M') := by
      rw [← Fintype.card_coe filt_sm]
      exact (Fintype.card_le_of_injective _ hinj_w).trans
        ((card_ordPartition_weight_le_partition N w').trans
          (Nat.Partition.card_partition_mono hw'_le))
    have hM'_le : (M' : ℝ) ≤ (D / 2) ^ 2 := by
      have hm_eq : (M' : ℝ) = K * B := by
        dsimp [M', K, B]; rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [hm_eq, hD_eq]; nlinarith [sq_nonneg (K - B)]
    have hsqrt_M' : Real.sqrt (2 * (M' : ℝ) / 3) ≤ Real.sqrt (2 / 3) * (D / 2) := by
      rw [show 2 * (M' : ℝ) / 3 = (2 / 3) * (M' : ℝ) by ring, Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hM'_le).trans_eq (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _)
    have hcard_exp : (filt_sm.card : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * (D / 2)) :=
      ((Nat.cast_le.mpr hcard_nat).trans (Nat.Partition.card_partition_le_exp M')).trans
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsqrt_M' Real.pi_pos.le).trans_eq
          (mul_assoc _ _ _).symm))
    have hcomb : ∑ lam ∈ filt_sm,
          Real.exp (-(γ ^ 2) * (deltaWeight 1 b lam.1 : ℝ)) * ‖wCoeff 1 b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ) ≤
        Real.exp (-(γ ^ 2 - 2 * (4 * (1 : ℝ) + 1)) * D + K * cylCoeffConst 1 +
          Real.pi * Real.sqrt (2 / 3) * (D / 2)) := by
      refine hsum_term.trans ?_
      calc (filt_sm.card : ℝ) * Real.exp _
        _ ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * (D / 2)) *
              Real.exp (-(γ ^ 2 - 2 * (4 * (1 : ℝ) + 1)) * D + K * cylCoeffConst 1) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    refine hcomb.trans (Real.exp_le_exp.mpr ?_)
    rw [cylDecayRate_eq_add_cylCoeffConst, Nat.cast_one, div_one]
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hs23 : (0.816 : ℝ) < Real.sqrt (2 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hc1 : cylCoeffConst 1 < 0.02 := cylCoeffConst_one_lt
    have hpi_s23 : (2.563 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by nlinarith
    have hK_c : 0 ≤ (Real.pi * Real.sqrt (2 / 3) / 2 - 2 * cylCoeffConst 1 - 6 / 5) * K :=
      mul_nonneg (by linarith) hK_nn
    have hB_c : 0 ≤ (Real.pi * Real.sqrt (2 / 3) / 2 - cylCoeffConst 1) * B :=
      mul_nonneg (by linarith) hB_nn
    have hgoalD : (irredSegLen 1 b : ℝ) = K + B := hD_eq
    have hgoalK : (N : ℝ) - 1 = K := rfl
    dsimp only [D]
    rw [hgoalD, hgoalK]
    linarith
  · -- Bosonic / general `q ≥ 2` case from `norm_sq_cylIrredWavefn_slack_le_of_pos`.
    refine (norm_sq_cylIrredWavefn_slack_le_of_pos hq2 hN hγ b).trans (Real.exp_le_exp.mpr ?_)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

/-- Numerical bound `3 * exp(-6/5) ≤ 1` driving the suffix-swap contraction in Lemma 4.5. -/
theorem three_mul_exp_neg_six_fifths_le_one : 3 * Real.exp (-(6 / 5 : ℝ)) ≤ 1 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he5 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have he65 : (3 : ℝ) ≤ Real.exp (6 / 5) := by
    have hsum : (6 / 5 : ℝ) = 1 + 1 / 5 := by norm_num
    rw [hsum, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 5 : ℝ)]
  calc 3 * Real.exp (-(6 / 5 : ℝ))
      ≤ Real.exp (6 / 5) * Real.exp (-(6 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right he65 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Sharpened single-monomer truncation bound with `c' = C_q(γ) + 1/4`. -/
theorem norm_sq_cylWavefn_sub_trunc_singleton_extra_le {q N l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (x : ℕ) :
    let c' := cylDecayRate q γ + 1 / 4
    ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 ≤
      3 / (1 - Real.exp (-c')) ^ 2 * ((l : ℝ) ^ 2 + 1) *
        Real.exp (-c' * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 := by
  classical
  intro c'
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  let r := Real.exp (-c')
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc'_pos)
  have hrl : r ^ l = Real.exp (-c' * (l : ℝ)) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsub_eq : cylWavefn q γ b - cylTruncWavefn q γ b {x} l =
      ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
        cylSegWavefn q γ b seg := by
    rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b {x} l),
      add_sub_cancel_left]
  rw [hsub_eq, norm_sq_sum_orthogonal_finset _ _
    (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
  by_cases hx : x < N
  · let eSplit : MonomerSplit N x ≃ Segmentation N :=
      Equiv.ofBijective MonomerSplit.toSeg
        ⟨MonomerSplit.toSeg_injective,
          fun seg ↦ ⟨(seg.locateMonomer hx).1, (seg.locateMonomer hx).2⟩⟩
    let _ : Fintype (MonomerSplit N x) := Fintype.ofEquiv (Segmentation N) eSplit.symm
    let badSplit (sp : MonomerSplit N x) : Prop :=
      l ≤ irredSegLen q (voidSegment b sp.M₁ (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega))
    have hbij : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
          ‖cylSegWavefn q γ b seg‖ ^ 2 =
        ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun sp _ ↦ sp.toSeg)
        (fun sp hsp ↦ by
          have hb' := (Finset.mem_filter.mp hsp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [isTruncSeg_def, Finset.mem_singleton, forall_eq, not_lt,
            monomerActiveLen_toSeg q hx b sp]
          exact hb')
        (fun _ _ _ _ h ↦ MonomerSplit.toSeg_injective h)
        (fun seg hseg ↦ by
          let sp := (seg.locateMonomer hx).1
          have hto : sp.toSeg = seg := (seg.locateMonomer hx).2
          have hn := (Finset.mem_filter.mp hseg).2
          simp only [isTruncSeg_def, Finset.mem_singleton, forall_eq, not_lt, ← hto,
            monomerActiveLen_toSeg q hx b sp] at hn
          exact ⟨sp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, hto⟩)
        fun _ _ ↦ rfl
    rw [hbij]
    let dom := (Finset.range (N + 1)).sigma fun k ↦ Finset.Ico (x - k) (min (x + 1) N)
    let fiber (p : Σ _ : ℕ, ℕ) : Finset (MonomerSplit N x) :=
      Finset.univ.filter fun sp ↦ badSplit sp ∧ sp.M₂ - 1 = p.1 ∧ sp.M₁ = p.2
    have hpart : ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
        ∑ p ∈ dom, ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext sp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Sigma.exists, dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, fiber]
        exact ⟨fun hb ↦ ⟨sp.M₂ - 1, sp.M₁,
          ⟨by have := sp.sum_eq; have := sp.M₂_pos; omega,
           by have := sp.idx_lt; omega,
           lt_min (Nat.lt_succ_of_le sp.le_idx) (by have := sp.le_idx; omega)⟩, hb, rfl, rfl⟩,
          fun ⟨_, _, _, hb, _, _⟩ ↦ hb⟩
      · intro p₁ _ p₂ _ hne s hs₁ hs₂ y hy
        obtain ⟨_, _, h1a, h1b⟩ := Finset.mem_filter.mp (hs₁ hy)
        obtain ⟨_, _, h2a, h2b⟩ := Finset.mem_filter.mp (hs₂ hy)
        exact False.elim (hne (Sigma.ext (h1a.symm.trans h2a) (heq_of_eq (h1b.symm.trans h2b))))
    let wt (k : ℕ) : ℝ := if k < l then r ^ l else r ^ k
    have hslice : ∀ p ∈ dom,
        ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 ≤ wt p.1 * ‖cylWavefn q γ b‖ ^ 2 := by
      intro p _
      by_cases hne_f : (fiber p).Nonempty
      · obtain ⟨sp₀, hsp₀⟩ := hne_f
        obtain ⟨_, hb₀, hk₀, hm₁₀⟩ := Finset.mem_filter.mp hsp₀
        set k := p.1; set m₁ := p.2; set m₂ := k + 1
        have hm₁_le : m₁ ≤ x := hm₁₀ ▸ sp₀.le_idx
        have hm₂_0 : sp₀.M₂ = m₂ := by have := sp₀.M₂_pos; omega
        have hx_lt : x < m₁ + m₂ := by have := sp₀.idx_lt; omega
        have hsum_le : m₁ + m₂ ≤ N := by have := sp₀.sum_eq; omega
        set m₃ := N - (m₁ + m₂)
        have hmsum : m₁ + m₂ + m₃ = N := by omega
        let c₁ : OrdPartition m₁ := (voidSegment b 0 m₁ (by omega)).cast (Nat.sub_zero m₁)
        let c₂ : OrdPartition m₂ :=
          (voidSegment b m₁ (m₁ + m₂) hsum_le).cast (Nat.add_sub_cancel_left m₁ m₂)
        let c₃ : OrdPartition m₃ := (voidSegment b (m₁ + m₂) N le_rfl).cast (by omega)
        have hb_m : l ≤ irredSegLen q (voidSegment b m₁ (m₁ + m₂) hsum_le) := by
          dsimp only [badSplit] at hb₀
          rw [irredSegLen_voidSegment q b (by have := sp₀.M₂_pos; omega)
              (by have := sp₀.sum_eq; omega)] at hb₀
          rw [irredSegLen_voidSegment q b (by omega) hsum_le, ← hm₁₀, ← hm₂_0]; exact hb₀
        have hd_ge_l : l ≤ irredSegLen q c₂ := by
          have h1 : irredSegLen q c₂ = irredSegLen q (voidSegment b m₁ (m₁ + m₂) hsum_le) := by
            rw [irredSegLen_def, irredSegLen_def, c₂.lastVal_of_pos (by omega),
              c₂.headVal_of_pos (by omega),
              (voidSegment b m₁ (m₁ + m₂) hsum_le).lastVal_of_pos (by omega),
              (voidSegment b m₁ (m₁ + m₂) hsum_le).headVal_of_pos (by omega)]
            simp [c₂]
          rw [h1]; exact hb_m
        have hslice_eq : ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
            ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2 := by
          rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₁,
            norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₃, Finset.sum_mul, Finset.sum_mul]
          simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
          refine Finset.sum_bij
            (fun lr _ ↦
              { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                le_idx := hm₁_le, idx_lt := hx_lt, leftSeg := lr.1, rightSeg := lr.2 })
            (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hb_m, by dsimp [m₂, k], rfl⟩⟩)
            (fun lr₁ _ lr₂ _ h ↦ by
              cases lr₁; cases lr₂
              simp only [MonomerSplit.mk.injEq, heq_eq_eq, true_and] at h
              exact Prod.ext h.1 h.2)
            (fun sp hsp ↦ by
              obtain ⟨_, _, hk_eq, hm₁_eq⟩ := Finset.mem_filter.mp hsp
              have hm₂_eq : sp.M₂ = m₂ := by have := sp.M₂_pos; omega
              have hm₃_eq : sp.M₃ = m₃ := by have := sp.sum_eq; omega
              cases sp; dsimp only at hm₁_eq hm₂_eq hm₃_eq
              subst hm₁_eq; subst hm₂_eq; subst hm₃_eq
              exact ⟨⟨_, _⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
            fun lr _ ↦ by
              have hm := norm_sq_cylSegWavefn_monomerSplit hq hx γ b
                { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                  le_idx := hm₁_le, idx_lt := hx_lt, leftSeg := lr.1, rightSeg := lr.2 }
              dsimp only at hm; exact hm.symm
        rw [hslice_eq]
        have hirr : ‖cylIrredWavefn q γ c₂‖ ^ 2 ≤ wt k := by
          dsimp [wt]; split_ifs with hkl
          · refine (norm_sq_cylIrredWavefn_extra_decay_le hq (by omega) hγ c₂).trans ?_
            rw [hrl]; refine Real.exp_le_exp.mpr ?_
            have hd_le : (l : ℝ) ≤ (irredSegLen q c₂ : ℝ) := Nat.cast_le.mpr hd_ge_l
            dsimp [c'] at *; nlinarith
          · refine (norm_sq_cylIrredWavefn_extra_decay_le hq (by omega) hγ c₂).trans ?_
            dsimp [r]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hk_le : (k : ℝ) ≤ (irredSegLen q c₂ : ℝ) := by
              have h1 : k ≤ q * (m₂ - 1) := by
                simp only [m₂, Nat.add_sub_cancel]; exact Nat.le_mul_of_pos_left k hq
              exact_mod_cast h1.trans (q_mul_pred_le_irredSegLen q c₂)
            dsimp [c'] at *; nlinarith
        have hout := norm_sq_cylWavefn_three_voidSegment_le hq hmsum γ b
        dsimp only at hout
        calc ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2
            = ‖cylIrredWavefn q γ c₂‖ ^ 2 * (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2) :=
              by ring
          _ ≤ wt k * ‖cylWavefn q γ b‖ ^ 2 :=
              mul_le_mul hirr hout (by positivity) (by dsimp [wt]; split_ifs <;> positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
        exact mul_nonneg (by dsimp [wt]; split_ifs <;> positivity) (sq_nonneg _)
    have hsum_dom : ∑ p ∈ dom, wt p.1 * ‖cylWavefn q γ b‖ ^ 2 ≤
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k) * ‖cylWavefn q γ b‖ ^ 2 := by
      rw [Finset.sum_sigma, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only; rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcard : ((Finset.Ico (x - k) (min (x + 1) N)).card : ℝ) ≤ (k : ℝ) + 1 := by
        rw [Nat.card_Ico]; exact_mod_cast (show min (x + 1) N - (x - k) ≤ k + 1 by omega)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (by dsimp [wt]; split_ifs <;> positivity)) (sq_nonneg _)
    have hwt_sum : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k ≤
        3 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· < l)]
      have hlow : ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k ≤
          1 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
        have hsub : (Finset.range (N + 1)).filter (· < l) ⊆ Finset.range l := fun k hk ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have h1 : ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k ≤
            ∑ _k ∈ Finset.range l, (l : ℝ) * r ^ l := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (by positivity) (by dsimp [wt]; split_ifs <;> positivity)).trans ?_
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkl := Finset.mem_range.mp hk
          simp only [wt, hkl, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ l))
            (pow_nonneg hr_pos.le l)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
        have h1r : (1 : ℝ) ≤ 1 / (1 - r) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos (sub_pos.mpr hr_lt))]; nlinarith [sub_pos.mpr hr_lt]
        calc ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k
            ≤ (l : ℝ) * (l : ℝ) * r ^ l := h1
          _ ≤ 1 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
              rw [one_mul]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le l); linarith
          _ ≤ 1 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) :=
              mul_le_mul_of_nonneg_right h1r (by positivity)
      have hhigh : ∑ k ∈ (Finset.range (N + 1)).filter (¬ · < l), ((k : ℝ) + 1) * wt k ≤
          2 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
        have heq_set : (Finset.range (N + 1)).filter (¬ · < l) = Finset.Ico l (N + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq_set]
        have heq_sum : ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * wt k =
            ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * r ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [wt, not_lt.mpr (Finset.mem_Ico.mp hk).1]
        rw [heq_sum]
        by_cases hlN : l ≤ N
        · have hbij2 : ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * r ^ k =
              r ^ l * ∑ j ∈ Finset.range (N - l + 1), ((l : ℝ) + 1 + (j : ℝ)) * r ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ ↦ k - l)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
              (fun k₁ h₁ k₂ h₂ h ↦ by
                have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
              (fun j hj ↦ ⟨l + j, Finset.mem_Ico.mpr
                ⟨Nat.le_add_right l j, by have := Finset.mem_range.mp hj; omega⟩,
                Nat.add_sub_cancel_left l j⟩)
              fun k hk ↦ by
                have hlk := (Finset.mem_Ico.mp hk).1
                conv_lhs => rw [← Nat.add_sub_of_le hlk, pow_add]
                push_cast [Nat.cast_sub hlk]; ring
          rw [hbij2]
          have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
          have hgeom : ∑ j ∈ Finset.range (N - l + 1), r ^ j ≤ 1 / (1 - r) := by
            rw [geom_sum_eq hr_lt.ne, div_eq_mul_inv, div_eq_mul_inv]
            have hnn : 0 ≤ r ^ (N - l + 1) := pow_nonneg hr_pos.le _
            have hneg : (r - 1)⁻¹ = -(1 - r)⁻¹ := by rw [← neg_sub, inv_neg]
            rw [hneg]; nlinarith [inv_pos.mpr h1r]
          have hlin : ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
            have hid : ∀ m : ℕ, (1 - r) ^ 2 * ∑ j ∈ Finset.range (m + 1), (j : ℝ) * r ^ j =
                r - r ^ (m + 1) * (1 + (m : ℝ) * (1 - r)) := by
              intro m; induction m with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
            rw [le_div_iff₀' (sq_pos_of_pos h1r), hid (N - l)]
            have hnn : 0 ≤ r ^ (N - l + 1) * (1 + ((N - l : ℕ) : ℝ) * (1 - r)) :=
              mul_nonneg (pow_nonneg hr_pos.le _) (add_nonneg zero_le_one
                (mul_nonneg (Nat.cast_nonneg _) h1r.le))
            linarith
          have hsplit : ∑ j ∈ Finset.range (N - l + 1), ((l : ℝ) + 1 + (j : ℝ)) * r ^ j =
              ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
                ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsplit]
          have h1r_le : 1 / (1 - r) ≤ 1 / (1 - r) ^ 2 := by
            rw [div_le_div_iff₀ h1r (sq_pos_of_pos h1r)]; nlinarith [hr_pos.le]
          have hcomb : ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
                ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤
              2 / (1 - r) ^ 2 * ((l : ℝ) ^ 2 + 1) := by
            have ha := mul_le_mul_of_nonneg_left (hgeom.trans h1r_le)
              (show 0 ≤ (l : ℝ) + 1 by positivity)
            have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
            have hl_sq : (l : ℝ) + 1 + 1 ≤ 2 * ((l : ℝ) ^ 2 + 1) := by nlinarith
            let c := 1 / (1 - r) ^ 2
            have hc_pos : 0 < c := div_pos zero_lt_one (sq_pos_of_pos h1r)
            have hsum_c : ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
                  ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤ ((l : ℝ) + 1 + 1) * c := by
              dsimp only [c]; linarith
            exact hsum_c.trans ((mul_le_mul_of_nonneg_right hl_sq hc_pos.le).trans_eq
              (by dsimp [c]; ring))
          calc r ^ l * (((l : ℝ) + 1) * ∑ j ∈ Finset.range (N - l + 1), r ^ j +
                  ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j)
              ≤ r ^ l * (2 / (1 - r) ^ 2 * ((l : ℝ) ^ 2 + 1)) :=
                mul_le_mul_of_nonneg_left hcomb (pow_nonneg hr_pos.le l)
            _ = 2 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by ring
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      exact (add_le_add hlow hhigh).trans_eq (by ring)
    calc ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2
        ≤ ∑ p ∈ dom, wt p.1 * ‖cylWavefn q γ b‖ ^ 2 := hpart ▸ Finset.sum_le_sum hslice
      _ ≤ (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k) * ‖cylWavefn q γ b‖ ^ 2 := hsum_dom
      _ ≤ (3 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l)) * ‖cylWavefn q γ b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwt_sum (sq_nonneg _)
      _ = 3 / (1 - Real.exp (-c')) ^ 2 * ((l : ℝ) ^ 2 + 1) *
            Real.exp (-c' * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 := by rw [hrl]; ring
  · have hall : Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro seg _; simp [isTruncSeg_def, monomerActiveLen_def, hx, show 0 < l by omega]
    rw [hall, Finset.sum_empty]; positivity

/-- Sharpened Lemma 4.1 with `c' = C_q(γ) + 1/4` (`exp(-(C_q(γ) + 1/4) l / 2)`). -/
theorem norm_cylWavefn_sub_trunc_extra_le {q N l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (I : Finset ℕ) :
    let c' := cylDecayRate q γ + 1 / 4
    ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ≤
      Real.sqrt 3 / (1 - Real.exp (-c')) *
        Real.sqrt (I.card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
        Real.exp (-c' * (l : ℝ) / 2) * ‖cylWavefn q γ b‖ := by
  classical
  intro c'
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  have h1r : 0 < 1 - Real.exp (-c') :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc'_pos))
  have hsub_eq : cylWavefn q γ b - cylTruncWavefn q γ b I l =
      ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b I l seg),
        cylSegWavefn q γ b seg := by
    rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b I l),
      add_sub_cancel_left]
  have hunion : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2 ≤
      ∑ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 := by
    rw [hsub_eq, norm_sq_sum_orthogonal_finset _ _
      (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
    have hpoint : ∀ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 =
        ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
          ‖cylSegWavefn q γ b seg‖ ^ 2 := fun x _ ↦ by
      have heq : cylWavefn q γ b - cylTruncWavefn q γ b {x} l =
          ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
            cylSegWavefn q γ b seg := by
        rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b {x} l),
          add_sub_cancel_left]
      rw [heq, norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
    rw [Finset.sum_congr rfl hpoint]
    let S (x : ℕ) := Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg)
    calc ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b I l seg),
            ‖cylSegWavefn q γ b seg‖ ^ 2
        ≤ ∑ seg ∈ I.biUnion S, ‖cylSegWavefn q γ b seg‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun seg hseg ↦ by
            have hn := (Finset.mem_filter.mp hseg).2
            simp only [isTruncSeg_def, not_forall] at hn
            obtain ⟨x, hxI, hxl⟩ := hn
            exact Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [isTruncSeg_def, hxl]⟩⟩) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ x ∈ I, ∑ seg ∈ S x, ‖cylSegWavefn q γ b seg‖ ^ 2 := by
          clear hsub_eq hpoint
          induction I using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha,
              show S a ∪ s.biUnion S = S a ∪ (s.biUnion S \ S a) from
                Finset.union_sdiff_self_eq_union.symm,
              Finset.sum_union disjoint_sdiff_self_right]
            exact add_le_add le_rfl ((Finset.sum_le_sum_of_subset_of_nonneg
              Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _).trans ih)
  let B := Real.sqrt 3 / (1 - Real.exp (-c')) *
    Real.sqrt (I.card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
    Real.exp (-c' * (l : ℝ) / 2) * ‖cylWavefn q γ b‖
  have hB_nn : 0 ≤ B := by positivity
  have hsq : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2 ≤ B ^ 2 := by
    calc ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2
        ≤ ∑ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 := hunion
      _ ≤ ∑ _x ∈ I, 3 / (1 - Real.exp (-c')) ^ 2 * ((l : ℝ) ^ 2 + 1) *
            Real.exp (-c' * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ norm_sq_cylWavefn_sub_trunc_singleton_extra_le hq hl hγ b x
      _ = B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp [B]
          have hexp : Real.exp (-c' * (l : ℝ) / 2) ^ 2 = Real.exp (-c' * (l : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity), hexp]
          ring
  nlinarith [norm_nonneg (cylWavefn q γ b - cylTruncWavefn q γ b I l)]

/-- Sharpened Corollary 4.3 with decay rate `(C_q(γ) + 1/4) / 6`: absorbs `d_{AB}^{3/2}` into the
extra `d_{AB} / 24` exponential margin for all sufficiently large `d_{AB}`. -/
theorem norm_cylWavefn_sub_cylWavefnAB_extra_le {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    let c' := cylDecayRate q γ + 1 / 4
    ∃ C > 0, ∀ {N : ℕ} (b : OrdPartition N) {A B : LocalObs}, A.maxSupp < B.minSupp →
      ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤
        C * (obsDist A B : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-c' * (obsDist A B : ℝ) / 6) * ‖cylWavefn q γ b‖ := by
  intro c'
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  let C := max (Real.exp (c' / 3))
    (Real.sqrt 3 / (1 - Real.exp (-c')) * 2 * Real.sqrt 2 * Real.exp (c' / 3))
  have h1r : 0 < 1 - Real.exp (-c') :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc'_pos))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), ?_⟩
  intro N b A B hsep
  set d := obsDist A B
  have hd_pos : 1 ≤ d := by have := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep; omega
  have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hrpow_eq : (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
    congr 1; norm_num
  by_cases hd3 : 3 ≤ d
  · set l := d / 3
    have hl1 : 1 ≤ l := by omega
    have hl_le : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 3
    have hd_le_3l : (d : ℝ) ≤ 3 * (l : ℝ) + 2 := by exact_mod_cast (show d ≤ 3 * l + 2 by omega)
    have hcard : ((truncIntervalAB q b A B).card : ℝ) ≤ 4 * (d : ℝ) := by
      have hc := card_truncIntervalAB_le hq b hsep
      exact_mod_cast (show (truncIntervalAB q b A B).card ≤ 4 * d by omega)
    have hsqrt_I : Real.sqrt ((truncIntervalAB q b A B).card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt ((truncIntervalAB q b A B).card : ℝ)
          ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt hcard
        _ = 2 * Real.sqrt (d : ℝ) := by rw [Real.sqrt_mul (by norm_num), hs4]
    have hsqrt_l : Real.sqrt ((l : ℝ) ^ 2 + 1) ≤ Real.sqrt 2 * (d : ℝ) := by
      have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      calc Real.sqrt ((l : ℝ) ^ 2 + 1)
          ≤ Real.sqrt (2 * (d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt 2 * (d : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hexp_l : Real.exp (-c' * (l : ℝ) / 2) ≤
        Real.exp (c' / 3) * Real.exp (-c' * (d : ℝ) / 6) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have h41 := norm_cylWavefn_sub_trunc_extra_le hq hl1 hγ b (truncIntervalAB q b A B)
    dsimp only at h41
    refine h41.trans ?_
    have hC2 : Real.sqrt 3 / (1 - Real.exp (-c')) * 2 * Real.sqrt 2 * Real.exp (c' / 3) ≤ C :=
      le_max_right _ _
    calc Real.sqrt 3 / (1 - Real.exp (-c')) *
            Real.sqrt ((truncIntervalAB q b A B).card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
            Real.exp (-c' * (l : ℝ) / 2) * ‖cylWavefn q γ b‖
        ≤ Real.sqrt 3 / (1 - Real.exp (-c')) *
            (2 * Real.sqrt (d : ℝ)) * (Real.sqrt 2 * (d : ℝ)) *
            (Real.exp (c' / 3) * Real.exp (-c' * (d : ℝ) / 6)) * ‖cylWavefn q γ b‖ := by gcongr
      _ = (Real.sqrt 3 / (1 - Real.exp (-c')) * 2 * Real.sqrt 2 * Real.exp (c' / 3)) *
            ((d : ℝ) * Real.sqrt (d : ℝ)) *
            Real.exp (-c' * (d : ℝ) / 6) * ‖cylWavefn q γ b‖ := by ring
      _ ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (-c' * (d : ℝ) / 6) * ‖cylWavefn q γ b‖ := by rw [hrpow_eq]; gcongr
  · have hd_le2 : (d : ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    have hsub_le : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤ ‖cylWavefn q γ b‖ := by
      classical
      have hsq : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ^ 2 ≤ ‖cylWavefn q γ b‖ ^ 2 := by
        have heq : cylWavefn q γ b - cylWavefnAB q γ b A B =
            ∑ seg ∈ Finset.univ.filter
                (fun seg : Segmentation _ ↦ ¬ isTruncSeg q b (truncIntervalAB q b A B) (d / 3) seg),
              cylSegWavefn q γ b seg := by
          rw [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def,
            cylWavefn_eq_sum_segWavefn hq γ b,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (isTruncSeg q b (truncIntervalAB q b A B) (d / 3)),
            add_sub_cancel_left]
        rw [heq, norm_sq_sum_orthogonal_finset _ _
          (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne),
          norm_sq_cylWavefn_eq_sum_segWavefn hq γ b]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      nlinarith [norm_nonneg (cylWavefn q γ b - cylWavefnAB q γ b A B),
        norm_nonneg (cylWavefn q γ b)]
    have hge1 : 1 ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-c' * (d : ℝ) / 6) := by
      have hC1 : Real.exp (c' / 3) ≤ C := le_max_left _ _
      have hrp1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hdR_ge1 (by norm_num)
      have hexp1 : 1 ≤ Real.exp (c' / 3) * Real.exp (-c' * (d : ℝ) / 6) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc (1 : ℝ) ≤ Real.exp (c' / 3) * 1 * Real.exp (-c' * (d : ℝ) / 6) := by linarith
        _ ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-c' * (d : ℝ) / 6) := by gcongr
    exact hsub_le.trans (le_mul_of_one_le_left (norm_nonneg _) hge1)

end EnhancedIrreducibleBounds

end Papers.arxiv_2601_12165

end
