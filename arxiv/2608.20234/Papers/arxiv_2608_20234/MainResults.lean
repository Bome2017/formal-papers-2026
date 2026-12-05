module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.Algorithms
public import Papers.arxiv_2608_20234.StoppingTimeProduct
public import Papers.arxiv_2608_20234.RenyiAndMonotonicity
public import Papers.arxiv_2608_20234.PrimeTransfer
public import Papers.arxiv_2608_20234.PrimeTransferTables
public import Papers.arxiv_2608_20234.PrimeTransferAutomaton
public import Papers.arxiv_2608_20234.BinaryTransfer
public import Papers.arxiv_2608_20234.ShannonLimit
public import Papers.arxiv_2608_20234.LowerBound
public import Papers.arxiv_2608_20234.EfficiencyAndRegimes

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Per-Step Complexity, Main Theorems A–D, and Joint Non-Vacuity

Formalization of Proposition `prop:per-step` (L657–663) and Main Theorems `mainthm:A`–`mainthm:D`
(L144–190) from `arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac
Fair-Sampling Construction* by Claude Gravel), together with a concrete joint non-vacuity witness on
the symmetric binary source `PMF.uniformFintype (Fin 2)` and modulus `p = 2`.

## Main declarations

- `prop_per_step`: expected Algorithm 1 work bound `O(E(T) * |I| * log T * ω(m))` with finite
  expectation (`Integrable` under `sourceMeasure π`), polynomial-in-`T` backward-DP box size and
  `O(T * log |I|)` bit-width bounds, `O(|I| * T * log_p T)` prime transfer-automaton assignment
  (`cor_P1_prime`), and `O(T * log T)` binary reduction (`cor_P1_binary`).
- `mainthm_A`: entropy product form and strict first-order Rényi overestimate (`mainthm:A`).
- `mainthm_B`: small-`p` Shannon limit `C(π) > 1`, full-distribution dependence, and symmetric
  binary bounds (`mainthm:B`).
- `mainthm_C`: universal lower bound, non-attainability, and efficiency limits + maximizer
  (`mainthm:C`).
- `mainthm_D`: general prime `(p + |I| + 3)`-state minimal transfer automaton, `(|I| + 2)`-dim
  span over `ZMod p`, `O(|I| * T * log_p T)` fair group assignment, and binary 7-state
  `O(T * log T)` specialization (`mainthm:D`).
- `arxiv_2608_20234_joint_nonvacuous`: simultaneous verification of all hypotheses and conclusions
  on `PMF.uniformFintype (Fin 2)` at `p = 2`.

## Source correspondence (`manuscript_arxiv_v2.tex`)

- Section 1 (`\label{mainthm:A}`, L144–154): `mainthm_A`.
- Section 1 (`\label{mainthm:B}`, L161–168): `mainthm_B`.
- Section 1 (`\label{mainthm:C}`, L175–181): `mainthm_C`.
- Section 1 (`\label{mainthm:D}`, L188–190): `mainthm_D`.
- Section 3 (`\label{prop:per-step}`, L657–663): `prop_per_step`.

## Formalization Notes

None inside this module (see `PadicLimits.lean` and `README.md` for `alg:padic`).
-/

public section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Per-step and total expected complexity -/

section PerStepComplexity

variable {I : Type*}

private lemma omega_le_log_two {m : ℕ} : m.primeFactors.card ≤ Nat.log 2 m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have h2 : 2 ^ m.primeFactors.card ≤ m := by
      calc 2 ^ m.primeFactors.card
          = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)
    calc m.primeFactors.card
        = Nat.log 2 (2 ^ m.primeFactors.card) := (Nat.log_pow (by norm_num) _).symm
      _ ≤ Nat.log 2 m := Nat.log_mono_right h2

private lemma nat_log_two_le_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private lemma univ_sup_walkState_le [Fintype I] (t : ℕ) (ω : ℕ → I) :
    Finset.univ.sup (walkState t ω) ≤ t := by
  classical
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hi : i ∈ (walkState t ω).support
  · calc walkState t ω i
        ≤ ∑ j ∈ (walkState t ω).support, walkState t ω j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      _ = monWeight (walkState t ω) := by rw [monWeight_def, Finsupp.sum]
      _ = t := monWeight_walkState t ω
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le t

private lemma integrable_untopA_hittingTime [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    Integrable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) := by
  have hmeas_τ : Measurable (hittingTime (Hm I m)) :=
    (isStoppingTime_hittingTime (I := I) (Hm I m)).measurable'
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ))
      (sourceMeasure π) := (measurable_from_nat.comp hmeas_τ.untopA).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hae : (fun ω ↦ ‖((hittingTime (Hm I m) ω).untopA : ℝ)‖ₑ) =ᵐ[sourceMeasure π]
      fun ω ↦ ENat.toENNReal (hittingTime (Hm I m) ω) := by
    filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
    lift hittingTime (Hm I m) ω to ℕ using hω with n
    change ‖(n : ℝ)‖ₑ = ENat.toENNReal (n : ℕ)
    simp
  change ∫⁻ ω, ‖((hittingTime (Hm I m) ω).untopA : ℝ)‖ₑ ∂(sourceMeasure π) < ⊤
  rw [lintegral_congr_ae hae]
  exact (hittingTime_Hm_lintegral_ne_top hm hπ).lt_top

/-- **Computational cost of Algorithm 2 (`\label{prop:per-step}`, L657–663):**
for any finite alphabet `I` and modulus `m ≥ 1`:
1. `ω(m) = m.primeFactors.card ≤ Nat.log 2 m`, and at every step `t`, the Algorithm 1 work
   summed over `p ∈ m.primeFactors` satisfies
   `(∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * |I| ≤
     ω(m) * |I| * (Nat.log 2 t + Nat.log 2 |I| + 3)`;
2. for every non-degenerate `π : PMF I`, the pathwise cumulative Algorithm 1 work up to
   `T = hittingTime (Hm I m)` is bounded a.e. by an `Integrable` real-valued envelope proportional
   to `ω(m) * |I| * T * (log T / log 2 + log |I| / log 2 + 4)` (whose expectation is finite);
3. the backward-DP box size `[0, S]` has cardinality `∏ i ∈ S.support, (S i + 1) ≤ (|S| + 1) ^ |I|`
   (polynomial in `|S|` for fixed `|I|`), and every DP count `dpAvoidingCount E S v ≤ |I| ^ |S|`
   fits in `|S| * (Nat.log 2 |I| + 1) + 1` bits;
4. for every prime `p`, `algPrimeAutomatonFuel p t ω` performs at most
   `t + (|I| - 1) * t * (Nat.log p t + 1)` transitions (`O(|I| * T * log_p T)`), and for `m = 2`
   on `Fin 2`, `algAutomatonFuel t ω` performs at most `t + t * (Nat.log 2 t + 1)` operations
   (`cor_P1_binary`). -/
theorem prop_per_step [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) :
    m.primeFactors.card ≤ Nat.log 2 m ∧
    (∀ (t : ℕ) (ω : ℕ → I),
      (∀ p ∈ m.primeFactors,
        algKummer p (walkState t ω) = padicValNat p (multinomialCoeff (walkState t ω))) ∧
      (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * Fintype.card I ≤
        m.primeFactors.card * Fintype.card I *
          (Nat.log 2 t + Nat.log 2 (Fintype.card I) + 3)) ∧
    (∀ (π : PMF I), IsNonDegenerate π →
      Integrable (fun ω ↦ (m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
        ((hittingTime (Hm I m) ω).untopA : ℝ) *
        (Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) / Real.log 2 +
          Real.log (Fintype.card I : ℝ) / Real.log 2 + 4)) (sourceMeasure π) ∧
      (∀ᵐ ω ∂(sourceMeasure π),
        ((∑ t ∈ Finset.Icc 1 (hittingTime (Hm I m) ω).untopA,
            (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * Fintype.card I : ℕ) : ℝ) ≤
          (m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
            ((hittingTime (Hm I m) ω).untopA : ℝ) *
            (Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) / Real.log 2 +
              Real.log (Fintype.card I : ℝ) / Real.log 2 + 4))) ∧
    (∀ (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ}, v ≤ S →
      Nat.card {u : I →₀ ℕ // u ≤ S} = ∏ i ∈ S.support, (S i + 1) ∧
      Nat.card {u : I →₀ ℕ // u ≤ S} ≤ (monWeight S + 1) ^ Fintype.card I ∧
      dpAvoidingCount E S v ≤ Fintype.card I ^ monWeight S ∧
      Nat.log 2 (dpAvoidingCount E S v) + 1 ≤
        monWeight S * (Nat.log 2 (Fintype.card I) + 1) + 1) ∧
    (∀ [LinearOrder I] {p : ℕ} [Fact p.Prime] (ω : ℕ → I) {t : ℕ},
      hittingTime (Hm I p) ω = (t : WithTop ℕ) → 1 ≤ t →
      (algPrimeAutomatonFuel p t ω).2 ≤ t + (Fintype.card I - 1) * t * (Nat.log p t + 1)) ∧
    (∀ (ω : ℕ → Fin 2) {t : ℕ},
      hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ) → 1 ≤ t →
      (algAutomatonFuel t ω).2 ≤ t + t * (Nat.log 2 t + 1)) := by
  have hstep : ∀ (t : ℕ) (ω : ℕ → I),
      (∀ p ∈ m.primeFactors,
        algKummer p (walkState t ω) = padicValNat p (multinomialCoeff (walkState t ω))) ∧
      (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * Fintype.card I ≤
        m.primeFactors.card * Fintype.card I *
          (Nat.log 2 t + Nat.log 2 (Fintype.card I) + 3) := fun t ω ↦ by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      exact algKummer_eq_padicValNat (walkState t ω)
    · rw [Finset.sum_mul]
      calc ∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω) * Fintype.card I
          ≤ ∑ _p ∈ m.primeFactors, Fintype.card I *
              (Nat.log 2 t + Nat.log 2 (Fintype.card I) + 3) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hprime := Nat.prime_of_mem_primeFactors hp
            have : Fact p.Prime := ⟨hprime⟩
            have hcmp := (prop_alg1_complexity (p := p) (walkState t ω)).2
            have hlog1 : Nat.log p (Finset.univ.sup (walkState t ω)) ≤ Nat.log 2 t :=
              (Nat.log_anti_left (by norm_num) hprime.two_le).trans
                (Nat.log_mono_right (univ_sup_walkState_le t ω))
            have hlog2 : Nat.log p (Fintype.card I) ≤ Nat.log 2 (Fintype.card I) :=
              Nat.log_anti_left (by norm_num) hprime.two_le
            exact hcmp.trans (Nat.mul_le_mul_left _ (by omega))
        _ = m.primeFactors.card * (Fintype.card I *
              (Nat.log 2 t + Nat.log 2 (Fintype.card I) + 3)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = m.primeFactors.card * Fintype.card I *
              (Nat.log 2 t + Nat.log 2 (Fintype.card I) + 3) := by ring
  refine ⟨omega_le_log_two, hstep, fun π hπ ↦ ?_, fun E S v hle ↦ ?_,
    by intro _ p _ ω t ht ht1; exact cor_P1_prime.2.2.2 ω ht ht1,
    fun ω t ht ht1 ↦ (cor_P1_binary.2.2.2.1 ω ht ht1).2.2.2⟩
  · have hT : Integrable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) :=
      integrable_untopA_hittingTime hm hπ
    have hTlog : Integrable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ) *
        Real.log ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) :=
      hittingTime_Hm_mul_log_integrable hm hπ
    have hlin : Integrable (fun ω ↦ (m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
        (((hittingTime (Hm I m) ω).untopA : ℝ) *
          Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) / Real.log 2 +
        (Real.log (Fintype.card I : ℝ) / Real.log 2 + 4) *
          ((hittingTime (Hm I m) ω).untopA : ℝ))) (sourceMeasure π) :=
      (((hTlog.div_const (Real.log 2)).add
        (hT.const_mul (Real.log (Fintype.card I : ℝ) / Real.log 2 + 4))).const_mul _)
    have hint : Integrable (fun ω ↦ (m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
        ((hittingTime (Hm I m) ω).untopA : ℝ) *
        (Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) / Real.log 2 +
          Real.log (Fintype.card I : ℝ) / Real.log 2 + 4)) (sourceMeasure π) := by
      refine hlin.congr (Eventually.of_forall fun ω ↦ ?_)
      ring
    refine ⟨hint, ?_⟩
    filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
    set T := (hittingTime (Hm I m) ω).untopA
    have hT1 : 1 ≤ T := by
      dsimp [T]
      have h1 := one_le_hittingTime (Hm I m) ω
      lift hittingTime (Hm I m) ω to ℕ using hω with n
      exact WithTop.coe_le_coe.mp h1
    have hsum_nat :
        ∑ t ∈ Finset.Icc 1 T, (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) *
            Fintype.card I ≤
          T * (m.primeFactors.card * Fintype.card I *
            (Nat.log 2 T + Nat.log 2 (Fintype.card I) + 3)) := by
      calc ∑ t ∈ Finset.Icc 1 T,
              (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * Fintype.card I
          ≤ ∑ _t ∈ Finset.Icc 1 T, m.primeFactors.card * Fintype.card I *
              (Nat.log 2 T + Nat.log 2 (Fintype.card I) + 3) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            exact (hstep t ω).2.trans (Nat.mul_le_mul_left _ (by
              gcongr; exact (Finset.mem_Icc.mp ht).2))
        _ = T * (m.primeFactors.card * Fintype.card I *
              (Nat.log 2 T + Nat.log 2 (Fintype.card I) + 3)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    have hlogT : (Nat.log 2 T : ℝ) ≤ Real.log T / Real.log 2 := nat_log_two_le_div_log_two hT1
    have hlogI :
        (Nat.log 2 (Fintype.card I) : ℝ) ≤ Real.log (Fintype.card I : ℝ) / Real.log 2 + 1 := by
      rcases Nat.eq_zero_or_pos (Fintype.card I) with h0 | hpos
      · simp [h0]
      · linarith [nat_log_two_le_div_log_two hpos]
    have hcast : ((∑ t ∈ Finset.Icc 1 T,
          (∑ p ∈ m.primeFactors, algKummerSteps p (walkState t ω)) * Fintype.card I : ℕ) : ℝ) ≤
        (T : ℝ) * ((m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
          ((Nat.log 2 T : ℝ) + (Nat.log 2 (Fintype.card I) : ℝ) + 3)) := by
      exact_mod_cast hsum_nat
    refine hcast.trans ?_
    have hnn : 0 ≤ (T : ℝ) * ((m.primeFactors.card : ℝ) * (Fintype.card I : ℝ)) := by positivity
    calc (T : ℝ) * ((m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) *
            ((Nat.log 2 T : ℝ) + (Nat.log 2 (Fintype.card I) : ℝ) + 3))
        = (T : ℝ) * ((m.primeFactors.card : ℝ) * (Fintype.card I : ℝ)) *
            ((Nat.log 2 T : ℝ) + (Nat.log 2 (Fintype.card I) : ℝ) + 3) := by ring
      _ ≤ (T : ℝ) * ((m.primeFactors.card : ℝ) * (Fintype.card I : ℝ)) *
            (Real.log T / Real.log 2 + Real.log (Fintype.card I : ℝ) / Real.log 2 + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = (m.primeFactors.card : ℝ) * (Fintype.card I : ℝ) * (T : ℝ) *
            (Real.log T / Real.log 2 + Real.log (Fintype.card I : ℝ) / Real.log 2 + 4) := by ring
  · refine ⟨card_box_eq S, ?_, dpAvoidingCount_le_fintype_pow E hle, ?_⟩
    · rw [card_box_eq S]
      calc ∏ i ∈ S.support, (S i + 1)
          ≤ ∏ _i ∈ S.support, (monWeight S + 1) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            have hle_wt : S i ≤ monWeight S := by
              rw [monWeight_def, Finsupp.sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
            omega
        _ = (monWeight S + 1) ^ S.support.card := Finset.prod_const _
        _ ≤ (monWeight S + 1) ^ Fintype.card I :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)
    · have hpow1 : dpAvoidingCount E S v ≤ (2 ^ (Nat.log 2 (Fintype.card I) + 1)) ^ monWeight S :=
        (dpAvoidingCount_le_fintype_pow E hle).trans
          (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) _).le _)
      rw [← pow_mul] at hpow1
      have hlog : Nat.log 2 (dpAvoidingCount E S v) ≤
          (Nat.log 2 (Fintype.card I) + 1) * monWeight S :=
        (Nat.log_mono_right hpow1).trans_eq (Nat.log_pow (by norm_num) _)
      rw [mul_comm] at hlog; omega

end PerStepComplexity

/-! ### Main Theorems A–D (`\label{mainthm:A}`–`\label{mainthm:D}`) and joint non-vacuity -/

section MainTheorems

variable {I : Type*}

/-- **Main Theorem A (`\label{mainthm:A}`, L141–152):**
for prime `m = p` and non-degenerate `π : PMF I`,
`U_1(π) = exp ((1 - p) * H_p(π))`, `E(T) = p * ∏_{n ≥ 1} (1 - U_n(π)^p) / (1 - U_n(π))`,
and `E(T) < p / (1 - exp ((1 - p) * H_p(π)))` strictly. -/
theorem mainthm_A [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {p : ℕ} [Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π) :
    renyiOrderSum π (p : ℝ) 1 =
        Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal) ∧
      expectedHittingTime p π = productET π (p : ℝ) ∧
      expectedHittingTime p π <
        (p : ℝ) / (1 - Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal)) :=
  have h := thm_ET_renyi (p := p) hπ
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Main Theorem B (`\label{mainthm:B}`, L158–166):**
treating `p > 1` as a continuous parameter, `productET π p → shannonLimit π > 1` as `p → 1⁺`,
`shannonLimit` depends on the full distribution `π` rather than `shannonEntropy π` alone, and for
the symmetric binary source `2.83 < C(π) < 2.86` while `1.44 < 1/H(π) < 1.45`. -/
theorem mainthm_B {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (productET π) (𝓝[>] 1) (𝓝 (shannonLimit π)) ∧
      1 < shannonLimit π ∧
      (∃ π₁ π₂ : PMF (Fin 5), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
        shannonEntropy π₁ = shannonEntropy π₂ ∧ shannonLimit π₁ < shannonLimit π₂) ∧
      (let π_bin := PMF.uniformFintype (Fin 2)
       2.83 < shannonLimit π_bin ∧ shannonLimit π_bin < 2.86 ∧
       1.44 < (shannonEntropy π_bin).toReal⁻¹ ∧ (shannonEntropy π_bin).toReal⁻¹ < 1.45 ∧
       shannonLimit π_bin ≠ (shannonEntropy π_bin).toReal⁻¹) :=
  thm_shannon_limit hπ

/-- **Main Theorem C (`\label{mainthm:C}`, L172–179):**
every fair `m`-way stopping time satisfies `E(T) ≥ log m / H(π)` with strict inequality for
`m ≥ 2` and non-degenerate `π`; the efficiency `η(p) = log p / (E(T) * H(π))` vanishes as
`p → 1⁺` and `p → ∞` and attains a global maximum at an interior `p⋆ ∈ (1, ∞)`. -/
theorem mainthm_C [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] :
    (∀ {m : ℕ} (_hm : 1 ≤ m) {π : PMF I} (_hπ : IsNonDegenerate π)
        {τ : (ℕ → I) → WithTop ℕ} (_hfair : IsFairStoppingTime I m τ),
      ENNReal.ofReal (Real.log m) / shannonEntropy π ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)) ∧
    (∀ {m : ℕ} (_hm : 2 ≤ m) {π : PMF I} (_hπ : IsNonDegenerate π)
        {τ : (ℕ → I) → WithTop ℕ} (_hfair : IsFairStoppingTime I m τ),
      ENNReal.ofReal (Real.log m) / shannonEntropy π <
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)) ∧
    (∀ {π : PMF I}, IsNonDegenerate π → shannonEntropy π ≠ ⊤ →
      Tendsto (efficiency π) (𝓝[>] 1) (𝓝 0) ∧
      Tendsto (efficiency π) atTop (𝓝 0) ∧
      ∃ pStar ∈ Set.Ioi (1 : ℝ), ∀ p ∈ Set.Ioi (1 : ℝ), efficiency π p ≤ efficiency π pStar) :=
  ⟨fun {_} hm {_} hπ {_} hfair ↦ thm_lower_bound hm hπ hfair,
    fun {_} hm {_} hπ {_} hfair ↦ prop_lower_bound_strict hm hπ hfair,
    fun hπ hH ↦ let h := cor_efficiency hπ hH; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩

/-- **Main Theorem D (`\label{mainthm:D}`, L188–190):**
for every prime `m = p` and finite alphabet `I` with `2 ≤ |I|`, the explicit
`(p + |I| + 3)`-state automaton `PrimeTransferState p I` is minimal, its state kernels span a
`ZMod p`-space of dimension `|I| + 2`, it computes `primeKernel p v z` from base-`p` digit
columns, and performs exact fair group assignment in `O(|I| * T * log_p T)` transitions (which for
`m = 2` on `Fin 2` specializes to the 7-state `O(T * log T)` binary automaton). -/
theorem mainthm_D {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [LinearOrder I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I] (hcard : 2 ≤ Fintype.card I) :
    (Fintype.card (PrimeTransferState p I) = p + Fintype.card I + 3 ∧
      Function.Injective (evalPrimeState (p := p) (I := I))) ∧
    (∀ q : PrimeTransferState p I, ∃ a b : I → Fin p,
      primeSectionOp a b (primeKernel p) = evalPrimeState q) ∧
    (∀ (q : PrimeTransferState p I) (a b : I → Fin p),
      primeSectionOp a b (evalPrimeState q) = evalPrimeState (primeTransferDelta q a b)) ∧
    (∀ (D : ℕ) (v z : I →₀ ℕ), (∀ i, v i < p ^ D ∧ z i < p ^ D) →
      primeAutomatonCompute p D v z = primeKernel p v z) ∧
    (∀ q₁ q₂ : PrimeTransferState p I, q₁ ≠ q₂ →
      ∃ w : List ((I → Fin p) × (I → Fin p)),
        primeAutomatonOutput (w.foldl (fun q col ↦ primeTransferDelta q col.1 col.2) q₁) ≠
        primeAutomatonOutput (w.foldl (fun q col ↦ primeTransferDelta q col.1 col.2) q₂)) ∧
    Module.finrank (ZMod p) (transferSubmodule p I) = Fintype.card I + 2 ∧
    (∀ π : PMF I, IsNonDegenerate π → ∀ j : Fin p,
      sourceMeasure π {ω | algPrimeAutomatonOutcome p ω = j} = (p : ℝ≥0∞)⁻¹) ∧
    (∀ (ω : ℕ → I) {t : ℕ}, hittingTime (Hm I p) ω = (t : WithTop ℕ) → 1 ≤ t →
      (algPrimeAutomatonFuel p t ω).2 ≤ t + (Fintype.card I - 1) * t * (Nat.log p t + 1)) ∧
    ((∀ q : TransferState, ∀ dv dz : Fin 2 × Fin 2,
        sectionOp dv dz (evalState q) = evalState (transferDelta q dv dz)) ∧
      (∀ (D : ℕ) (v z : ℕ × ℕ), v.1 < 2 ^ D → v.2 < 2 ^ D → z.1 < 2 ^ D → z.2 < 2 ^ D →
        automatonCompute D v z = binaryKernel v z ∧
        (automatonRun D v z ∈ acceptStates ↔ binaryKernel v z = 1)) ∧
      (∀ π : PMF (Fin 2), IsNonDegenerate π → ∀ j : Fin 2,
        sourceMeasure π {ω | algAutomatonOutcome ω = j} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ (ω : ℕ → Fin 2) {t : ℕ}, hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ) → 1 ≤ t →
        (algAutomatonFuel t ω).2 ≤ t + t * (Nat.log 2 t + 1))) := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have ht := thm_transfer_prime (p := p) hcard
  have hd := thm_dimension (p := p) hcard i₀
  have hc := cor_P1_prime (p := p) (I := I)
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.2, hd.2.2, hc.2.2.1, hc.2.2.2,
    ⟨thm_transfer.1, thm_transfer.2.1, cor_P1_binary.2.2.1,
      fun ω {_} ht ht1 ↦ (cor_P1_binary.2.2.2.1 ω ht ht1).2.2.2⟩⟩

/-- **Joint non-vacuity witness** on the symmetric binary source `PMF.uniformFintype (Fin 2)` and
prime modulus `p = 2`: all hypotheses of `mainthm_A`–`mainthm_D`, `prop_per_step`, and
`prop_unified` hold simultaneously. -/
theorem arxiv_2608_20234_joint_nonvacuous :
    let π := PMF.uniformFintype (Fin 2)
    IsNonDegenerate π ∧
    shannonEntropy π ≠ ⊤ ∧
    Fact (Nat.Prime 2) ∧
    IsFairStoppingTime (Fin 2) 2 (hittingTime (Hm (Fin 2) 2)) ∧
    2.83 < shannonLimit π ∧
    expectedHittingTime 2 π <
      (2 : ℝ) / (1 - Real.exp ((1 - (2 : ℝ)) * (renyiEntropy (2 : ℝ≥0∞) π).toReal)) ∧
    (Real.log 2 / (shannonEntropy π).toReal < expectedHittingTime 2 π) ∧
    Fintype.card (PrimeTransferState 2 (Fin 2)) = 7 ∧
    Module.finrank (ZMod 2) (transferSubmodule 2 (Fin 2)) = 4 := by
  let π := PMF.uniformFintype (Fin 2)
  have hπ : IsNonDegenerate π := isNonDegenerate_uniformFintype (I := Fin 2) (by decide)
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH_eq : shannonEntropy π = ENNReal.ofReal (Real.log 2) := by
    rw [shannonEntropy_def]
    simpa [π, Fintype.card_fin] using
      InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card 1
        (fun i : Fin 2 ↦ PMF.uniformFintype_apply i)
  have hH_ne : shannonEntropy π ≠ ⊤ := by rw [hH_eq]; exact ENNReal.ofReal_ne_top
  have hA := mainthm_A (p := 2) hπ
  have hB := mainthm_B hπ
  have hL := lower_bound_strict_nonvacuous_fin2
  have hD := mainthm_D (p := 2) (I := Fin 2) (by decide)
  exact ⟨hπ, hH_ne, hp2, hL.1, hB.2.2.2.1, hA.2.2, hL.2,
    by simpa using hD.1.1, by simpa using hD.2.2.2.2.2.1⟩

end MainTheorems

end Papers.arxiv_2608_20234
