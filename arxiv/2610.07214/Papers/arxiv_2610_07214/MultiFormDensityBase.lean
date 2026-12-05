module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Basic
public import Papers.arxiv_2610_07214.Conjectures
public import Papers.arxiv_2610_07214.Moments
public import Papers.arxiv_2610_07214.Numerics
public import Papers.arxiv_2610_07214.Structure
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical, CRT, and Euler-Product Foundations for Multi-Form Densities (`arXiv:2610.07214`)

This module provides the shared analytic asymptotics, windowed-exponent cardinality bounds,
Chinese Remainder Theorem tuple-merging lemmas, and truncated-sum-to-Euler-product convergence
used in Section 4 of Shen Harman and Dana Paquin, *"The One-Power Erdős Conjecture for Primes
$p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).
-/

namespace Papers.arxiv_2610_07214

public section

/-! ### 1. Analytic Asymptotics and Siegel–Walfisz for $p \equiv 7 \pmod{36}$ -/

/-- For every `n : ℕ` and `c > 0`, `(log x)^n * exp(-c * sqrt(log x)) → 0` as `x → ∞`. -/
theorem tendsto_log_pow_mul_exp_neg_sqrt_log (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x) ^ n * Real.exp (-c * Real.sqrt (Real.log x)))
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun x : ℝ ↦ c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)).comp hu).const_mul
    (1 / c ^ (2 * n))
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hpow_eq : (Real.log x) ^ n = (1 / c ^ (2 * n)) * (c * Real.sqrt (Real.log x)) ^ (2 * n) := by
    calc (Real.log x) ^ n
        = ((Real.sqrt (Real.log x)) ^ 2) ^ n := by rw [Real.sq_sqrt (Real.log_nonneg hx)]
      _ = (Real.sqrt (Real.log x)) ^ (2 * n) := by rw [← pow_mul]
      _ = (1 / c ^ (2 * n)) * (c * Real.sqrt (Real.log x)) ^ (2 * n) := by
          rw [mul_pow, one_div, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  dsimp only [Function.comp_def]
  rw [hpow_eq, mul_assoc, ← neg_mul_eq_neg_mul]

/-- For every `n : ℕ`, `(Real.log x) ^ n / x → 0` as `x → ∞`. -/
theorem tendsto_log_pow_div_self (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ n / x) Filter.atTop (nhds 0) := by
  refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

/-- Relative to `N / Real.log N`, `Nat.primeCountingMod N 36 7` converges to `1 / 12`. -/
theorem tendsto_primeCountingMod_36_7_div_div_log :
    Filter.Tendsto (fun N : ℝ ↦ (Nat.primeCountingMod N 36 7 : ℝ) / (N / Real.log N))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  obtain ⟨c₃, hc₃, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, _, hC⟩ := hsw 1 zero_lt_one
  have hcop : IsCoprime (7 : ℤ) ((36 : ℕ) : ℤ) := ⟨-5, 1, by norm_num⟩
  have h36tot : ((36 : ℕ).totient : ℝ) = 12 := by
    norm_num [show (36 : ℕ).totient = 12 by decide]
  have hli : Filter.Tendsto (fun N : ℝ ↦ TauCeti.Real.logIntegral N * Real.log N / (12 * N))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    simpa [div_div, mul_comm] using
      TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.div_const (12 : ℝ)
  have herr : Filter.Tendsto
      (fun N : ℝ ↦ (Nat.primeCountingMod N 36 7 : ℝ) / (N / Real.log N) -
        TauCeti.Real.logIntegral N * Real.log N / (12 * N))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hmaj := (tendsto_log_pow_mul_exp_neg_sqrt_log 1 hc₃).const_mul C
    rw [mul_zero] at hmaj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 36)] with N hN
    have hlog36 : (36 : ℝ) ≤ Real.log N := by
      simpa using Real.log_le_log (Real.exp_pos 36) hN
    have hN2 : 2 ≤ N :=
      (by linarith [Real.add_one_le_exp (36 : ℝ)] : (2 : ℝ) ≤ Real.exp 36).trans hN
    have hbd := hC N hN2 36 (by decide) (by simpa using hlog36) 7 hcop
    rw [h36tot] at hbd
    have hden_pos : 0 < N / Real.log N := div_pos (by linarith) (by linarith)
    have hsub_eq : (Nat.primeCountingMod N 36 7 : ℝ) / (N / Real.log N) -
        TauCeti.Real.logIntegral N * Real.log N / (12 * N) =
        ((Nat.primeCountingMod N 36 7 : ℝ) - TauCeti.Real.logIntegral N / 12) /
          (N / Real.log N) := by field_simp
    rw [Real.norm_eq_abs, hsub_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |(Nat.primeCountingMod N 36 7 : ℝ) - TauCeti.Real.logIntegral N / 12|
        ≤ C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) := hbd
      _ = C * ((Real.log N) ^ 1 * Real.exp (-c₃ * Real.sqrt (Real.log N))) *
            (N / Real.log N) := by field_simp
  simpa using herr.add hli

/-- `(N / Real.log N) / Nat.primeCountingMod N 36 7 → 12` as `N → ∞`. -/
theorem tendsto_div_log_div_primeCountingMod_36_7 :
    Filter.Tendsto (fun N : ℝ ↦ (N / Real.log N) / (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (12 : ℝ)) := by
  have hinv := tendsto_primeCountingMod_36_7_div_div_log.inv₀ (by norm_num)
  rw [one_div, inv_inv] at hinv
  exact hinv.congr fun N ↦ by rw [inv_div]

/-- `(TauCeti.Real.logIntegral N / 12) / Nat.primeCountingMod N 36 7 → 1` as `N → ∞`. -/
theorem tendsto_logIntegral_div_twelve_div_primeCountingMod_36_7 :
    Filter.Tendsto
      (fun N : ℝ ↦ (TauCeti.Real.logIntegral N / 12) / (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hli : Filter.Tendsto (fun N : ℝ ↦ (TauCeti.Real.logIntegral N / 12) / (N / Real.log N))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    refine (TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.div_const (12 : ℝ)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with N hN
    have hN0 : N ≠ 0 := by linarith
    have hlog0 : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    field_simp
  have hmul := hli.mul tendsto_div_log_div_primeCountingMod_36_7
  rw [show (1 / 12 : ℝ) * 12 = 1 by norm_num] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with N hN
  have hN0 : N ≠ 0 := by linarith
  have hlog0 : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  have hden : N / Real.log N ≠ 0 := div_ne_zero hN0 hlog0
  field_simp

/-- `Nat.primeCountingMod N 36 7 → ∞` as `N → ∞`. -/
theorem tendsto_primeCountingMod_36_7_atTop :
    Filter.Tendsto (fun N : ℝ ↦ (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop Filter.atTop := by
  have h := tendsto_primeCountingMod_36_7_div_div_log.pos_mul_atTop (by norm_num)
    TauCeti.Real.tendsto_div_log_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with N hN
  have hden : N / Real.log N ≠ 0 := div_ne_zero (by linarith) (Real.log_pos hN).ne'
  exact div_mul_cancel₀ _ hden

/-- For `7 ≤ N`, `0 < Nat.primeCountingMod N 36 7`. -/
theorem primeCountingMod_36_7_pos {N : ℝ} (hN : 7 ≤ N) :
    0 < Nat.primeCountingMod N 36 7 := by
  rw [Nat.primeCountingMod_def, Finset.card_pos]
  exact ⟨7, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by decide, Nat.le_floor hN⟩, by decide, Int.ModEq.rfl⟩⟩

/-! ### 2. Admissible Window Cardinality Bound -/

private lemma card_filter_mod_six_ne_four (r : ℕ) (hr : r < 6) :
    ((Finset.range 20).filter fun j : ℕ ↦ (r + j) % 6 ≠ 4).card ≤ 17 := by
  interval_cases r <;> decide

/-- Any finite set `A : Finset ℕ` of admissible exponents contained in a window of width at
most `19` has at most `17` elements. -/
theorem card_admissible_window_le_seventeen {A : Finset ℕ}
    (hA_adm : ∀ a ∈ A, IsAdmissibleExponent a)
    (hA_win : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19) :
    A.card ≤ 17 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m := A.min' hne
    have hfilt : A ⊆ ((Finset.range 20).filter (fun j ↦ (m % 6 + j) % 6 ≠ 4)).image
        (fun j ↦ m + j) := by
      intro a ha
      have hma : m ≤ a := A.min'_le a ha
      have hgap : a - m ≤ 19 := hA_win m (A.min'_mem hne) a ha hma
      have hadm : a % 6 ≠ 4 := isAdmissibleExponent_iff.mp (hA_adm a ha)
      exact Finset.mem_image.mpr ⟨a - m,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    exact (Finset.card_le_card hfilt).trans <|
      Finset.card_image_le.trans (card_filter_mod_six_ne_four (m % 6) (Nat.mod_lt m (by decide)))

/-! ### 3. CRT Merging and Pairwise-Coprime Divisor Tuples -/

/-- A `t`-tuple `d : Fin t → ℕ` is a *good divisor tuple* if each entry is squarefree, coprime to
`6`, and the entries are pairwise coprime. -/
def IsGoodDivisorTuple {t : ℕ} (d : Fin t → ℕ) : Prop :=
  (∀ i : Fin t, Squarefree (d i)) ∧
    (∀ i : Fin t, Nat.Coprime (d i) 6) ∧
    Pairwise (fun i j ↦ Nat.Coprime (d i) (d j))

/-- Definitional equality for `IsGoodDivisorTuple`. -/
theorem isGoodDivisorTuple_def {t : ℕ} (d : Fin t → ℕ) :
    IsGoodDivisorTuple d =
      ((∀ i : Fin t, Squarefree (d i)) ∧
        (∀ i : Fin t, Nat.Coprime (d i) 6) ∧
        Pairwise (fun i j ↦ Nat.Coprime (d i) (d j))) := by
  rfl

/-- Unfolding equivalence for `IsGoodDivisorTuple`. -/
@[simp, grind =]
theorem isGoodDivisorTuple_iff {t : ℕ} {d : Fin t → ℕ} :
    IsGoodDivisorTuple d ↔
      (∀ i : Fin t, Squarefree (d i)) ∧
        (∀ i : Fin t, Nat.Coprime (d i) 6) ∧
        Pairwise (fun i j ↦ Nat.Coprime (d i) (d j)) := by
  rw [isGoodDivisorTuple_def]

instance instDecidablePredIsGoodDivisorTuple (t : ℕ) :
    DecidablePred (@IsGoodDivisorTuple t) := fun d ↦
  decidable_of_iff
    ((∀ i : Fin t, Squarefree (d i)) ∧ (∀ i : Fin t, Nat.Coprime (d i) 6) ∧
      ∀ i j : Fin t, i ≠ j → Nat.Coprime (d i) (d j))
    (by simp [isGoodDivisorTuple_iff, Pairwise])

private lemma finset_prod_coprime_left {ι : Type*} {s : Finset ι} {f : ι → ℕ} {m : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij ↦ hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij)
        fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

/-- Totient of a product of pairwise coprime natural numbers equals the product of totients. -/
theorem finset_prod_totient_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Nat.totient_mul hcop_a, ih fun i hi j hj hij ↦
      hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij]

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {f : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.dvd_one] at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma coprime_finset_prod_of_disjoint {s₁ s₂ : Finset ℕ}
    (hs₁ : ∀ p ∈ s₁, p.Prime) (hs₂ : ∀ p ∈ s₂, p.Prime) (hdisj : Disjoint s₁ s₂) :
    Nat.Coprime (∏ p ∈ s₁, p) (∏ p ∈ s₂, p) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ ?_
  obtain ⟨q₁, hq₁, hpq₁⟩ := prime_dvd_finset_prod hp h1
  obtain ⟨q₂, hq₂, hpq₂⟩ := prime_dvd_finset_prod hp h2
  have hpe1 := (Nat.prime_dvd_prime_iff_eq hp (hs₁ q₁ hq₁)).mp hpq₁
  have hpe2 := (Nat.prime_dvd_prime_iff_eq hp (hs₂ q₂ hq₂)).mp hpq₂
  exact Finset.disjoint_left.mp hdisj (hpe1 ▸ hq₁) (hpe2 ▸ hq₂)

private lemma coprime_six_of_primeFactors_five_le {d : ℕ} (hd0 : d ≠ 0)
    (hm : ∀ q ∈ d.primeFactors, 5 ≤ q) : Nat.Coprime d 6 := by
  have h2 : ¬ 2 ∣ d := fun h ↦ by
    have := hm 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hd0⟩); omega
  have h3 : ¬ 3 ∣ d := fun h ↦ by
    have := hm 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hd0⟩); omega
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm

/-- Chinese Remainder Theorem for a good divisor tuple `d : Fin t → ℕ`: merges `p ≡ 7 [MOD 36]`
and `d i ^ 2 ∣ p - 2 ^ a i` into a single coprime residue class `u` modulo `36 * ∏ i, d i ^ 2`. -/
theorem crt_goodTuple_exists {t : ℕ} (a d : Fin t → ℕ) (hd : IsGoodDivisorTuple d) :
    ∃ u : ℕ,
      u < 36 * ∏ i : Fin t, d i ^ 2 ∧
        IsCoprime (u : ℤ) ((36 * ∏ i : Fin t, d i ^ 2 : ℕ) : ℤ) ∧
        (36 * ∏ i : Fin t, d i ^ 2 : ℕ).totient =
          12 * ∏ i : Fin t, (d i ^ 2).totient ∧
        ∀ p : ℕ, (∀ i : Fin t, 2 ^ a i ≤ p) →
          ((p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i) ↔
            (p : ℤ) ≡ (u : ℤ) [ZMOD ((36 * ∏ i : Fin t, d i ^ 2 : ℕ) : ℤ)]) := by
  obtain ⟨hd_sq, hd_cop6, hd_pair⟩ := isGoodDivisorTuple_iff.mp hd
  let r : Option (Fin t) → ℕ | none => 7 | some i => 2 ^ a i
  let s : Option (Fin t) → ℕ | none => 36 | some i => d i ^ 2
  have hs : ∀ x ∈ (Finset.univ : Finset (Option (Fin t))), s x ≠ 0 := fun x _ ↦ by
    rcases x with _ | i
    · dsimp only [s]; decide
    · exact pow_ne_zero 2 (hd_sq i).ne_zero
  have pp : (↑(Finset.univ : Finset (Option (Fin t))) : Set (Option (Fin t))).Pairwise
      (Function.onFun Nat.Coprime s) := by
    intro x _ y _ hxy; dsimp only [Function.onFun]
    rcases x with _ | i <;> rcases y with _ | j
    · exact False.elim (hxy rfl)
    · simpa [s, show (36 : ℕ) = 6 ^ 2 by norm_num] using (hd_cop6 j).symm.pow 2 2
    · simpa [s, show (36 : ℕ) = 6 ^ 2 by norm_num] using (hd_cop6 i).pow 2 2
    · exact (hd_pair fun h ↦ hxy (congrArg some h)).pow 2 2
  let M : ℕ := 36 * ∏ i : Fin t, d i ^ 2
  have hM_eq : ∏ x : Option (Fin t), s x = M := Fintype.prod_option s
  have hM_pos : 0 < M := hM_eq ▸ Finset.prod_pos fun x hx ↦ Nat.pos_of_ne_zero (hs x hx)
  let crt := Nat.chineseRemainderOfFinset r s Finset.univ hs pp
  let u : ℕ := crt.1 % M
  have hu_mod : ∀ x : Option (Fin t), u ≡ r x [MOD s x] := fun x ↦
    ((Nat.mod_modEq crt.1 M).of_dvd (hM_eq ▸ Finset.dvd_prod_of_mem s (Finset.mem_univ x))).trans
      (crt.2 x (Finset.mem_univ x))
  have hu_cop : IsCoprime (u : ℤ) (M : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, ← hM_eq, Nat.coprime_fintype_prod_right_iff]
    intro x
    rw [Nat.coprime_iff_gcd_eq_one, (hu_mod x).gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    rcases x with _ | i
    · dsimp only [r, s]; decide
    · dsimp only [r, s]
      exact (((hd_cop6 i).symm.coprime_dvd_left (by decide : 2 ∣ 6)).pow_left
        (a i)).pow_right 2
  have htot : M.totient = 12 * ∏ i : Fin t, (d i ^ 2).totient := by
    have hcop36 : Nat.Coprime 36 (∏ i : Fin t, d i ^ 2) :=
      Nat.coprime_fintype_prod_right_iff.mpr fun i ↦ by
        simpa [show (36 : ℕ) = 6 ^ 2 by norm_num] using (hd_cop6 i).symm.pow 2 2
    have hpair_sq : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).Pairwise
        (fun i j ↦ Nat.Coprime (d i ^ 2) (d j ^ 2)) := fun i _ j _ hij ↦ (hd_pair hij).pow 2 2
    rw [show M = 36 * ∏ i : Fin t, d i ^ 2 by rfl, Nat.totient_mul hcop36,
      show (36 : ℕ).totient = 12 by decide,
      finset_prod_totient_of_pairwise_coprime Finset.univ (fun i ↦ d i ^ 2) hpair_sq]
  refine ⟨u, Nat.mod_lt crt.1 hM_pos, hu_cop, htot, fun p hp_ge ↦ ?_⟩
  have hmod_opt : (p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i) ↔
      ∀ x : Option (Fin t), p ≡ r x [MOD s x] := by
    refine ⟨?_, fun hx ↦ ⟨hx none, fun i ↦ (Nat.modEq_iff_dvd' (hp_ge i)).mp (hx (some i)).symm⟩⟩
    rintro ⟨hp36, hdvd⟩ x
    rcases x with _ | i
    · exact hp36
    · exact ((Nat.modEq_iff_dvd' (hp_ge i)).mpr (hdvd i)).symm
  rw [hmod_opt]
  refine ⟨fun hpx ↦ ?_, fun hpu x ↦ ?_⟩
  · have hdvd_x : ∀ x ∈ (Finset.univ : Finset (Option (Fin t))), s x ∣ ((u : ℤ) - (p : ℤ)).natAbs :=
      fun x _ ↦ Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp ((hpx x).trans (hu_mod x).symm))
    have hM_dvd : M ∣ ((u : ℤ) - (p : ℤ)).natAbs :=
      hM_eq ▸ finset_prod_coprime_left (fun x _ y _ hxy ↦ pp (by simp) (by simp) hxy) hdvd_x
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hM_dvd)
  · have hx_dvd : s x ∣ M := hM_eq ▸ Finset.dvd_prod_of_mem s (Finset.mem_univ x)
    exact ((Int.natCast_modEq_iff.mp hpu).of_dvd hx_dvd).trans (hu_mod x)

/-- Approximation of the restricted prime count on `Ioc c_max ⌊N⌋₊` by `Nat.primeCountingMod`. -/
theorem abs_card_goodTuple_sub_primeCountingMod_le {t : ℕ} (a d : Fin t → ℕ)
    (c_max : ℕ) (hc : ∀ i : Fin t, 2 ^ a i ≤ c_max) (N : ℝ) (M u : ℕ)
    (hcrt : ∀ p : ℕ, (∀ i : Fin t, 2 ^ a i ≤ p) →
      ((p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i) ↔
        (p : ℤ) ≡ (u : ℤ) [ZMOD (M : ℤ)])) :
    |(((Finset.Ioc c_max ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i).card : ℝ) -
      (Nat.primeCountingMod N M (u : ℤ) : ℝ)| ≤ (c_max : ℝ) := by
  classical
  let s₁ := (Finset.Ioc c_max ⌊N⌋₊).filter fun p : ℕ ↦
    p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i
  let s₂ := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
    p.Prime ∧ (p : ℤ) ≡ (u : ℤ) [ZMOD (M : ℤ)]
  have hs₁_sub : s₁ ⊆ s₂ := fun p hp ↦ by
    obtain ⟨hIoc, hp_pr, hp36, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpc, hpN⟩ := Finset.mem_Ioc.mp hIoc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hp_pr,
      (hcrt p fun i ↦ (hc i).trans hpc.le).mp ⟨hp36, hdvd⟩⟩
  have hs_diff : s₂ \ s₁ ⊆ Finset.Icc 1 c_max := fun p hp ↦ by
    obtain ⟨hp₂, hp₁⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hIcc, hp_pr, hmod⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hIcc
    refine Finset.mem_Icc.mpr ⟨hp1, ?_⟩
    by_contra hgt
    have hpc : c_max < p := Nat.lt_of_not_ge hgt
    obtain ⟨hp36, hdvd⟩ := (hcrt p fun i ↦ (hc i).trans hpc.le).mpr hmod
    exact hp₁ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpc, hpN⟩, hp_pr, hp36, hdvd⟩)
  have hcard_le : s₁.card ≤ s₂.card := Finset.card_le_card hs₁_sub
  have hdiff_le : s₂.card - s₁.card ≤ c_max := by
    rw [← Finset.card_sdiff_of_subset hs₁_sub]
    calc (s₂ \ s₁).card ≤ (Finset.Icc 1 c_max).card := Finset.card_le_card hs_diff
      _ = c_max := by rw [Nat.card_Icc]; omega
  rw [Nat.primeCountingMod_def]
  change |((s₁.card : ℝ) - (s₂.card : ℝ))| ≤ (c_max : ℝ)
  have h2 : (s₂.card : ℝ) - (s₁.card : ℝ) ≤ (c_max : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hdiff_le
    rwa [Nat.cast_sub hcard_le] at h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcard_le))]
  exact h2

/-- Any tuple `d : Fin t → ℕ` of squarefree divisors with `d i ^ 2 ∣ p - 2 ^ a i` across an
admissible window of width `≤ 19` must be a good divisor tuple. -/
theorem isGoodDivisorTuple_of_dvd_sub_two_pow {t p : ℕ} (hp36 : p ≡ 7 [MOD 36])
    {a d : Fin t → ℕ} (ha_adm : ∀ i : Fin t, IsAdmissibleExponent (a i))
    (ha_win : ∀ i j : Fin t, a i ≤ a j → a j - a i ≤ 19)
    (ha_inj : Function.Injective a) (hlt : ∀ i : Fin t, 2 ^ a i < p)
    (hd_sq : ∀ i : Fin t, Squarefree (d i)) (hdvd : ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i) :
    IsGoodDivisorTuple d := by
  refine isGoodDivisorTuple_iff.mpr ⟨hd_sq, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h2 : ¬ 2 ∣ d i := fun h2d ↦ nat_not_four_dvd_sub_two_pow hp36 (hlt i)
      (dvd_trans (by simpa using pow_dvd_pow_of_dvd h2d 2) (hdvd i))
    have h3 : ¬ 3 ∣ d i := fun h3d ↦
      (nat_nine_dvd_sub_two_pow_iff_not_admissible hp36 (hlt i).le).mp
        (dvd_trans (by simpa using pow_dvd_pow_of_dvd h3d 2) (hdvd i)) (ha_adm i)
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  · by_contra hncop
    dsimp only at hncop
    have hgcd_ne : (d i).gcd (d j) ≠ 1 := by rwa [Nat.coprime_iff_gcd_eq_one] at hncop
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hqi : q ^ 2 ∣ p - 2 ^ a i :=
      dvd_trans (pow_dvd_pow_of_dvd (hqd.trans (Nat.gcd_dvd_left _ _)) 2) (hdvd i)
    have hqj : q ^ 2 ∣ p - 2 ^ a j :=
      dvd_trans (pow_dvd_pow_of_dvd (hqd.trans (Nat.gcd_dvd_right _ _)) 2) (hdvd j)
    have hq5 := five_le_prime_of_sq_dvd_nat_sub_two_pow hp36 (hlt i) (ha_adm i) hq hqi
    rcases lt_or_gt_of_ne (fun h ↦ hij (ha_inj h)) with hlt_ij | hlt_ji
    · exact windowed_separation_nat_pairwise hp36 (ha_adm i) (ha_adm j) hlt_ij
        (ha_win i j hlt_ij.le) (hlt j) hq hq5 ⟨hqi, hqj⟩
    · exact windowed_separation_nat_pairwise hp36 (ha_adm j) (ha_adm i) hlt_ji
        (ha_win j i hlt_ji.le) (hlt i) hq hq5 ⟨hqj, hqi⟩

/-! ### 4. Truncated Tuple Sums and Euler-Product Convergence -/

/-- The finite set of good divisor `t`-tuples with all coordinates in `[1, B]`. -/
def goodTuplesUpTo (t B : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 B).filter (@IsGoodDivisorTuple t)

/-- Definitional equality for `goodTuplesUpTo`. -/
theorem goodTuplesUpTo_def (t B : ℕ) :
    goodTuplesUpTo t B =
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 B).filter (@IsGoodDivisorTuple t) := by
  rfl

/-- Membership characterization for `goodTuplesUpTo`. -/
@[simp, grind =]
theorem mem_goodTuplesUpTo {t B : ℕ} {d : Fin t → ℕ} :
    d ∈ goodTuplesUpTo t B ↔ (∀ i : Fin t, 1 ≤ d i ∧ d i ≤ B) ∧ IsGoodDivisorTuple d := by
  rw [goodTuplesUpTo_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

/-- The finite set of good divisor `t`-tuples whose coordinates have all prime factors in
`[5, M]`. -/
def goodTuplesPrimeLE (t M : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦
    ((Nat.primesLE M).filter (5 ≤ ·)).powerset.image (fun s ↦ ∏ q ∈ s, q)).filter
    (@IsGoodDivisorTuple t)

/-- Definitional equality for `goodTuplesPrimeLE`. -/
theorem goodTuplesPrimeLE_def (t M : ℕ) :
    goodTuplesPrimeLE t M =
      (Fintype.piFinset fun _ : Fin t ↦
        ((Nat.primesLE M).filter (5 ≤ ·)).powerset.image (fun s ↦ ∏ q ∈ s, q)).filter
        (@IsGoodDivisorTuple t) := by
  rfl

private lemma prod_primes_props (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < (∏ p ∈ s, p) ∧ Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s ∧
      ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card ∧
      (((∏ p ∈ s, p) ^ 2).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hns ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hd_pos, hd_sq, hd_pf, hd_mu, hd_tot⟩ := ih hs'
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hs' q hq)).mpr fun h ↦ hns (h ▸ hq)
    rw [Finset.prod_insert hns, Finset.card_insert_of_notMem hns, Finset.prod_insert hns]
    refine ⟨Nat.mul_pos hp.pos hd_pos, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hd_sq⟩, ?_,
      ?_, ?_⟩
    · rw [Nat.primeFactors_mul hp.ne_zero hd_pos.ne', hp.primeFactors, hd_pf, Finset.insert_eq]
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp, hd_mu, pow_succ']
    · rw [mul_pow, Nat.totient_mul (hcop.pow 2 2), Nat.totient_prime_pow hp (by decide : 0 < 2)]
      push_cast; rw [Nat.cast_sub hp.one_le, hd_tot]; push_cast; ring

private lemma mem_smooth_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (d : ℕ) :
    d ∈ P.powerset.image (fun s ↦ ∏ p ∈ s, p) ↔ Squarefree d ∧ d.primeFactors ⊆ P := by
  rw [Finset.mem_image]
  refine ⟨?_, fun ⟨hsq, hsub⟩ ↦
    ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hsq⟩⟩
  rintro ⟨s, hs, rfl⟩
  have hsub := Finset.mem_powerset.mp hs
  obtain ⟨_, hsq, hpf, _, _⟩ := prod_primes_props s fun p hp ↦ hP p (hsub hp)
  rw [hpf]; exact ⟨hsq, hsub⟩

/-- Membership characterization for `goodTuplesPrimeLE`. -/
@[simp, grind =]
theorem mem_goodTuplesPrimeLE {t M : ℕ} {d : Fin t → ℕ} :
    d ∈ goodTuplesPrimeLE t M ↔
      IsGoodDivisorTuple d ∧
        ∀ i : Fin t, (d i).primeFactors ⊆ (Nat.primesLE M).filter (5 ≤ ·) := by
  let P : Finset ℕ := (Nat.primesLE M).filter (5 ≤ ·)
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  rw [goodTuplesPrimeLE_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun ⟨hpi, hd⟩ ↦ ⟨hd, fun i ↦ ((mem_smooth_iff P hP (d i)).mp (hpi i)).2⟩,
    fun ⟨hd, hsub⟩ ↦ ⟨fun i ↦ (mem_smooth_iff P hP (d i)).mpr
      ⟨(isGoodDivisorTuple_iff.mp hd).1 i, hsub i⟩, hd⟩⟩

/-- Prime factors of a finite product of nonzero naturals equal the biUnion of their prime
factors. -/
theorem primeFactors_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).primeFactors = s.biUnion fun i ↦ (f i).primeFactors := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0),
      ih hs0, Finset.biUnion_insert]

private lemma card_fiber_goodTuplesPrimeLE {t M : ℕ} {s : Finset ℕ}
    (hsP : s ⊆ (Nat.primesLE M).filter (5 ≤ ·)) :
    ((goodTuplesPrimeLE t M).filter
      (fun d ↦ (∏ i : Fin t, d i).primeFactors = s)).card = t ^ s.card := by
  classical
  have hs_pr : ∀ q ∈ s, q.Prime :=
    fun q hq ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (hsP hq)).1
  let fiberSet (φ : ↥s → Fin t) (i : Fin t) : Finset ℕ :=
    s.filter fun q ↦ ∃ h : q ∈ s, φ ⟨q, h⟩ = i
  let mkTuple (φ : ↥s → Fin t) : Fin t → ℕ := fun i ↦ ∏ q ∈ fiberSet φ i, q
  have h_disj : ∀ (φ : ↥s → Fin t) {i j : Fin t}, i ≠ j →
      Disjoint (fiberSet φ i) (fiberSet φ j) := fun φ i j hij ↦
    Finset.disjoint_left.mpr fun q hqi hqj ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_filter.mp hqi
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hqj
      exact hij h2
  have h_biUnion : ∀ (φ : ↥s → Fin t),
      (Finset.univ : Finset (Fin t)).biUnion (fiberSet φ) = s := fun φ ↦ by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fiberSet]
    exact ⟨fun ⟨_, hqs, _⟩ ↦ hqs, fun hqs ↦ ⟨φ ⟨q, hqs⟩, hqs, hqs, rfl⟩⟩
  have h_prod : ∀ φ : ↥s → Fin t, ∏ i : Fin t, mkTuple φ i = ∏ q ∈ s, q := fun φ ↦
    (Finset.prod_biUnion (fun i _ j _ hij ↦ h_disj φ hij)).symm.trans (by rw [h_biUnion φ])
  have hcard_fun : (Finset.univ : Finset (↥s → Fin t)).card = t ^ s.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  refine (Finset.card_bij (fun φ _ ↦ mkTuple φ) ?_ ?_ ?_).symm.trans hcard_fun
  · intro φ _
    have hpr_i : ∀ i q, q ∈ fiberSet φ i → q.Prime :=
      fun i q hq ↦ hs_pr q (Finset.mem_filter.mp hq).1
    refine Finset.mem_filter.mpr
      ⟨mem_goodTuplesPrimeLE.mpr ⟨isGoodDivisorTuple_iff.mpr ⟨?_, ?_, ?_⟩, fun i ↦ ?_⟩, ?_⟩
    · exact fun i ↦ (prod_primes_props (fiberSet φ i) (hpr_i i)).2.1
    · intro i
      obtain ⟨hpos, _, hpf, _, _⟩ := prod_primes_props (fiberSet φ i) (hpr_i i)
      refine coprime_six_of_primeFactors_five_le hpos.ne' fun q hq ↦ ?_
      rw [hpf] at hq
      exact (Finset.mem_filter.mp (hsP (Finset.mem_filter.mp hq).1)).2
    · exact fun i j hij ↦ coprime_finset_prod_of_disjoint (hpr_i i) (hpr_i j) (h_disj φ hij)
    · rw [(prod_primes_props (fiberSet φ i) (hpr_i i)).2.2.1]
      exact (Finset.filter_subset _ s).trans hsP
    · rw [h_prod φ]; exact (prod_primes_props s hs_pr).2.2.1
  · intro φ₁ _ φ₂ _ heq
    funext ⟨q, hqs⟩
    have hq_pr := hs_pr q hqs
    have hq_dvd1 : q ∣ mkTuple φ₁ (φ₁ ⟨q, hqs⟩) :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hqs, hqs, rfl⟩)
    have hq_dvd2 : q ∣ mkTuple φ₂ (φ₁ ⟨q, hqs⟩) := by rw [← congrFun heq _]; exact hq_dvd1
    obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod hq_pr hq_dvd2
    obtain ⟨hrs, _, hr_eq⟩ := Finset.mem_filter.mp hr_mem
    have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr r hrs)).mp hqr
    subst hqr_eq; exact hr_eq.symm
  · intro d hd
    obtain ⟨hd_mem, hpf_eq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_sq, _, hd_pair⟩ := isGoodDivisorTuple_iff.mp (mem_goodTuplesPrimeLE.mp hd_mem).1
    have hprod_pf : (∏ i : Fin t, d i).primeFactors =
        Finset.univ.biUnion fun i : Fin t ↦ (d i).primeFactors :=
      primeFactors_finset_prod_of_ne_zero Finset.univ d fun i _ ↦ (hd_sq i).ne_zero
    have h_ex : ∀ q : ↥s, ∃ i : Fin t, q.1 ∈ (d i).primeFactors := fun ⟨q, hqs⟩ ↦ by
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using
        (hprod_pf ▸ hpf_eq.symm ▸ hqs : q ∈ Finset.univ.biUnion fun i : Fin t ↦ (d i).primeFactors)
    let φ : ↥s → Fin t := fun q ↦ Classical.choose (h_ex q)
    refine ⟨φ, Finset.mem_univ φ, funext fun i ↦ ?_⟩
    have hpf_i : fiberSet φ i = (d i).primeFactors := by
      ext q; simp only [fiberSet, Finset.mem_filter]
      refine ⟨fun ⟨_, hqs', hφ⟩ ↦ ?_, fun hqd ↦ ?_⟩
      · have hmem := Classical.choose_spec (h_ex ⟨q, hqs'⟩)
        change q ∈ (d (φ ⟨q, hqs'⟩)).primeFactors at hmem; rwa [hφ] at hmem
      · have hqs : q ∈ s := hpf_eq ▸ hprod_pf ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hqd⟩
        refine ⟨hqs, hqs, ?_⟩
        by_contra hne
        have hmem := Classical.choose_spec (h_ex ⟨q, hqs⟩)
        change q ∈ (d (φ ⟨q, hqs⟩)).primeFactors at hmem
        exact (Nat.prime_of_mem_primeFactors hqd).not_dvd_one ((hd_pair (Ne.symm hne)) ▸
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqd) (Nat.dvd_of_mem_primeFactors hmem))
    dsimp only [mkTuple]; rw [hpf_i, Nat.prod_primeFactors_of_squarefree (hd_sq i)]

/-- Finite Euler-product identity on `goodTuplesPrimeLE t M`. -/
theorem sum_goodTuplesPrimeLE_eq_prod (t M : ℕ) :
    ∑ d ∈ goodTuplesPrimeLE t M,
      (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) /
        ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ) =
    ∏ q ∈ (Nat.primesLE M).filter (5 ≤ ·),
      (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
  let P : Finset ℕ := (Nat.primesLE M).filter (5 ≤ ·)
  have hmaps : ∀ d ∈ goodTuplesPrimeLE t M, (∏ i : Fin t, d i).primeFactors ∈ P.powerset := by
    intro d hd
    obtain ⟨hd_good, hsub⟩ := mem_goodTuplesPrimeLE.mp hd
    rw [Finset.mem_powerset, primeFactors_finset_prod_of_ne_zero Finset.univ d
      fun i _ ↦ ((isGoodDivisorTuple_iff.mp hd_good).1 i).ne_zero]
    exact Finset.biUnion_subset.mpr fun i _ ↦ hsub i
  let f : (Fin t → ℕ) → ℝ := fun d ↦
    (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) /
      ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ)
  change ∑ d ∈ goodTuplesPrimeLE t M, f d = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  have hfib : ∀ s ∈ P.powerset,
      (∑ d ∈ goodTuplesPrimeLE t M with (∏ i : Fin t, d i).primeFactors = s, f d) =
        ∏ q ∈ s, (-(t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
    intro s hs
    have hsP := Finset.mem_powerset.mp hs
    have hs_pr : ∀ q ∈ s, q.Prime :=
      fun q hq ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (hsP hq)).1
    have hconst : ∀ d ∈ (goodTuplesPrimeLE t M).filter
        (fun d ↦ (∏ i : Fin t, d i).primeFactors = s),
        f d = (-1 : ℝ) ^ s.card / ∏ q ∈ s, ((q : ℝ) * ((q : ℝ) - 1)) := by
      intro d hd
      obtain ⟨hd_mem, hpf_eq⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd_sq, _, hd_pair⟩ := isGoodDivisorTuple_iff.mp (mem_goodTuplesPrimeLE.mp hd_mem).1
      have hprod_sq : Squarefree (∏ i : Fin t, d i) := by
        have h : ∀ u : Finset (Fin t), Squarefree (∏ i ∈ u, d i) := fun u ↦ by
          classical
          induction u using Finset.induction_on with
          | empty => simp
          | @insert a u ha ih =>
            rw [Finset.prod_insert ha]
            have hc : Nat.Coprime (d a) (∏ i ∈ u, d i) :=
              Nat.Coprime.prod_right fun i hi ↦ hd_pair (fun h ↦ ha (h ▸ hi))
            exact (Nat.squarefree_mul hc).mpr ⟨hd_sq a, ih⟩
        exact h Finset.univ
      have hprod_eq : ∏ i : Fin t, d i = ∏ q ∈ s, q :=
        hpf_eq ▸ (Nat.prod_primeFactors_of_squarefree hprod_sq).symm
      have hmu_eq : ∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ) = (-1 : ℝ) ^ s.card := by
        have hmuZ : ∏ i : Fin t, ArithmeticFunction.moebius (d i) =
            ArithmeticFunction.moebius (∏ i : Fin t, d i) :=
          (ArithmeticFunction.isMultiplicative_moebius.map_prod d Finset.univ
            fun i _ j _ hij ↦ hd_pair hij).symm
        have hmuR : ∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ) =
            (ArithmeticFunction.moebius (∏ i : Fin t, d i) : ℝ) := by exact_mod_cast hmuZ
        rw [hmuR, hprod_eq, (prod_primes_props s hs_pr).2.2.2.1]; push_cast; rfl
      have htot_eq : ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ) =
          ∏ q ∈ s, ((q : ℝ) * ((q : ℝ) - 1)) := by
        have htotN : ∏ i : Fin t, (d i ^ 2).totient = ((∏ i : Fin t, d i) ^ 2).totient := by
          rw [← finset_prod_totient_of_pairwise_coprime Finset.univ (fun i ↦ d i ^ 2)
            (fun i _ j _ hij ↦ (hd_pair hij).pow 2 2), Finset.prod_pow]
        have htotR : ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ) =
            ((((∏ i : Fin t, d i) ^ 2).totient : ℕ) : ℝ) := by exact_mod_cast htotN
        rw [htotR, hprod_eq, (prod_primes_props s hs_pr).2.2.2.2]
      dsimp only [f]; rw [hmu_eq, htot_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fiber_goodTuplesPrimeLE hsP,
      nsmul_eq_mul, Nat.cast_pow]
    have hprod_neg : ∏ q ∈ s, (-(t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
        ((∏ _q ∈ s, (t : ℝ)) * (∏ _q ∈ s, (-1 : ℝ))) /
          ∏ q ∈ s, ((q : ℝ) * ((q : ℝ) - 1)) := by
      have hterm : ∀ q ∈ s, -(t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
          ((t : ℝ) * (-1 : ℝ)) / ((q : ℝ) * ((q : ℝ) - 1)) := fun q _ ↦ by ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [hprod_neg, Finset.prod_const, Finset.prod_const]; ring
  rw [Finset.sum_congr rfl hfib]
  have hadd : ∀ q ∈ P, 1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
      1 + -(t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := fun q _ ↦ by ring
  rw [Finset.prod_congr rfl hadd, Finset.prod_one_add]

/-- For a finite set `s` of primes, `((∏ q ∈ s, q) ^ 2).totient = ∏ q ∈ s, (q * (q - 1))`. -/
theorem totient_sq_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (((∏ q ∈ s, q) ^ 2).totient : ℝ) = ∏ q ∈ s, ((q : ℝ) * ((q : ℝ) - 1)) :=
  (prod_primes_props s hs).2.2.2.2

end

end Papers.arxiv_2610_07214
