module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Alcocer, Ana Isabel Gómez, Domingo
   Gomez-Perez, "Correlation Bounds and Markov Analysis for Ring-Oscillator TRNGs: A Joint
   Validation Framework", arXiv:2603.13525 (v1), https://arxiv.org/abs/2603.13525. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13525.Correlation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Disproof of Theorem 2 and Literal Eq. (1) Degeneracy

This module formalizes the Case-2 disproof of Theorem 2 (`IEEE-conference-template-062824.tex:
237-268`), relating Maurer's universal statistical test `f_{T_U}(S^M)` (`Eq. (2)`, `L140-154`) to
the order-`k` correlation measure `C_k(S)`, together with literal Eq. (1) degeneracy corollaries
and a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2603_13525.theorem2LowerRHS`, `theorem2UpperRHS`,
  `theorem2LowerRHSNatLog`, `theorem2UpperRHSNatLog`: base-2 and natural-logarithm right-hand
  sides of Theorem 2.
* `Papers.arxiv_2603_13525.Theorem2LowerBound`, `Theorem2UpperBound`,
  `Theorem2LowerBoundNatLog`, `Theorem2UpperBoundNatLog`: lower and upper bound predicates and
  their equivalence lemmas `theorem2UpperBound_iff_natLog`, `theorem2LowerBound_iff_natLog`.
* `Papers.arxiv_2603_13525.maurerTest_eq_prefix`: prefix locality of `maurerTest S k r L` on
  `S^M` when `(r + L) * k ≤ M ≤ N`.
* `Papers.arxiv_2603_13525.correlationMeasureLiteral_theorem2_upper_log_neg`,
  `correlationMeasureLiteral_theorem2_lower_log_neg`,
  `correlationMeasureLiteral_theorem1_hyp_false`: literal Eq. (1) degeneracy consequences.
* `Papers.arxiv_2603_13525.mseq31`, `mseq63`, `alternatingSeq`: counterexample sequences and
  formal refutations of both the upper and lower bounds of Theorem 2 across correlation measures.
* `Papers.arxiv_2603_13525.theorem2_hypotheses_nonvacuous`: simultaneous satisfiability of all
  standing/domain hypotheses and both Theorem 2 bounds on `mseq31`.
-/

public section

namespace Papers.arxiv_2603_13525

open scoped BigOperators

/-! ### Theorem 2 Bounds and Base-2 / Natural-Logarithm Equivalence -/

/-- Lower-bound right-hand side of Theorem 2 using base-2 logarithm. -/
noncomputable def theorem2LowerRHS (k M L : ℕ) (C : ℝ) : ℝ :=
  ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)) *
    Real.logb 2 ((L : ℝ) * ((1 - 2 * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C))))

/-- Unfolding identity for `theorem2LowerRHS`. -/
theorem theorem2LowerRHS_def (k M L : ℕ) (C : ℝ) :
    theorem2LowerRHS k M L C =
      ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)) *
        Real.logb 2 ((L : ℝ) * ((1 - 2 * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)))) := by
  rfl

/-- Upper-bound right-hand side of Theorem 2 using base-2 logarithm. -/
noncomputable def theorem2UpperRHS (k M L : ℕ) (C : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (Real.logb 2 ((L : ℝ) / (M : ℝ)) - Real.logb 2 (((2 : ℝ) ^ k)⁻¹ - C))

/-- Unfolding identity for `theorem2UpperRHS`. -/
theorem theorem2UpperRHS_def (k M L : ℕ) (C : ℝ) :
    theorem2UpperRHS k M L C =
      (2 : ℝ) ^ k * (Real.logb 2 ((L : ℝ) / (M : ℝ)) - Real.logb 2 (((2 : ℝ) ^ k)⁻¹ - C)) := by
  rfl

/-- Lower-bound right-hand side of Theorem 2 using natural logarithm. -/
noncomputable def theorem2LowerRHSNatLog (k M L : ℕ) (C : ℝ) : ℝ :=
  ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)) *
    Real.log ((L : ℝ) * ((1 - 2 * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C))))

/-- Unfolding identity for `theorem2LowerRHSNatLog`. -/
theorem theorem2LowerRHSNatLog_def (k M L : ℕ) (C : ℝ) :
    theorem2LowerRHSNatLog k M L C =
      ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)) *
        Real.log ((L : ℝ) * ((1 - 2 * C) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)))) := by
  rfl

/-- Upper-bound right-hand side of Theorem 2 using natural logarithm. -/
noncomputable def theorem2UpperRHSNatLog (k M L : ℕ) (C : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (Real.log ((L : ℝ) / (M : ℝ)) - Real.log (((2 : ℝ) ^ k)⁻¹ - C))

/-- Unfolding identity for `theorem2UpperRHSNatLog`. -/
theorem theorem2UpperRHSNatLog_def (k M L : ℕ) (C : ℝ) :
    theorem2UpperRHSNatLog k M L C =
      (2 : ℝ) ^ k * (Real.log ((L : ℝ) / (M : ℝ)) - Real.log (((2 : ℝ) ^ k)⁻¹ - C)) := by
  rfl

/-- Lower-bound inequality claimed in Theorem 2 (base-2 logarithm). -/
def Theorem2LowerBound (k M L : ℕ) (C f : ℝ) : Prop :=
  theorem2LowerRHS k M L C ≤ f

/-- Unfolding equivalence for `Theorem2LowerBound`. -/
@[simp]
theorem theorem2LowerBound_iff (k M L : ℕ) (C f : ℝ) :
    Theorem2LowerBound k M L C f ↔ theorem2LowerRHS k M L C ≤ f := by rfl

/-- Upper-bound inequality claimed in Theorem 2 (base-2 logarithm). -/
def Theorem2UpperBound (k M L : ℕ) (C f : ℝ) : Prop :=
  f ≤ theorem2UpperRHS k M L C

/-- Unfolding equivalence for `Theorem2UpperBound`. -/
@[simp]
theorem theorem2UpperBound_iff (k M L : ℕ) (C f : ℝ) :
    Theorem2UpperBound k M L C f ↔ f ≤ theorem2UpperRHS k M L C := by rfl

/-- Lower-bound inequality claimed in Theorem 2 (natural logarithm). -/
def Theorem2LowerBoundNatLog (k M L : ℕ) (C f : ℝ) : Prop :=
  theorem2LowerRHSNatLog k M L C ≤ f

/-- Unfolding equivalence for `Theorem2LowerBoundNatLog`. -/
@[simp]
theorem theorem2LowerBoundNatLog_iff (k M L : ℕ) (C f : ℝ) :
    Theorem2LowerBoundNatLog k M L C f ↔ theorem2LowerRHSNatLog k M L C ≤ f := by rfl

/-- Upper-bound inequality claimed in Theorem 2 (natural logarithm). -/
def Theorem2UpperBoundNatLog (k M L : ℕ) (C f : ℝ) : Prop :=
  f ≤ theorem2UpperRHSNatLog k M L C

/-- Unfolding equivalence for `Theorem2UpperBoundNatLog`. -/
@[simp]
theorem theorem2UpperBoundNatLog_iff (k M L : ℕ) (C f : ℝ) :
    Theorem2UpperBoundNatLog k M L C f ↔ f ≤ theorem2UpperRHSNatLog k M L C := by rfl

private lemma maurerTest_eq_natLog {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) :
    maurerTest S k r L = (Real.log 2)⁻¹ * maurerTestNatLog S k r L := by
  rw [maurerTest_def, maurerTestNatLog_def]
  simp_rw [Real.logb, div_eq_inv_mul, ← Finset.mul_sum]
  ring

private lemma theorem2UpperRHS_eq_natLog (k M L : ℕ) (C : ℝ) :
    theorem2UpperRHS k M L C = (Real.log 2)⁻¹ * theorem2UpperRHSNatLog k M L C := by
  rw [theorem2UpperRHS_def, theorem2UpperRHSNatLog_def, Real.logb, Real.logb]
  ring

private lemma theorem2LowerRHS_eq_natLog (k M L : ℕ) (C : ℝ) :
    theorem2LowerRHS k M L C = (Real.log 2)⁻¹ * theorem2LowerRHSNatLog k M L C := by
  rw [theorem2LowerRHS_def, theorem2LowerRHSNatLog_def, Real.logb]
  ring

/-- Equivalence between the base-2 and natural-logarithm forms of Theorem 2's upper bound. -/
theorem theorem2UpperBound_iff_natLog {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ) (C : ℝ) :
    Theorem2UpperBound k M L C (maurerTest S k r L) ↔
      Theorem2UpperBoundNatLog k M L C (maurerTestNatLog S k r L) := by
  rw [theorem2UpperBound_iff, theorem2UpperBoundNatLog_iff,
    maurerTest_eq_natLog, theorem2UpperRHS_eq_natLog]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr (Real.log_pos (by norm_num)))

/-- Equivalence between the base-2 and natural-logarithm forms of Theorem 2's lower bound. -/
theorem theorem2LowerBound_iff_natLog {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ) (C : ℝ) :
    Theorem2LowerBound k M L C (maurerTest S k r L) ↔
      Theorem2LowerBoundNatLog k M L C (maurerTestNatLog S k r L) := by
  rw [theorem2LowerBound_iff, theorem2LowerBoundNatLog_iff,
    maurerTest_eq_natLog, theorem2LowerRHS_eq_natLog]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr (Real.log_pos (by norm_num)))

/-! ### Prefix Locality of Maurer's Test -/

private lemma maurerBlock_eq_prefix {N : ℕ} (S : Fin N → Fin 2) {k M m : ℕ}
    (hMN : M ≤ N) (hm : (m - 1 + 1) * k ≤ M) :
    maurerBlock S k m =
      maurerBlock (fun i : Fin M ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩) k m := by
  ext j
  rw [maurerBlock_def, maurerBlock_def]
  have hj : j.1 < k := j.2
  have hidxM : k * (m - 1) + j.1 < M := by
    have hmul : (m - 1 + 1) * k = k * (m - 1) + k := by ring
    omega
  simp only [Nat.lt_of_lt_of_le hidxM hMN, ↓reduceDIte, hidxM]

/-- Maurer's test statistic `maurerTest S k r L` depends only on the first `M` bits of `S`
whenever `(r + L) * k ≤ M` and `M ≤ N`. -/
theorem maurerTest_eq_prefix {N : ℕ} (S : Fin N → Fin 2) {k r L M : ℕ}
    (hM : (r + L) * k ≤ M) (hMN : M ≤ N) :
    maurerTest S k r L =
      maurerTest (fun i : Fin M ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩) k r L := by
  rw [maurerTest_def, maurerTest_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnrL : n < r + L := (Finset.mem_Ico.mp hn).2
  have hbn := maurerBlock_eq_prefix S hMN
    ((Nat.mul_le_mul_right k (by omega : n - 1 + 1 ≤ r + L)).trans hM)
  have hsp :
      maurerSpacing S k n =
        maurerSpacing (fun i : Fin M ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩) k n := by
    rw [maurerSpacing_def, maurerSpacing_def]
    dsimp only
    have hset :
        ((Finset.Ico 1 n).filter fun i ↦ maurerBlock S k n = maurerBlock S k (n - i)) =
          ((Finset.Ico 1 n).filter fun i ↦
            maurerBlock (fun t : Fin M ↦ S ⟨t.1, Nat.lt_of_lt_of_le t.2 hMN⟩) k n =
              maurerBlock (fun t : Fin M ↦ S ⟨t.1, Nat.lt_of_lt_of_le t.2 hMN⟩) k (n - i)) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [hbn, maurerBlock_eq_prefix S hMN
        ((Nat.mul_le_mul_right k (by omega : (n - i) - 1 + 1 ≤ r + L)).trans hM)]
    rw [hset]
  rw [hsp]

/-! ### Degeneracy of Literal Eq. (1) in Theorems 1 and 2 -/

/-- Under the literal `1/M`-normalized correlation measure `correlationMeasureLiteral`, the
upper-bound logarithm argument `2^(-k) - C_k(S)` is strictly negative for `1 ≤ k < N`. -/
theorem correlationMeasureLiteral_theorem2_upper_log_neg {N : ℕ} (S : Fin N → Fin 2)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    ((2 : ℝ) ^ k)⁻¹ - correlationMeasureLiteral S k < 0 := by
  rw [correlationMeasureLiteral_eq_one S hkN]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  linarith

/-- Under the literal `1/M`-normalized correlation measure `correlationMeasureLiteral`, the
lower-bound numerator `1 - 2 * C_k(S)` is strictly negative whenever `k < N`. -/
theorem correlationMeasureLiteral_theorem2_lower_log_neg {N : ℕ} (S : Fin N → Fin 2)
    {k : ℕ} (hkN : k < N) :
    1 - 2 * correlationMeasureLiteral S k < 0 := by
  rw [correlationMeasureLiteral_eq_one S hkN]
  norm_num

/-- Under the literal `1/M`-normalized correlation measure `correlationMeasureLiteral`, Theorem 1's
small-correlation hypothesis `2^(k - 2) * C_k(S) < 1` fails whenever `k < N`. -/
theorem correlationMeasureLiteral_theorem1_hyp_false {N : ℕ} (S : Fin N → Fin 2)
    {k : ℕ} (hkN : k < N) :
    ¬ ((2 : ℝ) ^ (k - 2) * correlationMeasureLiteral S k < 1) := by
  rw [correlationMeasureLiteral_eq_one S hkN, mul_one]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num)
  linarith

/-! ### Counterexample Sequences and Correlation Bounds -/

/-- Length-31 binary LFSR `m`-sequence (`x^5 + x^2 + 1`). -/
@[expose] def mseq31 : Fin 31 → Fin 2 :=
  ![1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1,
    1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0]

private def mseq31Fast : Fin 31 → Fin 2 := fun i ↦
  let b : ℕ :=
    if i.1 < 16 then (if i.1 < 8 then 0x21 else 0xcd)
    else (if i.1 < 24 then 0xc7 else 0x2e)
  ⟨(b / 2 ^ (i.1 % 8)) % 2, Nat.mod_lt _ (by decide)⟩

private lemma mseq31_eq_fast : mseq31 = mseq31Fast := by
  ext i; fin_cases i <;> rfl

private def forceInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

private lemma forceInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x <;> rfl

private def d0ScanStrict {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | rem + 1, i, acc =>
    if h : i + d < N then
      forceInt (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)) fun acc' ↦
        if acc'.natAbs ≤ bound then d0ScanStrict S d bound rem (i + 1) acc' else false
    else false

private lemma d0ScanStrict_eq {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ∀ (rem i : ℕ) (acc : ℤ),
      d0ScanStrict S d bound rem i acc = corrSum2D0Scan S d bound rem i acc
  | 0, _, _ => (corrSum2D0Scan_zero S d bound _ _).symm
  | rem + 1, i, acc => by
    rw [d0ScanStrict, corrSum2D0Scan_succ]
    split_ifs
    · simp only [forceInt_eq]
      split_ifs with hb <;> simp [hb, d0ScanStrict_eq]
    · rfl

private def d0LoopStrict {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    if d0ScanStrict S (d + 1) bound (N - (d + 1) - 1) 0 0 then d0LoopStrict S bound d else false

private lemma d0LoopStrict_eq {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), d0LoopStrict S bound limit = corrSum2D0Loop S bound limit
  | 0 => (corrSum2D0Loop_zero S bound).symm
  | d + 1 => by
    rw [d0LoopStrict, corrSum2D0Loop_succ, d0ScanStrict_eq, d0LoopStrict_eq]
    cases corrSum2D0Scan S (d + 1) bound (N - (d + 1) - 1) 0 0 <;> rfl

/-- Order-2 normalized correlation measure of `mseq31` is at most `6 / 31`. -/
theorem mseq31_correlationMeasure_two_le : correlationMeasure mseq31 2 ≤ 6 / 31 := by
  have hchk : d0LoopStrict mseq31Fast 6 30 = true := by decide
  rw [d0LoopStrict_eq, ← mseq31_eq_fast] at hchk
  simpa using correlationMeasure_two_le_of_check mseq31 6 hchk

private def msScanStrict {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, lo, hi => decide ((hi - lo).natAbs ≤ bound)
  | rem + 1, i, acc, lo, hi =>
    if h : i + d < N then
      forceInt (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)) fun acc' ↦
        forceInt (min lo acc') fun lo' ↦
          forceInt (max hi acc') fun hi' ↦ msScanStrict S d bound rem (i + 1) acc' lo' hi'
    else false

private lemma msScanStrict_eq {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ∀ (rem i : ℕ) (acc lo hi : ℤ),
      msScanStrict S d bound rem i acc lo hi = corrSum2MSScan S d bound rem i acc lo hi
  | 0, _, _, _, _ => (corrSum2MSScan_zero S d bound _ _ _ _).symm
  | rem + 1, i, acc, lo, hi => by
    rw [msScanStrict, corrSum2MSScan_succ]
    split_ifs
    · simp only [forceInt_eq]
      exact msScanStrict_eq S d bound rem (i + 1) _ _ _
    · rfl

private def msLoopStrict {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    if msScanStrict S (d + 1) bound (N - (d + 1)) 0 0 0 0 then msLoopStrict S bound d else false

private lemma msLoopStrict_eq {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), msLoopStrict S bound limit = corrSum2MSLoop S bound limit
  | 0 => (corrSum2MSLoop_zero S bound).symm
  | d + 1 => by
    rw [msLoopStrict, corrSum2MSLoop_succ, msScanStrict_eq, msLoopStrict_eq]
    cases corrSum2MSScan S (d + 1) bound (N - (d + 1)) 0 0 0 0 <;> rfl

/-- Order-2 Mauduit--Sárközy correlation measure of `mseq31` is at most `6 / 31`. -/
theorem mseq31_msCorrelationMeasure_two_le : msCorrelationMeasure mseq31 2 ≤ 6 / 31 := by
  have hchk : msLoopStrict mseq31Fast 6 30 = true := by decide
  rw [msLoopStrict_eq, ← mseq31_eq_fast] at hchk
  simpa using msCorrelationMeasure_two_le_of_check mseq31 6 hchk

/-- Uncentered cyclic autocorrelation measure of `mseq31` is at most `1 / 31`. -/
theorem mseq31_acfCorrelation_le : acfCorrelation mseq31 ≤ 1 / 31 := by
  have hchk : acfBoundCheck mseq31Fast 1 = true := by decide
  rw [← mseq31_eq_fast] at hchk
  simpa using acfCorrelation_le_of_check mseq31 1 hchk

/-- Circular Pearson autocorrelation measure of `mseq31` is at most `1 / 30`. -/
theorem mseq31_pearsonAcfCorrelation_le : pearsonAcfCorrelation mseq31 ≤ 1 / 30 := by
  have hchk : pearsonAcfBoundCheck mseq31Fast 1 30 = true := by decide
  rw [← mseq31_eq_fast] at hchk
  simpa using pearsonAcfCorrelation_le_of_check mseq31 1 30 hchk

/-- Length-63 binary LFSR `m`-sequence (`x^6 + x + 1`). -/
@[expose] def mseq63 : Fin 63 → Fin 2 :=
  ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1,
    1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1,
    1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1]

private def mseq63Fast : Fin 63 → Fin 2 := fun i ↦
  let b : ℕ :=
    if i.1 < 32 then
      if i.1 < 16 then (if i.1 < 8 then 0x41 else 0x18) else (if i.1 < 24 then 0xe5 else 0xc5)
    else
      if i.1 < 48 then (if i.1 < 40 then 0x49 else 0xbb) else (if i.1 < 56 then 0x59 else 0x7d)
  ⟨(b / 2 ^ (i.1 % 8)) % 2, Nat.mod_lt _ (by decide)⟩

private lemma mseq63_eq_fast : mseq63 = mseq63Fast := by
  ext i; fin_cases i <;> rfl

private def acfScanStrict {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | i + 1, acc =>
    if h1 : i < N then
      let j := if i + τ < N then i + τ else i + τ - N
      if h2 : j < N then
        forceInt (acc + bitSignInt (S ⟨i, h1⟩) * bitSignInt (S ⟨j, h2⟩)) fun acc' ↦
          acfScanStrict S τ i acc'
      else acc
    else acc

private lemma acfScanStrict_eq {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) :
    ∀ (m : ℕ) (acc : ℤ), acfScanStrict S τ m acc = acfSumScan S τ m acc
  | 0, _ => (acfSumScan_zero S τ _).symm
  | i + 1, acc => by
    rw [acfScanStrict, acfSumScan_succ]
    dsimp only
    split_ifs <;> simp [forceInt_eq, acfScanStrict_eq]

private def acfLoopStrict {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | τ + 1 =>
    if (acfScanStrict S (τ + 1) N 0).natAbs ≤ bound then acfLoopStrict S bound τ else false

private lemma acfLoopStrict_eq {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), acfLoopStrict S bound limit = acfLoop S bound limit
  | 0 => (acfLoop_zero S bound).symm
  | τ + 1 => by
    rw [acfLoopStrict, acfLoop_succ, acfScanStrict_eq, acfLoopStrict_eq]
    split_ifs with h <;> simp [h]

/-- Uncentered cyclic autocorrelation measure of `mseq63` is at most `1 / 63`. -/
theorem mseq63_acfCorrelation_le : acfCorrelation mseq63 ≤ 1 / 63 := by
  have hchk : acfLoopStrict mseq63Fast 1 62 = true := by decide
  rw [acfLoopStrict_eq, ← mseq63_eq_fast] at hchk
  simpa using acfCorrelation_le_of_check mseq63 1 hchk

private def bitSignSumRange {N : ℕ} (S : Fin N → Fin 2) (start : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | m + 1, acc =>
    let term : ℤ := if h : start + m < N then bitSignInt (S ⟨start + m, h⟩) else 0
    forceInt (acc + term) fun acc' ↦ bitSignSumRange S start m acc'

private lemma bitSignSumRange_acc {N : ℕ} (S : Fin N → Fin 2) (start : ℕ) :
    ∀ (m : ℕ) (acc : ℤ), bitSignSumRange S start m acc = acc + bitSignSumRange S start m 0
  | 0, _ => by simp [bitSignSumRange]
  | m + 1, acc => by
    rw [bitSignSumRange, bitSignSumRange]
    simp only [forceInt_eq]
    rw [bitSignSumRange_acc S start m (acc + _), bitSignSumRange_acc S start m (0 + _)]
    ring

private lemma bitSignSumRange_add {N : ℕ} (S : Fin N → Fin 2) (start a : ℕ) :
    ∀ (b : ℕ) (acc : ℤ),
      bitSignSumRange S start (a + b) acc =
        bitSignSumRange S (start + a) b 0 + bitSignSumRange S start a acc
  | 0, _ => by simp [bitSignSumRange]
  | b + 1, acc => by
    rw [← Nat.add_assoc, bitSignSumRange, bitSignSumRange,
      show start + (a + b) = start + a + b by omega]
    simp only [forceInt_eq]
    rw [bitSignSumRange_add S start a b (acc + _),
      bitSignSumRange_acc S (start + a) b (0 + _),
      bitSignSumRange_acc S start a (acc + _),
      bitSignSumRange_acc S start a acc]
    ring

private lemma bitSignSumScan_eq_range {N : ℕ} (S : Fin N → Fin 2) :
    ∀ (m : ℕ) (acc : ℤ), m ≤ N → bitSignSumScan S m acc = bitSignSumRange S 0 m acc
  | 0, _, _ => bitSignSumScan_zero S _
  | m + 1, acc, hm => by
    have h : m < N := by omega
    rw [bitSignSumScan_succ, bitSignSumRange]
    simp only [Nat.zero_add, dite_eq_left_of_eq_true (eq_true h), forceInt_eq]
    exact bitSignSumScan_eq_range S m _ (by omega)

private def pearsonAcfRange {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ)
    (num den start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    forceInt (acfScanStrict S (start + k + 1) N 0) fun c ↦
      if ((N : ℤ) * c - sSq).natAbs * den ≤ num * vInt.natAbs then
        pearsonAcfRange S sSq vInt num den start k
      else false

private lemma pearsonAcfLoop_eq_range {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ)
    (num den : ℕ) :
    ∀ (k : ℕ), pearsonAcfLoop S sSq vInt num den k = pearsonAcfRange S sSq vInt num den 0 k
  | 0 => pearsonAcfLoop_zero S sSq vInt num den
  | k + 1 => by
    rw [pearsonAcfLoop_succ, pearsonAcfRange, forceInt_eq, acfScanStrict_eq,
      Nat.zero_add, pearsonAcfLoop_eq_range]
    split_ifs with h <;> simp [h]

private lemma pearsonAcfRange_add {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ)
    (num den start a : ℕ) :
    ∀ (b : ℕ),
      pearsonAcfRange S sSq vInt num den start (a + b) =
        (pearsonAcfRange S sSq vInt num den (start + a) b &&
          pearsonAcfRange S sSq vInt num den start a)
  | 0 => by simp [pearsonAcfRange]
  | b + 1 => by
    rw [← Nat.add_assoc, pearsonAcfRange, pearsonAcfRange,
      show start + (a + b) + 1 = start + a + b + 1 by omega, pearsonAcfRange_add]
    simp only [forceInt_eq]
    split_ifs <;> simp

/-- Circular Pearson autocorrelation measure of `mseq63` is at most `1 / 62`. -/
theorem mseq63_pearsonAcfCorrelation_le : pearsonAcfCorrelation mseq63 ≤ 1 / 62 := by
  have h1 : bitSignSumRange mseq63Fast 0 32 0 = 6 := by decide
  have h2 : bitSignSumRange mseq63Fast 32 31 0 = -7 := by decide
  have hs : bitSignSumScan mseq63Fast 63 0 = -1 := by
    have hadd := bitSignSumRange_add mseq63Fast 0 32 31 0
    rw [bitSignSumScan_eq_range mseq63Fast 63 0 le_rfl, hadd, h1, h2]
    ring
  have hr1 : pearsonAcfRange mseq63Fast 1 3968 1 62 0 31 = true := by decide
  have hr2 : pearsonAcfRange mseq63Fast 1 3968 1 62 31 31 = true := by decide
  have hloop : pearsonAcfLoop mseq63Fast 1 3968 1 62 62 = true := by
    rw [pearsonAcfLoop_eq_range, show (62 : ℕ) = 31 + 31 by rfl, pearsonAcfRange_add]
    simp [hr1, hr2]
  have hchk : pearsonAcfBoundCheck mseq63Fast 1 62 = true := by
    rw [pearsonAcfBoundCheck_def]
    simp only [show ¬ (63 ≤ 1) by omega, ↓reduceIte, show (62 : ℕ) ≠ 0 by omega, hs]
    norm_num
    exact hloop
  rw [← mseq63_eq_fast] at hchk
  simpa using pearsonAcfCorrelation_le_of_check mseq63 1 62 hchk

/-- Alternating length-`N` binary sequence `0, 1, 0, 1, ...`. -/
@[expose] def alternatingSeq (N : ℕ) : Fin N → Fin 2 :=
  fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma bitSignInt_alternatingSeq {N : ℕ} (i : Fin N) :
    bitSignInt (alternatingSeq N i) = (-1 : ℤ) ^ i.1 := by
  rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
  · have hi : alternatingSeq N i = 0 := Fin.ext h
    rw [hi, bitSignInt_zero, ← Nat.div_add_mod i.1 2, h, add_zero, pow_mul]
    norm_num
  · have hi : alternatingSeq N i = 1 := Fin.ext h
    rw [hi, bitSignInt_one, ← Nat.div_add_mod i.1 2, h, pow_add, pow_mul]
    norm_num

private lemma abs_sum_neg_one_pow_le_one (M : ℕ) :
    |∑ n ∈ Finset.range M, (-1 : ℤ) ^ n| ≤ 1 := by
  have hval : ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n = if M % 2 = 0 then 0 else 1 := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · have h2 : (2 * r + 1 + 1) % 2 = 0 := by omega
        simp [pow_add, pow_mul, h2]
  rw [hval]
  split_ifs <;> decide

/-- Order-1 normalized correlation measure of `alternatingSeq N` is at most `1 / N` for `1 ≤ N`.
-/
theorem alternatingSeq_correlationMeasure_one_le {N : ℕ} (hN : 1 ≤ N) :
    correlationMeasure (alternatingSeq N) 1 ≤ 1 / (N : ℝ) := by
  rw [correlationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨corrTermNorm (alternatingSeq N) 1 1 Fin.elim0, 1, Fin.elim0, ?_, rfl⟩
    rw [isValidLagLit_iff]
    exact ⟨le_rfl, hN, fun a ↦ a.elim0, fun j ↦ j.elim0⟩
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagLit_iff] at hvalid
    rcases hvalid with ⟨_, hMN, _, _⟩
    have hNpos : 0 < N := by omega
    rw [corrTermNorm_def, corrSumLitInt_def]
    simp only [hNpos, ↓reduceDIte]
    have hsum :
        (∑ n ∈ Finset.range M,
          bitSignInt (alternatingSeq N ⟨n % N, Nat.mod_lt n hNpos⟩) *
            ∏ j : Fin (1 - 1),
              bitSignInt (alternatingSeq N ⟨(n + D j) % N, Nat.mod_lt (n + D j) hNpos⟩)) =
          ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hidx : (⟨n % N, Nat.mod_lt n hNpos⟩ : Fin N) = ⟨n, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hidx, bitSignInt_alternatingSeq, Finset.prod_eq_one fun j _ ↦ Fin.elim0 j, mul_one]
    rw [hsum, one_div]
    calc
      (N : ℝ)⁻¹ * |((∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)|
        ≤ (N : ℝ)⁻¹ * 1 := by gcongr; exact_mod_cast abs_sum_neg_one_pow_le_one M
      _ = (N : ℝ)⁻¹ := mul_one _

/-- Order-1 Mauduit--Sárközy correlation measure of `alternatingSeq N` is at most `1 / N` for
`1 ≤ N`. -/
theorem alternatingSeq_msCorrelationMeasure_one_le {N : ℕ} (hN : 1 ≤ N) :
    msCorrelationMeasure (alternatingSeq N) 1 ≤ 1 / (N : ℝ) := by
  rw [msCorrelationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨(N : ℝ)⁻¹ * |(msCorrSumInt (alternatingSeq N) 1 1 (fun _ ↦ 0) : ℝ)|,
      1, fun _ ↦ 0, ?_, rfl⟩
    rw [isValidLagMS_iff]
    exact ⟨le_rfl, hN, fun a b hab ↦ absurd (Subsingleton.elim a b) (ne_of_lt hab),
      fun _ ↦ Nat.zero_le _⟩
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagMS_iff] at hvalid
    rcases hvalid with ⟨_, hMN, _, hD⟩
    have hNpos : 0 < N := by omega
    rw [msCorrSumInt_def]
    simp only [hNpos, ↓reduceDIte]
    have hsum :
        (∑ n ∈ Finset.range M,
          ∏ j : Fin 1,
            bitSignInt (alternatingSeq N ⟨(n + D j) % N, Nat.mod_lt (n + D j) hNpos⟩)) =
          (-1 : ℤ) ^ D 0 * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hD0 : D 0 ≤ N - M := hD 0
      have hidx : (⟨(n + D 0) % N, Nat.mod_lt (n + D 0) hNpos⟩ : Fin N) =
          ⟨n + D 0, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [Fin.prod_univ_one, hidx, bitSignInt_alternatingSeq, pow_add, mul_comm]
    rw [hsum]
    have habsZ : |(-1 : ℤ) ^ D 0 * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sum_neg_one_pow_le_one M
    rw [one_div]
    calc
      (N : ℝ)⁻¹ * |(((-1 : ℤ) ^ D 0 * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)|
        ≤ (N : ℝ)⁻¹ * 1 := by gcongr; exact_mod_cast habsZ
      _ = (N : ℝ)⁻¹ := mul_one _

/-! ### Case-2 Refutations of Theorem 2's Upper Bound on `mseq31` -/

private lemma mseq31_maurerTestNatLog_ub :
    maurerTestNatLog mseq31 2 12 2 = (1 / 2 : ℝ) * Real.log 30 := by
  rw [maurerTestNatLog_def]
  have hico : Finset.Ico 12 (12 + 2) = {12, 13} := by decide
  have h12 : maurerSpacing mseq31 2 12 = 3 := by decide
  have h13 : maurerSpacing mseq31 2 13 = 10 := by decide
  rw [hico, Finset.sum_pair (by decide), h12, h13]
  norm_num
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma mseq31_not_theorem2UpperBoundNatLog {C : ℝ} (hC : C ≤ 6 / 31) :
    ¬ Theorem2UpperBoundNatLog 2 28 2 C (maurerTestNatLog mseq31 2 12 2) := by
  rw [theorem2UpperBoundNatLog_iff, theorem2UpperRHSNatLog_def, mseq31_maurerTestNatLog_ub]
  have hlog_le : Real.log (((2 : ℝ) ^ 2)⁻¹ - 6 / 31) ≤ Real.log (((2 : ℝ) ^ 2)⁻¹ - C) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hub1 :
      (2 : ℝ) ^ 2 * (Real.log ((2 : ℝ) / (28 : ℝ)) - Real.log (((2 : ℝ) ^ 2)⁻¹ - C)) ≤
        (2 : ℝ) ^ 2 *
          (Real.log ((2 : ℝ) / (28 : ℝ)) - Real.log (((2 : ℝ) ^ 2)⁻¹ - 6 / 31)) := by
    gcongr
  have hub2 :
      (2 : ℝ) ^ 2 *
          (Real.log ((2 : ℝ) / (28 : ℝ)) - Real.log (((2 : ℝ) ^ 2)⁻¹ - 6 / 31)) =
        4 * Real.log (62 / 49) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlt : 4 * Real.log (62 / 49) < (1 / 2 : ℝ) * Real.log 30 := by
    have hpow : Real.log ((62 / 49 : ℝ) ^ 8) < Real.log 30 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hpow
    push_cast at hpow
    linarith
  linarith

/-- Refutation of Theorem 2's upper bound (natural-logarithm form) for `correlationMeasure` on
`mseq31`. -/
theorem not_theorem2_upper_correlationMeasure_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 2 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - correlationMeasure S k → 0 < 1 - 2 * correlationMeasure S k →
      Theorem2UpperBoundNatLog k M L (correlationMeasure S k) (maurerTestNatLog S k r L) := by
  intro h
  have hC := mseq31_correlationMeasure_two_le
  exact mseq31_not_theorem2UpperBoundNatLog hC
    (h mseq31 2 12 2 28 (by omega) (by omega) (by omega) rfl (by omega)
      (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's upper bound (base-2 logarithm form) for `correlationMeasure` on
`mseq31`. -/
theorem not_theorem2_upper_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 2 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - correlationMeasure S k → 0 < 1 - 2 * correlationMeasure S k →
      Theorem2UpperBound k M L (correlationMeasure S k) (maurerTest S k r L) :=
  fun h ↦ not_theorem2_upper_correlationMeasure_natLog fun S k r L M hk hr hL hM hMN h1 h2 ↦
    (theorem2UpperBound_iff_natLog S k r L M _).mp (h S k r L M hk hr hL hM hMN h1 h2)

/-- Refutation of Theorem 2's upper bound (natural-logarithm form) for `msCorrelationMeasure` on
`mseq31`. -/
theorem not_theorem2_upper_msCorrelationMeasure_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 2 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - msCorrelationMeasure S k → 0 < 1 - 2 * msCorrelationMeasure S k →
      Theorem2UpperBoundNatLog k M L (msCorrelationMeasure S k) (maurerTestNatLog S k r L) := by
  intro h
  have hC := mseq31_msCorrelationMeasure_two_le
  exact mseq31_not_theorem2UpperBoundNatLog hC
    (h mseq31 2 12 2 28 (by omega) (by omega) (by omega) rfl (by omega)
      (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's upper bound (base-2 logarithm form) for `msCorrelationMeasure` on
`mseq31`. -/
theorem not_theorem2_upper_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 2 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - msCorrelationMeasure S k → 0 < 1 - 2 * msCorrelationMeasure S k →
      Theorem2UpperBound k M L (msCorrelationMeasure S k) (maurerTest S k r L) :=
  fun h ↦ not_theorem2_upper_msCorrelationMeasure_natLog fun S k r L M hk hr hL hM hMN h1 h2 ↦
    (theorem2UpperBound_iff_natLog S k r L M _).mp (h S k r L M hk hr hL hM hMN h1 h2)

/-- Refutation of Theorem 2's upper bound (natural-logarithm form) for `acfCorrelation` on
`mseq31`. -/
theorem not_theorem2_upper_acfCorrelation_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      2 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - acfCorrelation S → 0 < 1 - 2 * acfCorrelation S →
      Theorem2UpperBoundNatLog 2 M L (acfCorrelation S) (maurerTestNatLog S 2 r L) := by
  intro h
  have hC := mseq31_acfCorrelation_le
  exact mseq31_not_theorem2UpperBoundNatLog (by linarith)
    (h mseq31 12 2 28 (by omega) (by omega) rfl (by omega) (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's upper bound (base-2 logarithm form) for `acfCorrelation` on
`mseq31`. -/
theorem not_theorem2_upper_acfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      2 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - acfCorrelation S → 0 < 1 - 2 * acfCorrelation S →
      Theorem2UpperBound 2 M L (acfCorrelation S) (maurerTest S 2 r L) :=
  fun h ↦ not_theorem2_upper_acfCorrelation_natLog fun S r L M hr hL hM hMN h1 h2 ↦
    (theorem2UpperBound_iff_natLog S 2 r L M _).mp (h S r L M hr hL hM hMN h1 h2)

/-- Refutation of Theorem 2's upper bound (natural-logarithm form) for `pearsonAcfCorrelation`
on `mseq31`. -/
theorem not_theorem2_upper_pearsonAcfCorrelation_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      2 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - pearsonAcfCorrelation S → 0 < 1 - 2 * pearsonAcfCorrelation S →
      Theorem2UpperBoundNatLog 2 M L (pearsonAcfCorrelation S) (maurerTestNatLog S 2 r L) := by
  intro h
  have hC := mseq31_pearsonAcfCorrelation_le
  exact mseq31_not_theorem2UpperBoundNatLog (by linarith)
    (h mseq31 12 2 28 (by omega) (by omega) rfl (by omega) (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's upper bound (base-2 logarithm form) for `pearsonAcfCorrelation`
on `mseq31`. -/
theorem not_theorem2_upper_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      2 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - pearsonAcfCorrelation S → 0 < 1 - 2 * pearsonAcfCorrelation S →
      Theorem2UpperBound 2 M L (pearsonAcfCorrelation S) (maurerTest S 2 r L) :=
  fun h ↦ not_theorem2_upper_pearsonAcfCorrelation_natLog fun S r L M hr hL hM hMN h1 h2 ↦
    (theorem2UpperBound_iff_natLog S 2 r L M _).mp (h S r L M hr hL hM hMN h1 h2)

/-! ### Case-2 Refutations of Theorem 2's Lower Bound on `mseq63` and `alternatingSeq 400` -/

private lemma lowerBoundNatLog_lt_of_bound {k M L : ℕ} {C bound f : ℝ} (α₀ arg₀ : ℝ)
    (hM : 0 < M) (hC0 : 0 ≤ C) (hCbound : C ≤ bound) (hbound : 0 < 1 - 2 * bound)
    (hα : α₀ ≤ ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound) /
      ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + bound)))
    (harg1 : 1 ≤ arg₀)
    (harg : arg₀ ≤ (L : ℝ) * ((1 - 2 * bound) / ((M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + bound))))
    (hf : f < α₀ * Real.log arg₀) :
    ¬ Theorem2LowerBoundNatLog k M L C f := by
  rw [theorem2LowerBoundNatLog_iff, theorem2LowerRHSNatLog_def]
  set denC : ℝ := (M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + C)
  set denB : ℝ := (M : ℝ) * (((2 : ℝ) ^ k)⁻¹ + bound)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinvpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr h2pos
  have hdenC : 0 < denC := mul_pos hMpos (by linarith)
  have hdenB : 0 < denB := mul_pos hMpos (by linarith)
  have hdenCB : denC ≤ denB := by dsimp only [denC, denB]; gcongr
  have hnum_eq : ∀ x : ℝ, (2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * x = (2 : ℝ) ^ k * (1 - 2 * x) :=
    fun x ↦ by rw [pow_succ]; ring
  have hnumB_pos : 0 < (2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound := by
    rw [hnum_eq]; exact mul_pos h2pos hbound
  have hnumBC : (2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C := by
    rw [hnum_eq, hnum_eq]; gcongr
  have hα_mono :
      ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound) / denB ≤
        ((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / denC :=
    div_le_div₀ (by linarith) hnumBC hdenC hdenCB
  have hLpos : 0 < (L : ℝ) := by
    by_contra hL0
    have hL0' : (L : ℝ) = 0 := le_antisymm (le_of_not_gt hL0) (Nat.cast_nonneg L)
    rw [hL0', zero_mul] at harg
    linarith
  have hargB_pos : 0 < (L : ℝ) * ((1 - 2 * bound) / denB) := mul_pos hLpos (div_pos hbound hdenB)
  have harg_mono : (L : ℝ) * ((1 - 2 * bound) / denB) ≤ (L : ℝ) * ((1 - 2 * C) / denC) := by
    gcongr; linarith
  have hlog0 : 0 ≤ Real.log arg₀ := Real.log_nonneg harg1
  have hlog1 : Real.log arg₀ ≤ Real.log ((L : ℝ) * ((1 - 2 * bound) / denB)) :=
    Real.log_le_log (by linarith) harg
  have hlog2 :
      Real.log ((L : ℝ) * ((1 - 2 * bound) / denB)) ≤
        Real.log ((L : ℝ) * ((1 - 2 * C) / denC)) :=
    Real.log_le_log hargB_pos harg_mono
  have hprod1 :
      α₀ * Real.log arg₀ ≤
        (((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound) / denB) *
          Real.log ((L : ℝ) * ((1 - 2 * bound) / denB)) :=
    mul_le_mul hα hlog1 hlog0 (div_nonneg hnumB_pos.le hdenB.le)
  have hprod2 :
      (((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * bound) / denB) *
          Real.log ((L : ℝ) * ((1 - 2 * bound) / denB)) ≤
        (((2 : ℝ) ^ k - (2 : ℝ) ^ (k + 1) * C) / denC) *
          Real.log ((L : ℝ) * ((1 - 2 * C) / denC)) :=
    mul_le_mul hα_mono hlog2 (hlog0.trans hlog1) (div_nonneg (by linarith) hdenC.le)
  dsimp only [denC] at hprod2
  linarith

private lemma mseq63_maurerTestNatLog_lb :
    maurerTestNatLog mseq63 2 1 2 = (1 / 2 : ℝ) * Real.log 2 := by
  rw [maurerTestNatLog_def]
  have hico : Finset.Ico 1 (1 + 2) = {1, 2} := by decide
  have h1 : maurerSpacing mseq63 2 1 = 1 := by decide
  have h2 : maurerSpacing mseq63 2 2 = 2 := by decide
  rw [hico, Finset.sum_pair (by decide), h1, h2]
  norm_num [Real.log_one]

private lemma mseq63_not_theorem2LowerBoundNatLog {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 1 / 62) :
    ¬ Theorem2LowerBoundNatLog 2 6 2 C (maurerTestNatLog mseq63 2 1 2) := by
  rw [mseq63_maurerTestNatLog_lb]
  refine lowerBoundNatLog_lt_of_bound (12 / 5) (6 / 5) (by omega) hC0 hC
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log ((6 / 5 : ℝ) ^ 24) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  linarith

/-- Refutation of Theorem 2's lower bound (natural-logarithm form) at `k = 2` for
`acfCorrelation` on `mseq63`. -/
theorem not_theorem2_lower_acfCorrelation_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      1 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - acfCorrelation S → 0 < 1 - 2 * acfCorrelation S →
      Theorem2LowerBoundNatLog 2 M L (acfCorrelation S) (maurerTestNatLog S 2 r L) := by
  intro h
  have hC0 := acfCorrelation_nonneg mseq63
  have hCle := mseq63_acfCorrelation_le
  exact mseq63_not_theorem2LowerBoundNatLog hC0 (by linarith)
    (h mseq63 1 2 6 (by omega) (by omega) rfl (by omega) (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's lower bound (base-2 logarithm form) at `k = 2` for
`acfCorrelation` on `mseq63`. -/
theorem not_theorem2_lower_acfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      1 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - acfCorrelation S → 0 < 1 - 2 * acfCorrelation S →
      Theorem2LowerBound 2 M L (acfCorrelation S) (maurerTest S 2 r L) :=
  fun h ↦ not_theorem2_lower_acfCorrelation_natLog fun S r L M hr hL hM hMN h1 h2 ↦
    (theorem2LowerBound_iff_natLog S 2 r L M _).mp (h S r L M hr hL hM hMN h1 h2)

/-- Refutation of Theorem 2's lower bound (natural-logarithm form) at `k = 2` for
`pearsonAcfCorrelation` on `mseq63`. -/
theorem not_theorem2_lower_pearsonAcfCorrelation_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      1 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - pearsonAcfCorrelation S → 0 < 1 - 2 * pearsonAcfCorrelation S →
      Theorem2LowerBoundNatLog 2 M L (pearsonAcfCorrelation S) (maurerTestNatLog S 2 r L) := by
  intro h
  exact mseq63_not_theorem2LowerBoundNatLog (pearsonAcfCorrelation_nonneg mseq63)
    mseq63_pearsonAcfCorrelation_le
    (h mseq63 1 2 6 (by omega) (by omega) rfl (by omega)
      (by norm_num; linarith [mseq63_pearsonAcfCorrelation_le])
      (by linarith [mseq63_pearsonAcfCorrelation_le]))

/-- Refutation of Theorem 2's lower bound (base-2 logarithm form) at `k = 2` for
`pearsonAcfCorrelation` on `mseq63`. -/
theorem not_theorem2_lower_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (r L M : ℕ),
      1 ≤ r → 2 ≤ L → M = (r + L) * 2 → M ≤ N →
      0 < ((2 : ℝ) ^ 2)⁻¹ - pearsonAcfCorrelation S → 0 < 1 - 2 * pearsonAcfCorrelation S →
      Theorem2LowerBound 2 M L (pearsonAcfCorrelation S) (maurerTest S 2 r L) :=
  fun h ↦ not_theorem2_lower_pearsonAcfCorrelation_natLog fun S r L M hr hL hM hMN h1 h2 ↦
    (theorem2LowerBound_iff_natLog S 2 r L M _).mp (h S r L M hr hL hM hMN h1 h2)

private lemma alt400_maurerTestNatLog_lb :
    maurerTestNatLog (alternatingSeq 400) 1 1 2 = (1 / 2 : ℝ) * Real.log 2 := by
  rw [maurerTestNatLog_def]
  have hico : Finset.Ico 1 (1 + 2) = {1, 2} := by decide
  have h1 : maurerSpacing (alternatingSeq 400) 1 1 = 1 := by decide
  have h2 : maurerSpacing (alternatingSeq 400) 1 2 = 2 := by decide
  rw [hico, Finset.sum_pair (by decide), h1, h2]
  norm_num [Real.log_one]

private lemma alt400_not_theorem2LowerBoundNatLog {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 1 / 400) :
    ¬ Theorem2LowerBoundNatLog 1 3 2 C (maurerTestNatLog (alternatingSeq 400) 1 1 2) := by
  rw [alt400_maurerTestNatLog_lb]
  refine lowerBoundNatLog_lt_of_bound (33 / 25) (33 / 25) (by omega) hC0 hC
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hpow : Real.log ((2 : ℝ) ^ 25) < Real.log ((33 / 25 : ℝ) ^ 66) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  linarith

/-- Refutation of Theorem 2's lower bound (natural-logarithm form) at `k = 1` for
`correlationMeasure` on `alternatingSeq 400`. -/
theorem not_theorem2_lower_correlationMeasure_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 1 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - correlationMeasure S k → 0 < 1 - 2 * correlationMeasure S k →
      Theorem2LowerBoundNatLog k M L (correlationMeasure S k) (maurerTestNatLog S k r L) := by
  intro h
  have hCle : correlationMeasure (alternatingSeq 400) 1 ≤ 1 / 400 := by
    simpa using alternatingSeq_correlationMeasure_one_le (N := 400) (by omega)
  exact alt400_not_theorem2LowerBoundNatLog (correlationMeasure_nonneg (alternatingSeq 400) 1) hCle
    (h (alternatingSeq 400) 1 1 2 3 (by omega) (by omega) (by omega) rfl (by omega)
      (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's lower bound (base-2 logarithm form) at `k = 1` for
`correlationMeasure` on `alternatingSeq 400`. -/
theorem not_theorem2_lower_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 1 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - correlationMeasure S k → 0 < 1 - 2 * correlationMeasure S k →
      Theorem2LowerBound k M L (correlationMeasure S k) (maurerTest S k r L) :=
  fun h ↦ not_theorem2_lower_correlationMeasure_natLog fun S k r L M hk hr hL hM hMN h1 h2 ↦
    (theorem2LowerBound_iff_natLog S k r L M _).mp (h S k r L M hk hr hL hM hMN h1 h2)

/-- Refutation of Theorem 2's lower bound (natural-logarithm form) at `k = 1` for
`msCorrelationMeasure` on `alternatingSeq 400`. -/
theorem not_theorem2_lower_msCorrelationMeasure_natLog :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 1 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - msCorrelationMeasure S k → 0 < 1 - 2 * msCorrelationMeasure S k →
      Theorem2LowerBoundNatLog k M L (msCorrelationMeasure S k) (maurerTestNatLog S k r L) := by
  intro h
  have hCle : msCorrelationMeasure (alternatingSeq 400) 1 ≤ 1 / 400 := by
    simpa using alternatingSeq_msCorrelationMeasure_one_le (N := 400) (by omega)
  exact alt400_not_theorem2LowerBoundNatLog (msCorrelationMeasure_nonneg (alternatingSeq 400) 1)
    hCle (h (alternatingSeq 400) 1 1 2 3 (by omega) (by omega) (by omega) rfl (by omega)
      (by norm_num; linarith) (by linarith))

/-- Refutation of Theorem 2's lower bound (base-2 logarithm form) at `k = 1` for
`msCorrelationMeasure` on `alternatingSeq 400`. -/
theorem not_theorem2_lower_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k → 1 ≤ r → 2 ≤ L → M = (r + L) * k → M ≤ N →
      0 < ((2 : ℝ) ^ k)⁻¹ - msCorrelationMeasure S k → 0 < 1 - 2 * msCorrelationMeasure S k →
      Theorem2LowerBound k M L (msCorrelationMeasure S k) (maurerTest S k r L) :=
  fun h ↦ not_theorem2_lower_msCorrelationMeasure_natLog fun S k r L M hk hr hL hM hMN h1 h2 ↦
    (theorem2LowerBound_iff_natLog S k r L M _).mp (h S k r L M hk hr hL hM hMN h1 h2)

/-! ### Non-Vacuity Witness on `mseq31` -/

private lemma mseq31_maurerTestNatLog_nonvac :
    maurerTestNatLog mseq31 2 2 5 = (1 / 5 : ℝ) * Real.log 288 := by
  rw [maurerTestNatLog_def]
  have hico : Finset.Ico 2 (2 + 5) = {2, 3, 4, 5, 6} := by decide
  have h2 : maurerSpacing mseq31 2 2 = 2 := by decide
  have h3 : maurerSpacing mseq31 2 3 = 3 := by decide
  have h4 : maurerSpacing mseq31 2 4 = 2 := by decide
  have h5 : maurerSpacing mseq31 2 5 = 4 := by decide
  have h6 : maurerSpacing mseq31 2 6 = 6 := by decide
  rw [hico, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h2, h3, h4, h5, h6]
  norm_num
  rw [← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma mseq31_nonvac_of_le {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 6 / 31) :
    0 < ((2 : ℝ) ^ 2)⁻¹ - C ∧ 0 < 1 - 2 * C ∧
    Theorem2LowerBound 2 14 5 C (maurerTest mseq31 2 2 5) ∧
    Theorem2UpperBound 2 14 5 C (maurerTest mseq31 2 2 5) ∧
    Theorem2LowerBoundNatLog 2 14 5 C (maurerTestNatLog mseq31 2 2 5) ∧
    Theorem2UpperBoundNatLog 2 14 5 C (maurerTestNatLog mseq31 2 2 5) := by
  have hpos1 : 0 < ((2 : ℝ) ^ 2)⁻¹ - C := by norm_num; linarith
  have hpos2 : 0 < 1 - 2 * C := by linarith
  have hlb_nat : Theorem2LowerBoundNatLog 2 14 5 C (maurerTestNatLog mseq31 2 2 5) := by
    rw [theorem2LowerBoundNatLog_iff, theorem2LowerRHSNatLog_def, mseq31_maurerTestNatLog_nonvac]
    set den : ℝ := (14 : ℝ) * (((2 : ℝ) ^ 2)⁻¹ + C)
    have hden_ge : (7 / 2 : ℝ) ≤ den := by dsimp only [den]; linarith
    have hden_pos : 0 < den := by linarith
    have hα_nonneg : 0 ≤ ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 + 1) * C) / den :=
      div_nonneg (by norm_num; linarith) hden_pos.le
    have hα_le : ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 + 1) * C) / den ≤ 8 / 7 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have harg_pos : 0 < (5 : ℝ) * ((1 - 2 * C) / den) :=
      mul_pos (by norm_num) (div_pos hpos2 hden_pos)
    have harg_le : (5 : ℝ) * ((1 - 2 * C) / den) ≤ 10 / 7 := by
      have hdiv : (1 - 2 * C) / den ≤ 2 / 7 := by rw [div_le_iff₀ hden_pos]; linarith
      linarith
    have h1 :
        ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 + 1) * C) / den *
            Real.log ((5 : ℝ) * ((1 - 2 * C) / den)) ≤
          ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 + 1) * C) / den * Real.log (10 / 7) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log harg_pos harg_le) hα_nonneg
    have h2 :
        ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 + 1) * C) / den * Real.log (10 / 7) ≤
          (8 / 7 : ℝ) * Real.log (10 / 7) :=
      mul_le_mul_of_nonneg_right hα_le (Real.log_nonneg (by norm_num))
    have h3 : (8 / 7 : ℝ) * Real.log (10 / 7) ≤ (1 / 5 : ℝ) * Real.log 288 := by
      have hpow : Real.log ((10 / 7 : ℝ) ^ 40) ≤ Real.log ((288 : ℝ) ^ 7) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hpow
      push_cast at hpow
      linarith
    dsimp only [den] at h1 h2
    norm_num at h1 h2 h3 ⊢
    linarith
  have hub_nat : Theorem2UpperBoundNatLog 2 14 5 C (maurerTestNatLog mseq31 2 2 5) := by
    rw [theorem2UpperBoundNatLog_iff, theorem2UpperRHSNatLog_def, mseq31_maurerTestNatLog_nonvac]
    have hlog_le : Real.log (((2 : ℝ) ^ 2)⁻¹ - C) ≤ Real.log (1 / 4) :=
      Real.log_le_log hpos1 (by norm_num; linarith)
    have h2 : 4 * (Real.log (5 / 14) - Real.log (1 / 4)) = 4 * Real.log (10 / 7) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h3 : (1 / 5 : ℝ) * Real.log 288 ≤ 4 * Real.log (10 / 7) := by
      have hpow : Real.log (288 : ℝ) ≤ Real.log ((10 / 7 : ℝ) ^ 20) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hpow
      push_cast at hpow
      linarith
    norm_num at h2 h3 ⊢
    linarith
  exact ⟨hpos1, hpos2,
    (theorem2LowerBound_iff_natLog mseq31 2 2 5 14 C).mpr hlb_nat,
    (theorem2UpperBound_iff_natLog mseq31 2 2 5 14 C).mpr hub_nat,
    hlb_nat, hub_nat⟩

/-- Joint non-vacuity witness showing that on `mseq31` with `k = 2`, `r = 2`, `L = 5`, `M = 14`,
all standing and domain positivity hypotheses hold and both Theorem 2 bounds (in base-2 and
natural-logarithm forms) hold simultaneously for all four correlation measures. -/
theorem theorem2_hypotheses_nonvacuous :
    ∃ (N : ℕ) (S : Fin N → Fin 2) (k r L M : ℕ),
      1 ≤ k ∧ 2 ≤ r ∧ 2 ≤ L ∧ M = (r + L) * k ∧ M ≤ N ∧
      0 < ((2 : ℝ) ^ k)⁻¹ - correlationMeasure S k ∧ 0 < 1 - 2 * correlationMeasure S k ∧
      0 < ((2 : ℝ) ^ k)⁻¹ - msCorrelationMeasure S k ∧ 0 < 1 - 2 * msCorrelationMeasure S k ∧
      0 < ((2 : ℝ) ^ 2)⁻¹ - acfCorrelation S ∧ 0 < 1 - 2 * acfCorrelation S ∧
      0 < ((2 : ℝ) ^ 2)⁻¹ - pearsonAcfCorrelation S ∧ 0 < 1 - 2 * pearsonAcfCorrelation S ∧
      Theorem2LowerBound k M L (correlationMeasure S k) (maurerTest S k r L) ∧
      Theorem2UpperBound k M L (correlationMeasure S k) (maurerTest S k r L) ∧
      Theorem2LowerBoundNatLog k M L (correlationMeasure S k) (maurerTestNatLog S k r L) ∧
      Theorem2UpperBoundNatLog k M L (correlationMeasure S k) (maurerTestNatLog S k r L) ∧
      Theorem2LowerBound k M L (msCorrelationMeasure S k) (maurerTest S k r L) ∧
      Theorem2UpperBound k M L (msCorrelationMeasure S k) (maurerTest S k r L) ∧
      Theorem2LowerBoundNatLog k M L (msCorrelationMeasure S k) (maurerTestNatLog S k r L) ∧
      Theorem2UpperBoundNatLog k M L (msCorrelationMeasure S k) (maurerTestNatLog S k r L) ∧
      Theorem2LowerBound 2 M L (acfCorrelation S) (maurerTest S 2 r L) ∧
      Theorem2UpperBound 2 M L (acfCorrelation S) (maurerTest S 2 r L) ∧
      Theorem2LowerBoundNatLog 2 M L (acfCorrelation S) (maurerTestNatLog S 2 r L) ∧
      Theorem2UpperBoundNatLog 2 M L (acfCorrelation S) (maurerTestNatLog S 2 r L) ∧
      Theorem2LowerBound 2 M L (pearsonAcfCorrelation S) (maurerTest S 2 r L) ∧
      Theorem2UpperBound 2 M L (pearsonAcfCorrelation S) (maurerTest S 2 r L) ∧
      Theorem2LowerBoundNatLog 2 M L (pearsonAcfCorrelation S) (maurerTestNatLog S 2 r L) ∧
      Theorem2UpperBoundNatLog 2 M L (pearsonAcfCorrelation S) (maurerTestNatLog S 2 r L) := by
  obtain ⟨hc1, hc2, hcl, hcu, hcln, hcun⟩ :=
    mseq31_nonvac_of_le (correlationMeasure_nonneg mseq31 2) mseq31_correlationMeasure_two_le
  obtain ⟨hm1, hm2, hml, hmu, hmln, hmun⟩ :=
    mseq31_nonvac_of_le (msCorrelationMeasure_nonneg mseq31 2) mseq31_msCorrelationMeasure_two_le
  obtain ⟨ha1, ha2, hal, hau, haln, haun⟩ :=
    mseq31_nonvac_of_le (acfCorrelation_nonneg mseq31) (by linarith [mseq31_acfCorrelation_le])
  obtain ⟨hp1, hp2, hpl, hpu, hpln, hpun⟩ :=
    mseq31_nonvac_of_le (pearsonAcfCorrelation_nonneg mseq31)
      (by linarith [mseq31_pearsonAcfCorrelation_le])
  exact ⟨31, mseq31, 2, 2, 5, 14, by omega, by omega, by omega, rfl, by omega,
    hc1, hc2, hm1, hm2, ha1, ha2, hp1, hp2,
    hcl, hcu, hcln, hcun, hml, hmu, hmln, hmun, hal, hau, haln, haun, hpl, hpu, hpln, hpun⟩

end Papers.arxiv_2603_13525
