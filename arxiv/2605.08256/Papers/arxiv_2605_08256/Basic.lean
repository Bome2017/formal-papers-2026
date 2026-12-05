module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R Povolotsky, "Frequency Ordered
   Ratio Families Arising from the Factorization of $p_{m-1}+1$", arXiv:2605.08256,
   https://arxiv.org/abs/2605.08256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Core Definitions and Structural Results for `arXiv:2605.08256`

Core definitions and elementary structural theorems from Alexander R. Povolotsky,
*"The Frequency-Ordered Ratio Sequence Derived from Prime Successors and OEIS A223881"*
(`arXiv:2605.08256`), formalized under `Papers.arxiv_2605_08256`.

## Main declarations

- **Section 2 (definitions)**: `oneIndexedPrime`, `primeSucc`, `largestPrimeFactor`, `ratioSeq`,
  `IsA223881`, `ratioMultiset`, `ratioCount`, `unfilteredRatioCount`, `distinctRatios`,
  `freqOrder`, `frequencyOrderedRatios`, `frequencyOrderedRatios_def`
- **Section 4 (parity constraint)**: `theorem1_even_ratioSeq`, `even_ratioSeq`,
  `even_of_mem_ratioMultiset`, `two_le_of_mem_ratioMultiset`, `ratioCount_eq_zero_of_odd`,
  `unfilteredRatioCount_eq_zero_of_odd`
- **Section 8 (prime values of $R_m$)**: `prime_ratioSeq_eq_two`, `two_mem_ratioMultiset`,
  `prime_mem_ratioMultiset_iff`, `distinctRatios_filter_prime`
- **Section 10 (linear families / collinearity)**:
  `primeSucc_eq_ratioSeq_mul_largestPrimeFactor_real`, `linear_family_collinear`,
  `index_lt_primeSucc_div_ratioSeq`, `index_lt_primeSucc_div_ratioSeq_iff`
- **Concrete small witnesses**: `ratioSeq_six`, `largestPrimeFactor_six`,
  `ratioSeq_thirteen`, `isA223881_thirteen`, `ratioMultiset_thirteen`,
  `frequencyOrderedRatios_thirteen`, `ratioSeq_thirty_nine`, `isA223881_thirty_nine`

## Source correspondence

- `...tex`, Section 2 (Definition): `oneIndexedPrime`,
  `primeSucc`, `largestPrimeFactor`, `ratioSeq`, `IsA223881`, `ratioMultiset`, `ratioCount`,
  `distinctRatios`, `frequencyOrderedRatios`, `frequencyOrderedRatios_def`.
- Section 4 (Theorem 1): `theorem1_even_ratioSeq`, `even_ratioSeq`.
- Section 8 (Prime values of $R_m$): `prime_ratioSeq_eq_two`, `prime_mem_ratioMultiset_iff`,
  `distinctRatios_filter_prime`.
- Section 10 (Linear families phenomenon): `linear_family_collinear`,
  `index_lt_primeSucc_div_ratioSeq`, `index_lt_primeSucc_div_ratioSeq_iff`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_08256/AnalyticBounds.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08256

open Finset

/-! ### 1. Section 2: One-Indexed Primes, Successor Factorization, and $\mathcal{M}(N)$ -/

/-- One-indexed $n$-th prime number $p_n$ (for $n \ge 1$, $p_1 = 2$, $p_2 = 3$, etc.). -/
noncomputable def oneIndexedPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Definitional unfolding of `oneIndexedPrime`. -/
lemma oneIndexedPrime_def (n : ℕ) :
    oneIndexedPrime n = Nat.nth Nat.Prime (n - 1) := rfl

/-- Every `oneIndexedPrime n` is prime. -/
theorem prime_oneIndexedPrime (n : ℕ) : (oneIndexedPrime n).Prime :=
  Nat.prime_nth_prime (n - 1)

/-- Positivity `0 < oneIndexedPrime n`. -/
theorem oneIndexedPrime_pos (n : ℕ) : 0 < oneIndexedPrime n :=
  (prime_oneIndexedPrime n).pos

/-- For $n \ge 2$, `oneIndexedPrime n ≥ 3` is an odd prime. -/
theorem three_le_oneIndexedPrime {n : ℕ} (hn : 2 ≤ n) : 3 ≤ oneIndexedPrime n := by
  have hlt : 0 < n - 1 := by omega
  have h2 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
  rw [Nat.nth_prime_zero_eq_two] at h2
  exact h2

/-- For $n \ge 2$, `oneIndexedPrime n` is odd. -/
theorem odd_oneIndexedPrime {n : ℕ} (hn : 2 ≤ n) : Odd (oneIndexedPrime n) :=
  (prime_oneIndexedPrime n).odd_of_ne_two (by have := three_le_oneIndexedPrime hn; omega)

/-- Strict monotonicity of `oneIndexedPrime` on positive indices $1 \le a < b$. -/
theorem oneIndexedPrime_strictMonoOn :
    StrictMonoOn oneIndexedPrime {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only [oneIndexedPrime]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Injectivity of `oneIndexedPrime` on positive indices $1 \le a, b$. -/
theorem oneIndexedPrime_injOn :
    Set.InjOn oneIndexedPrime {n : ℕ | 1 ≤ n} :=
  oneIndexedPrime_strictMonoOn.injOn

/-- If `q` is prime, then `oneIndexedPrime (q.primeCounting) = q`. -/
theorem oneIndexedPrime_primeCounting {q : ℕ} (hq : q.Prime) :
    oneIndexedPrime q.primeCounting = q := by
  have hc : Nat.count Nat.Prime q + 1 = q.primeCounting := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    simp [hq]
  rw [oneIndexedPrime_def, ← hc, Nat.add_sub_cancel]
  exact Nat.nth_count hq

/-- Characterization of `oneIndexedPrime n = q` for `1 ≤ n` and prime `q`. -/
theorem oneIndexedPrime_eq_iff_primeCounting {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) :
    oneIndexedPrime n = q ↔ n = q.primeCounting := by
  constructor
  · intro h
    have hq_pos : 1 ≤ q.primeCounting := by
      have h2 : (2 : ℕ).primeCounting ≤ q.primeCounting := Nat.monotone_primeCounting hq.two_le
      have h2eq : (2 : ℕ).primeCounting = 1 := by decide
      omega
    exact oneIndexedPrime_injOn hn hq_pos (h.trans (oneIndexedPrime_primeCounting hq).symm)
  · rintro rfl
    exact oneIndexedPrime_primeCounting hq

/-- Prime successor $n_m = p_{m - 1} + 1$. -/
noncomputable def primeSucc (m : ℕ) : ℕ :=
  oneIndexedPrime (m - 1) + 1

/-- Definitional unfolding of `primeSucc`. -/
lemma primeSucc_def (m : ℕ) :
    primeSucc m = oneIndexedPrime (m - 1) + 1 := rfl

/-- For all $m$, `1 < primeSucc m`. -/
theorem one_lt_primeSucc (m : ℕ) : 1 < primeSucc m := by
  have := (prime_oneIndexedPrime (m - 1)).two_le
  rw [primeSucc_def]
  omega

/-- For $m \ge 3$, `4 ≤ primeSucc m`. -/
theorem four_le_primeSucc {m : ℕ} (hm : 3 ≤ m) : 4 ≤ primeSucc m := by
  have := three_le_oneIndexedPrime (by omega : 2 ≤ m - 1)
  rw [primeSucc_def]
  omega

/-- For $m \ge 3$, `primeSucc m` is even. -/
theorem even_primeSucc {m : ℕ} (hm : 3 ≤ m) : Even (primeSucc m) := by
  rw [primeSucc_def]
  exact (odd_oneIndexedPrime (by omega : 2 ≤ m - 1)).add_one

/-- Greatest prime factor $L_m = \max \{ q : q \mid n_m,\; q \text{ prime} \}$ of $n_m$. -/
noncomputable def largestPrimeFactor (m : ℕ) : ℕ :=
  (primeSucc m).maxPrimeFac

/-- Definitional unfolding of `largestPrimeFactor`. -/
lemma largestPrimeFactor_def (m : ℕ) :
    largestPrimeFactor m = (primeSucc m).maxPrimeFac := rfl

/-- `largestPrimeFactor m` is always prime. -/
theorem prime_largestPrimeFactor (m : ℕ) : (largestPrimeFactor m).Prime :=
  Nat.prime_maxPrimeFac_of_one_lt (one_lt_primeSucc m)

/-- `largestPrimeFactor m` divides `primeSucc m`. -/
theorem largestPrimeFactor_dvd (m : ℕ) : largestPrimeFactor m ∣ primeSucc m :=
  Nat.maxPrimeFac_dvd

/-- `largestPrimeFactor m` is the greatest prime divisor of `primeSucc m`. -/
theorem isGreatest_largestPrimeFactor (m : ℕ) :
    IsGreatest {q : ℕ | q.Prime ∧ q ∣ primeSucc m} (largestPrimeFactor m) :=
  Nat.isGreatest_maxPrimeFac (one_lt_primeSucc m)

/-- Every prime divisor of `primeSucc m` is at most `largestPrimeFactor m`. -/
theorem le_largestPrimeFactor {m q : ℕ} (hq : q.Prime) (hd : q ∣ primeSucc m) :
    q ≤ largestPrimeFactor m :=
  (isGreatest_largestPrimeFactor m).2 ⟨hq, hd⟩

/-- Remaining ratio $R_m = n_m / L_m$. -/
noncomputable def ratioSeq (m : ℕ) : ℕ :=
  primeSucc m / largestPrimeFactor m

/-- Definitional unfolding of `ratioSeq`. -/
lemma ratioSeq_def (m : ℕ) :
    ratioSeq m = primeSucc m / largestPrimeFactor m := rfl

/-- Factorization identity $L_m \cdot R_m = n_m$. -/
theorem largestPrimeFactor_mul_ratioSeq (m : ℕ) :
    largestPrimeFactor m * ratioSeq m = primeSucc m :=
  Nat.mul_div_cancel' (largestPrimeFactor_dvd m)

/-- Factorization identity $R_m \cdot L_m = n_m$. -/
theorem ratioSeq_mul_largestPrimeFactor (m : ℕ) :
    ratioSeq m * largestPrimeFactor m = primeSucc m := by
  rw [mul_comm, largestPrimeFactor_mul_ratioSeq]

/-- Positivity $0 < R_m$. -/
theorem ratioSeq_pos (m : ℕ) : 0 < ratioSeq m := by
  by_contra h
  have h0 : ratioSeq m = 0 := by omega
  have hmul := largestPrimeFactor_mul_ratioSeq m
  rw [h0, mul_zero] at hmul
  have := one_lt_primeSucc m
  omega

/-- For $m \ge 3$, $2 \le R_m$. -/
theorem two_le_ratioSeq {m : ℕ} (hm : 3 ≤ m) : 2 ≤ ratioSeq m := by
  have he : Even (primeSucc m) := even_primeSucc hm
  have hlt : 2 < primeSucc m := by have := four_le_primeSucc hm; omega
  have hnot_prime : ¬ (primeSucc m).Prime := by
    intro hp
    have h2 : 2 ∣ primeSucc m := even_iff_two_dvd.mp he
    have h := (hp.dvd_iff_eq (by decide)).mp h2
    omega
  have hne : ratioSeq m ≠ 1 := by
    intro h1
    have hmul := largestPrimeFactor_mul_ratioSeq m
    rw [h1, mul_one] at hmul
    exact hnot_prime (hmul ▸ prime_largestPrimeFactor m)
  have hpos := ratioSeq_pos m
  omega

/-- If $n_m = r \cdot L$ with $L$ prime and every prime divisor of $r$ at most $L$ (for example,
$r < L$), then $L_m = L$ and $R_m = r$. -/
theorem largestPrimeFactor_and_ratioSeq_of_mul {m r L : ℕ} (hL : L.Prime)
    (hmul : primeSucc m = r * L) (hr : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ L) :
    largestPrimeFactor m = L ∧ ratioSeq m = r := by
  have hL_le : L ≤ largestPrimeFactor m :=
    le_largestPrimeFactor hL ⟨r, by rw [hmul, mul_comm]⟩
  have hLm_le : largestPrimeFactor m ≤ L := by
    have hd : largestPrimeFactor m ∣ r * L := hmul ▸ largestPrimeFactor_dvd m
    rcases (prime_largestPrimeFactor m).dvd_mul.mp hd with hdr | hdL
    · exact hr (largestPrimeFactor m) (prime_largestPrimeFactor m) hdr
    · exact Nat.le_of_dvd hL.pos hdL
  have hLeq : largestPrimeFactor m = L := le_antisymm hLm_le hL_le
  refine ⟨hLeq, ?_⟩
  rw [ratioSeq_def, hmul, hLeq, Nat.mul_div_cancel _ hL.pos]

/-- OEIS A223881 membership condition: $L_m > m$. -/
def IsA223881 (m : ℕ) : Prop :=
  m < largestPrimeFactor m

/-- Characterization of `IsA223881`. -/
@[simp, grind =]
lemma isA223881_iff (m : ℕ) : IsA223881 m ↔ m < largestPrimeFactor m := Iff.rfl

/-- Multiset $\mathcal{M}(N) = \{ R_m : 3 \le m \le N \text{ and } L_m > m \}$. -/
noncomputable def ratioMultiset (N : ℕ) : Multiset ℕ := by
  classical
  exact ((Finset.Icc 3 N).filter IsA223881).val.map ratioSeq

/-- Definitional unfolding of `ratioMultiset`. -/
lemma ratioMultiset_def (N : ℕ) :
    ratioMultiset N =
      (@Finset.filter ℕ IsA223881 (Classical.decPred _) (Finset.Icc 3 N)).val.map ratioSeq := by
  classical
  rfl

/-- Membership characterization for `ratioMultiset N`. -/
@[simp, grind =]
theorem mem_ratioMultiset_iff {N r : ℕ} :
    r ∈ ratioMultiset N ↔ ∃ m ∈ Finset.Icc 3 N, IsA223881 m ∧ ratioSeq m = r := by
  classical
  rw [ratioMultiset, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨m, ⟨hm, hA⟩, hr⟩ ↦ ⟨m, hm, hA, hr⟩, fun ⟨m, hm, hA, hr⟩ ↦ ⟨m, ⟨hm, hA⟩, hr⟩⟩

/-- Frequency count of $r$ in $\mathcal{M}(N)$. -/
noncomputable def ratioCount (N r : ℕ) : ℕ :=
  (ratioMultiset N).count r

/-- Definitional unfolding of `ratioCount`. -/
lemma ratioCount_def (N r : ℕ) :
    ratioCount N r = (ratioMultiset N).count r := rfl

/-- Cardinality expression for `ratioCount N r`. -/
theorem ratioCount_eq_card (N r : ℕ) :
    ratioCount N r =
      (@Finset.filter ℕ (fun m ↦ IsA223881 m ∧ ratioSeq m = r)
        (Classical.decPred _) (Finset.Icc 3 N)).card := by
  classical
  rw [ratioCount_def, ratioMultiset, Multiset.count_map]
  have heq : (Multiset.filter (fun a ↦ r = ratioSeq a) ((Finset.Icc 3 N).filter IsA223881).val) =
      ((Finset.Icc 3 N).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = r)).val := by
    rw [Finset.filter_val, Finset.filter_val, Multiset.filter_filter]
    refine Multiset.filter_congr fun m _ ↦ ?_
    tauto
  rw [heq, Finset.card_def]
  convert rfl

/-- Positivity of `ratioCount N r` is equivalent to membership in `ratioMultiset N`. -/
theorem ratioCount_pos_iff_mem {N r : ℕ} :
    0 < ratioCount N r ↔ r ∈ ratioMultiset N :=
  Multiset.count_pos

/-- Monotonicity of `ratioCount N r` in the cutoff `N`. -/
theorem ratioCount_mono {N₁ N₂ r : ℕ} (hN : N₁ ≤ N₂) :
    ratioCount N₁ r ≤ ratioCount N₂ r := by
  classical
  rw [ratioCount_eq_card, ratioCount_eq_card]
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans hN⟩, hm.2⟩

/-- Unfiltered count $\#\{ 3 \le m \le N : R_m = r \}$. -/
noncomputable def unfilteredRatioCount (N r : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 3 N).filter (fun m ↦ ratioSeq m = r)).card

/-- Definitional unfolding of `unfilteredRatioCount`. -/
lemma unfilteredRatioCount_def (N r : ℕ) :
    unfilteredRatioCount N r =
      ((Finset.Icc 3 N).filter (fun m ↦ ratioSeq m = r)).card := by
  rw [unfilteredRatioCount]

/-- The filtered count never exceeds the unfiltered count. -/
theorem ratioCount_le_unfilteredRatioCount (N r : ℕ) :
    ratioCount N r ≤ unfilteredRatioCount N r := by
  classical
  rw [ratioCount_eq_card, unfilteredRatioCount_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨hm.1, hm.2.2⟩

/-- Set of distinct ratio values occurring in $\mathcal{M}(N)$. -/
noncomputable def distinctRatios (N : ℕ) : Finset ℕ :=
  (ratioMultiset N).toFinset

/-- Definitional unfolding of `distinctRatios`. -/
lemma distinctRatios_def (N : ℕ) :
    distinctRatios N = (ratioMultiset N).toFinset := rfl

/-- Membership characterization for `distinctRatios N`. -/
@[simp, grind =]
theorem mem_distinctRatios_iff {N r : ℕ} :
    r ∈ distinctRatios N ↔ r ∈ ratioMultiset N :=
  Multiset.mem_toFinset

/-- Total order on ratios sorting by decreasing frequency in $\mathcal{M}(N)$ (breaking ties by
numerical order). -/
def freqOrder (N a b : ℕ) : Prop :=
  ratioCount N b < ratioCount N a ∨ (ratioCount N b = ratioCount N a ∧ a ≤ b)

/-- Definitional unfolding of `freqOrder`. -/
lemma freqOrder_def (N a b : ℕ) :
    freqOrder N a b ↔
      ratioCount N b < ratioCount N a ∨ (ratioCount N b = ratioCount N a ∧ a ≤ b) :=
  Iff.rfl

/-- Transitivity of the decreasing-frequency ratio order `freqOrder N`. -/
instance instIsTransFreqOrder (N : ℕ) : IsTrans ℕ (freqOrder N) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1 ▸ hbc)
    · exact Or.inr ⟨hbc1.trans hab1, hab2.trans hbc2⟩

/-- Antisymmetry of the decreasing-frequency ratio order `freqOrder N`. -/
instance instAntisymmFreqOrder (N : ℕ) : Std.Antisymm (freqOrder N) where
  antisymm a b hab hba := by
    rcases hab with hab | ⟨_, hab2⟩ <;> rcases hba with hba | ⟨_, hba2⟩
    · omega
    · omega
    · omega
    · exact le_antisymm hab2 hba2

/-- Totality of the decreasing-frequency ratio order `freqOrder N`. -/
instance instTotalFreqOrder (N : ℕ) : Std.Total (freqOrder N) where
  total a b := by
    by_cases hlt : ratioCount N b < ratioCount N a
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : ratioCount N a < ratioCount N b
      · exact Or.inr (Or.inl hgt)
      · have heq : ratioCount N a = ratioCount N b := by omega
        rcases le_total a b with hab | hba
        · exact Or.inl (Or.inr ⟨heq.symm, hab⟩)
        · exact Or.inr (Or.inr ⟨heq, hba⟩)

/-- The frequency-ordered sequence of distinct ratios in $\mathcal{M}(N)$. -/
noncomputable def frequencyOrderedRatios (N : ℕ) : List ℕ := by
  classical
  exact (distinctRatios N).sort (freqOrder N)

/-- Definitional unfolding of `frequencyOrderedRatios`. -/
lemma frequencyOrderedRatios_def (N : ℕ) :
    frequencyOrderedRatios N =
      @Finset.sort ℕ (distinctRatios N) (freqOrder N) (Classical.decRel _) _ _ _ := by
  classical
  rfl

/-- Membership in `frequencyOrderedRatios N`. -/
@[simp, grind =]
theorem mem_frequencyOrderedRatios_iff {N r : ℕ} :
    r ∈ frequencyOrderedRatios N ↔ r ∈ ratioMultiset N := by
  classical
  rw [frequencyOrderedRatios_def, Finset.mem_sort, mem_distinctRatios_iff]

/-- Every element of `frequencyOrderedRatios N` is unique. -/
theorem nodup_frequencyOrderedRatios (N : ℕ) : (frequencyOrderedRatios N).Nodup := by
  classical
  rw [frequencyOrderedRatios_def]
  exact (distinctRatios N).sort_nodup (freqOrder N)

/-- `frequencyOrderedRatios N` is sorted in non-increasing order of `ratioCount N`. -/
theorem pairwise_frequencyOrderedRatios (N : ℕ) :
    (frequencyOrderedRatios N).Pairwise (fun a b ↦ ratioCount N b ≤ ratioCount N a) := by
  classical
  rw [frequencyOrderedRatios_def]
  refine ((distinctRatios N).pairwise_sort (freqOrder N)).imp ?_
  intro a b hab
  rcases hab with h | ⟨h, _⟩ <;> omega

/-- Length of `frequencyOrderedRatios N` equals `(distinctRatios N).card`. -/
theorem length_frequencyOrderedRatios (N : ℕ) :
    (frequencyOrderedRatios N).length = (distinctRatios N).card := by
  classical
  rw [frequencyOrderedRatios_def]
  exact (distinctRatios N).length_sort (freqOrder N)

/-! ### 2. Section 4: The Parity Constraint -/

/-- **Unconditional parity of $R_m$**: for every $m \ge 3$, $R_m$ is even. -/
theorem even_ratioSeq {m : ℕ} (hm : 3 ≤ m) : Even (ratioSeq m) := by
  have h2dvd : 2 ∣ primeSucc m := even_iff_two_dvd.mp (even_primeSucc hm)
  by_cases hL2 : largestPrimeFactor m = 2
  · have hmul := largestPrimeFactor_mul_ratioSeq m
    rw [hL2] at hmul
    by_contra hodd
    have hnot2 : ¬ 2 ∣ ratioSeq m := fun hd ↦ hodd (even_iff_two_dvd.mpr hd)
    have hr1 : ratioSeq m = 1 := by
      by_contra hne
      have hpos := ratioSeq_pos m
      obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd hne
      have hq_dvd : q ∣ primeSucc m := hdq.trans ⟨2, by rw [mul_comm, hmul]⟩
      have hq_le : q ≤ 2 := hL2 ▸ le_largestPrimeFactor hq hq_dvd
      have hq2 : q = 2 := by have := hq.two_le; omega
      exact hnot2 (hq2 ▸ hdq)
    have := two_le_ratioSeq hm
    omega
  · have hL_prime := prime_largestPrimeFactor m
    have hcop : Nat.Coprime 2 (largestPrimeFactor m) :=
      (Nat.coprime_primes Nat.prime_two hL_prime).mpr (Ne.symm hL2)
    rw [← largestPrimeFactor_mul_ratioSeq m] at h2dvd
    exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_left h2dvd)

/-- Parity constraint under the A223881 filter: for all $m \ge 3$, if $L_m > m$,
then $R_m$ is even. -/
theorem theorem1_even_ratioSeq {m : ℕ} (hm : 3 ≤ m) (hA : IsA223881 m) :
    Even (ratioSeq m) := by
  have h2dvd : 2 ∣ primeSucc m := even_iff_two_dvd.mp (even_primeSucc hm)
  have hL_gt3 : 3 < largestPrimeFactor m := hm.trans_lt ((isA223881_iff m).mp hA)
  have hL_ne2 : largestPrimeFactor m ≠ 2 := by omega
  have hcop : Nat.Coprime 2 (largestPrimeFactor m) :=
    (Nat.coprime_primes Nat.prime_two (prime_largestPrimeFactor m)).mpr (Ne.symm hL_ne2)
  rw [← largestPrimeFactor_mul_ratioSeq m] at h2dvd
  exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_left h2dvd)

/-- Every element of $\mathcal{M}(N)$ is even. -/
theorem even_of_mem_ratioMultiset {N r : ℕ} (hr : r ∈ ratioMultiset N) : Even r := by
  rcases mem_ratioMultiset_iff.mp hr with ⟨m, hm, _, rfl⟩
  exact even_ratioSeq (Finset.mem_Icc.mp hm).1

/-- Every element of $\mathcal{M}(N)$ is at least $2$. -/
theorem two_le_of_mem_ratioMultiset {N r : ℕ} (hr : r ∈ ratioMultiset N) : 2 ≤ r := by
  rcases mem_ratioMultiset_iff.mp hr with ⟨m, hm, _, rfl⟩
  exact two_le_ratioSeq (Finset.mem_Icc.mp hm).1

/-- Odd values never appear in $R_m$ for $m \ge 3$. -/
theorem ratioSeq_ne_of_odd {m r : ℕ} (hm : 3 ≤ m) (hr : Odd r) : ratioSeq m ≠ r := by
  intro heq
  exact (Nat.not_even_iff_odd.mpr hr) (heq ▸ even_ratioSeq hm)

/-- For any odd $r$, the filtered count in $\mathcal{M}(N)$ is identically zero. -/
theorem ratioCount_eq_zero_of_odd (N : ℕ) {r : ℕ} (hr : Odd r) :
    ratioCount N r = 0 := by
  rw [ratioCount_def, Multiset.count_eq_zero]
  intro hmem
  exact (Nat.not_even_iff_odd.mpr hr) (even_of_mem_ratioMultiset hmem)

/-- For any odd $r$, the unfiltered count over $3 \le m \le N$ is identically zero. -/
theorem unfilteredRatioCount_eq_zero_of_odd (N : ℕ) {r : ℕ} (hr : Odd r) :
    unfilteredRatioCount N r = 0 := by
  rw [unfilteredRatioCount_def, Finset.card_eq_zero]
  refine Finset.filter_eq_empty_iff.mpr fun m hm ↦ ?_
  exact ratioSeq_ne_of_odd (Finset.mem_Icc.mp hm).1 hr

/-! ### 3. Section 8: Prime Values of $R_m$ and Concrete Witnesses -/

private lemma oneIndexedPrime_of_count {n p : ℕ}
    (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    oneIndexedPrime n = p := by
  rw [oneIndexedPrime_def, ← hc]
  exact Nat.nth_count hp

private lemma prime_11 : Nat.Prime 11 := by decide
private lemma prime_37 : Nat.Prime 37 := by decide
private lemma prime_163 : Nat.Prime 163 := by decide

private def smallPrimeBool163 (x : ℕ) : Bool :=
  decide (2 ≤ x) &&
  (x == 2 || x % 2 != 0) && (x == 3 || x % 3 != 0) &&
  (x == 5 || x % 5 != 0) && (x == 7 || x % 7 != 0) &&
  (x == 11 || x % 11 != 0) && (x == 13 || x % 13 != 0)

private lemma smallPrimeBool163_iff {x : ℕ} (hx : x < 163) :
    smallPrimeBool163 x = true ↔ x.Prime := by
  constructor
  · intro h
    simp only [smallPrimeBool163, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hx2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩
    by_contra hnp
    have hm_prime : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : x.minFac * x.minFac ≤ x := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_le12 : x.minFac ≤ 12 := by nlinarith
    have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
    have hm_small : ∀ p ∈ (Finset.Icc 2 12).filter Nat.Prime,
        p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by decide
    have hm_cases := hm_small x.minFac
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_prime.two_le, hm_le12⟩, hm_prime⟩)
    rcases hm_cases with hmf | hmf | hmf | hmf | hmf <;> rw [hmf] at hm_dvd
    · rcases h2 with rfl | h2
      · exact hnp (by decide)
      · exact h2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    · rcases h3 with rfl | h3
      · exact hnp (by decide)
      · exact h3 (Nat.mod_eq_zero_of_dvd hm_dvd)
    · rcases h5 with rfl | h5
      · exact hnp (by decide)
      · exact h5 (Nat.mod_eq_zero_of_dvd hm_dvd)
    · rcases h7 with rfl | h7
      · exact hnp (by decide)
      · exact h7 (Nat.mod_eq_zero_of_dvd hm_dvd)
    · rcases h11 with rfl | h11
      · exact hnp (by decide)
      · exact h11 (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro hp
    have hnd : ∀ d : ℕ, 1 < d → x = d ∨ x % d ≠ 0 := fun d hd ↦ by
      by_cases heq : x = d
      · exact Or.inl heq
      · exact Or.inr fun hmod ↦ by
          rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    simp only [smallPrimeBool163, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨hp.two_le, hnd 2 (by decide)⟩, hnd 3 (by decide)⟩, hnd 5 (by decide)⟩,
      hnd 7 (by decide)⟩, hnd 11 (by decide)⟩, hnd 13 (by decide)⟩

private def countRangeTree (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, a, lim => if a < lim then if f a then 1 else 0 else 0
  | d + 1, a, lim =>
      if a < lim then
        countRangeTree f d a lim + countRangeTree f d (a + 2 ^ d) lim
      else 0

private lemma countRangeTree_eq (f : ℕ → Bool) : ∀ d a lim : ℕ,
    countRangeTree f d a lim =
      ((Finset.Ico a (min lim (a + 2 ^ d))).filter (fun j ↦ f j = true)).card
  | 0, a, lim => by
      simp only [countRangeTree, pow_zero]
      by_cases h : a < lim
      · have hmin : min lim (a + 1) = a + 1 := min_eq_right (by omega)
        simp only [h, ↓reduceIte, hmin, Nat.Ico_succ_singleton, Finset.filter_singleton]
        by_cases hfa : f a = true
        · simp [hfa]
        · simp [hfa]
      · have hmin : min lim (a + 1) ≤ a := min_le_of_left_le (by omega)
        simp only [h, ↓reduceIte, Finset.Ico_eq_empty_of_le hmin, Finset.filter_empty,
          Finset.card_empty]
  | d + 1, a, lim => by
      simp only [countRangeTree]
      by_cases h : a < lim
      · simp only [h, ↓reduceIte]
        rw [countRangeTree_eq f d a lim, countRangeTree_eq f d (a + 2 ^ d) lim]
        have hpart : Finset.Ico a (min lim (a + 2 ^ (d + 1))) =
            Finset.Ico a (min lim (a + 2 ^ d)) ∪
            Finset.Ico (a + 2 ^ d) (min lim (a + 2 ^ d + 2 ^ d)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_union]
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        have hdisj : Disjoint (Finset.Ico a (min lim (a + 2 ^ d)))
            (Finset.Ico (a + 2 ^ d) (min lim (a + 2 ^ d + 2 ^ d))) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Finset.mem_Ico] at h1 h2
          omega
        have hdisj_filt : Disjoint
            ((Finset.Ico a (min lim (a + 2 ^ d))).filter (fun j ↦ f j = true))
            ((Finset.Ico (a + 2 ^ d) (min lim (a + 2 ^ d + 2 ^ d))).filter
              (fun j ↦ f j = true)) :=
          hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisj_filt]
      · have hmin : min lim (a + 2 ^ (d + 1)) ≤ a := min_le_of_left_le (by omega)
        simp only [h, ↓reduceIte, Finset.Ico_eq_empty_of_le hmin, Finset.filter_empty,
          Finset.card_empty]

private lemma count_prime_163 : Nat.count Nat.Prime 163 = 37 := by
  have hchk : countRangeTree smallPrimeBool163 8 0 163 = 37 := rfl
  rw [countRangeTree_eq] at hchk
  have hmin : min 163 (0 + 2 ^ 8) = 163 := by decide
  rw [hmin, ← Finset.range_eq_Ico] at hchk
  rw [Nat.count_eq_card_filter_range, ← hchk]
  refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, (smallPrimeBool163_iff hx.1).mpr hx.2⟩
  · intro _ _ _ _ h; exact h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1,
      (smallPrimeBool163_iff hx.1).mp hx.2⟩, rfl⟩

/-- At $m = 6$, $p_5 = 11$, $n_6 = 12$, $L_6 = 3$, and $R_6 = 4$. -/
theorem largestPrimeFactor_six : largestPrimeFactor 6 = 3 := by
  have hp11 : oneIndexedPrime 5 = 11 :=
    oneIndexedPrime_of_count prime_11 (by decide)
  have h12 : primeSucc 6 = 4 * 3 := by
    rw [primeSucc_def, show 6 - 1 = 5 by rfl, hp11]
  have hdvd : ∀ q : ℕ, q.Prime → q ∣ 4 → q ≤ 3 := fun q hq hd ↦ by
    have hle := Nat.le_of_dvd (by decide) hd
    have h4 : q ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq) (by decide)
    omega
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h12 hdvd).1

/-- At $m = 6$, $R_6 = 4$. -/
theorem ratioSeq_six : ratioSeq 6 = 4 := by
  have hp11 : oneIndexedPrime 5 = 11 :=
    oneIndexedPrime_of_count prime_11 (by decide)
  have h12 : primeSucc 6 = 4 * 3 := by
    rw [primeSucc_def, show 6 - 1 = 5 by rfl, hp11]
  have hdvd : ∀ q : ℕ, q.Prime → q ∣ 4 → q ≤ 3 := fun q hq hd ↦ by
    have := Nat.le_of_dvd (by decide) hd
    have h4 : q ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq) (by decide)
    omega
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h12 hdvd).2

/-- At $m = 6$, $L_6 = 3 \not> 6$, so $6 \notin \mathrm{A223881}$. -/
theorem not_isA223881_six : ¬ IsA223881 6 := by
  rw [isA223881_iff, largestPrimeFactor_six]
  omega

/-- At $m = 13$, $p_{12} = 37$, $n_{13} = 38 = 2 \cdot 19$, so $L_{13} = 19$ and $R_{13} = 2$. -/
theorem largestPrimeFactor_thirteen : largestPrimeFactor 13 = 19 := by
  have hp37 : oneIndexedPrime 12 = 37 :=
    oneIndexedPrime_of_count prime_37 (by decide)
  have h38 : primeSucc 13 = 2 * 19 := by
    rw [primeSucc_def, show 13 - 1 = 12 by rfl, hp37]
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h38 fun q _ hd ↦
    (Nat.le_of_dvd (by decide) hd).trans (by decide)).1

/-- At $m = 13$, $R_{13} = 2$. -/
theorem ratioSeq_thirteen : ratioSeq 13 = 2 := by
  have hp37 : oneIndexedPrime 12 = 37 :=
    oneIndexedPrime_of_count prime_37 (by decide)
  have h38 : primeSucc 13 = 2 * 19 := by
    rw [primeSucc_def, show 13 - 1 = 12 by rfl, hp37]
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h38 fun q _ hd ↦
    (Nat.le_of_dvd (by decide) hd).trans (by decide)).2

/-- $13 \in \mathrm{A223881}$ since $L_{13} = 19 > 13$. -/
theorem isA223881_thirteen : IsA223881 13 := by
  rw [isA223881_iff, largestPrimeFactor_thirteen]
  omega

/-- At $m = 39$, $p_{38} = 163$, $n_{39} = 164 = 4 \cdot 41$, so $L_{39} = 41 > 39$ and
$R_{39} = 4$. -/
theorem largestPrimeFactor_thirty_nine : largestPrimeFactor 39 = 41 := by
  have hp163 : oneIndexedPrime 38 = 163 :=
    oneIndexedPrime_of_count prime_163 count_prime_163
  have h164 : primeSucc 39 = 4 * 41 := by
    rw [primeSucc_def, show 39 - 1 = 38 by rfl, hp163]
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h164 fun q _ hd ↦
    (Nat.le_of_dvd (by decide) hd).trans (by decide)).1

/-- At $m = 39$, $R_{39} = 4$. -/
theorem ratioSeq_thirty_nine : ratioSeq 39 = 4 := by
  have hp163 : oneIndexedPrime 38 = 163 :=
    oneIndexedPrime_of_count prime_163 count_prime_163
  have h164 : primeSucc 39 = 4 * 41 := by
    rw [primeSucc_def, show 39 - 1 = 38 by rfl, hp163]
  exact (largestPrimeFactor_and_ratioSeq_of_mul (by decide) h164 fun q _ hd ↦
    (Nat.le_of_dvd (by decide) hd).trans (by decide)).2

/-- $39 \in \mathrm{A223881}$ since $L_{39} = 41 > 39$. -/
theorem isA223881_thirty_nine : IsA223881 39 := by
  rw [isA223881_iff, largestPrimeFactor_thirty_nine]
  omega

/-- For $N \ge 13$, $2 \in \mathcal{M}(N)$. -/
theorem two_mem_ratioMultiset {N : ℕ} (hN : 13 ≤ N) : 2 ∈ ratioMultiset N :=
  mem_ratioMultiset_iff.mpr
    ⟨13, Finset.mem_Icc.mpr ⟨by omega, hN⟩, isA223881_thirteen, ratioSeq_thirteen⟩

/-- If $R_m$ is prime for $m \ge 3$, then $R_m = 2$. -/
theorem prime_ratioSeq_eq_two {m : ℕ} (hm : 3 ≤ m) (hp : (ratioSeq m).Prime) :
    ratioSeq m = 2 :=
  (hp.even_iff).mp (even_ratioSeq hm)

/-- Any prime value occurring in $\mathcal{M}(N)$ is necessarily $2$. -/
theorem prime_mem_ratioMultiset_iff {N r : ℕ} (hr : r ∈ ratioMultiset N) :
    r.Prime ↔ r = 2 := by
  constructor
  · intro hp
    exact (hp.even_iff).mp (even_of_mem_ratioMultiset hr)
  · rintro rfl
    exact Nat.prime_two

/-- For $N \ge 13$, filtering `distinctRatios N` to primes yields `{2}`. -/
theorem distinctRatios_filter_prime {N : ℕ} (hN : 13 ≤ N) :
    (distinctRatios N).filter Nat.Prime = {2} := by
  ext r
  simp only [Finset.mem_filter, mem_distinctRatios_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hp⟩
    exact (prime_mem_ratioMultiset_iff hr).mp hp
  · rintro rfl
    exact ⟨two_mem_ratioMultiset hN, Nat.prime_two⟩

private lemma not_isA223881_of_small {m : ℕ} (hm3 : 3 ≤ m) (hm12 : m ≤ 12) :
    ¬ IsA223881 m := by
  have aux : ∀ p L : ℕ, oneIndexedPrime (m - 1) = p →
      L.Prime → L ≤ m → (∀ q : ℕ, q.Prime → q ∣ p + 1 → q ≤ L) → ¬ IsA223881 m := by
    intro p L hp _ hLm hmax hA
    have hsucc : primeSucc m = p + 1 := by rw [primeSucc_def, hp]
    have hL_le : largestPrimeFactor m ≤ L := by
      rw [largestPrimeFactor_def, hsucc]
      have h1lt : 1 < p + 1 := by
        have hpos : 0 < p := hp ▸ oneIndexedPrime_pos (m - 1)
        omega
      exact (Nat.maxPrimeFac_le_iff h1lt).mpr hmax
    rw [isA223881_iff] at hA
    omega
  have hdvd_le : ∀ n L : ℕ, 0 < n → (∀ q ∈ Finset.Icc 2 n, q.Prime → q ∣ n → q ≤ L) →
      ∀ q : ℕ, q.Prime → q ∣ n → q ≤ L := fun n L hn h q hq hd ↦
    h q (Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_of_dvd hn hd⟩) hq hd
  interval_cases m
  · exact aux 3 2 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 4 2 (by decide) (by decide))
  · exact aux 5 3 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 6 3 (by decide) (by decide))
  · exact aux 7 2 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 8 2 (by decide) (by decide))
  · exact aux 11 3 (oneIndexedPrime_of_count prime_11 (by decide))
      (by decide) (by decide) (hdvd_le 12 3 (by decide) (by decide))
  · exact aux 13 7 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 14 7 (by decide) (by decide))
  · exact aux 17 3 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 18 3 (by decide) (by decide))
  · exact aux 19 5 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 20 5 (by decide) (by decide))
  · exact aux 23 3 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 24 3 (by decide) (by decide))
  · exact aux 29 5 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 30 5 (by decide) (by decide))
  · exact aux 31 2 (oneIndexedPrime_of_count (by decide) (by decide))
      (by decide) (by decide) (hdvd_le 32 2 (by decide) (by decide))

/-- At $N = 13$, the filtered multiset $\mathcal{M}(13)$ is the singleton `{2}`. -/
theorem ratioMultiset_thirteen : ratioMultiset 13 = {2} := by
  classical
  have hfilt : (Finset.Icc 3 13).filter IsA223881 = {13} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm3, hm13⟩, hA⟩
      by_contra hne
      exact not_isA223881_of_small hm3 (by omega) hA
    · rintro rfl
      exact ⟨⟨by decide, by decide⟩, isA223881_thirteen⟩
  rw [ratioMultiset_def, hfilt]
  simp [ratioSeq_thirteen]

/-- At $N = 13$, `distinctRatios 13 = {2}`. -/
theorem distinctRatios_thirteen : distinctRatios 13 = {2} := by
  rw [distinctRatios_def, ratioMultiset_thirteen]
  simp

/-- At $N = 13$, `frequencyOrderedRatios 13 = [2]`. -/
theorem frequencyOrderedRatios_thirteen : frequencyOrderedRatios 13 = [2] := by
  classical
  rw [frequencyOrderedRatios_def, distinctRatios_thirteen, Finset.sort_singleton]

/-! ### 4. Section 10: Linear Families and Ray Geometry -/

/-- Every $(L_m, n_m)$ lies on the ray $y = R_m \cdot x$. -/
theorem primeSucc_eq_ratioSeq_mul_largestPrimeFactor_real (m : ℕ) :
    (primeSucc m : ℝ) = (ratioSeq m : ℝ) * (largestPrimeFactor m : ℝ) := by
  exact_mod_cast (ratioSeq_mul_largestPrimeFactor m).symm

/-- Indices sharing the same ratio $r$ determine collinear points $(L_m, n_m)$
on the line $y = r \cdot x$. -/
theorem linear_family_collinear {m₁ m₂ r : ℕ}
    (h1 : ratioSeq m₁ = r) (h2 : ratioSeq m₂ = r) :
    primeSucc m₁ * largestPrimeFactor m₂ = primeSucc m₂ * largestPrimeFactor m₁ := by
  calc primeSucc m₁ * largestPrimeFactor m₂
      = (r * largestPrimeFactor m₁) * largestPrimeFactor m₂ := by
          rw [← h1, ratioSeq_mul_largestPrimeFactor]
    _ = (r * largestPrimeFactor m₂) * largestPrimeFactor m₁ := by ring
    _ = primeSucc m₂ * largestPrimeFactor m₁ := by
          rw [← h2, ratioSeq_mul_largestPrimeFactor]

/-- Under the A223881 filter $L_m > m$, $m < n_m / R_m$. -/
theorem index_lt_primeSucc_div_ratioSeq {m : ℕ} (hL : IsA223881 m) :
    (m : ℝ) < (primeSucc m : ℝ) / (ratioSeq m : ℝ) := by
  have hr_pos : (0 : ℝ) < ratioSeq m := by exact_mod_cast ratioSeq_pos m
  have hmul : (primeSucc m : ℝ) / (ratioSeq m : ℝ) = (largestPrimeFactor m : ℝ) := by
    rw [primeSucc_eq_ratioSeq_mul_largestPrimeFactor_real, mul_div_cancel_left₀ _ hr_pos.ne']
  rw [hmul]
  exact_mod_cast (isA223881_iff m).mp hL

/-- Exact equivalence for the A223881 filter: $L_m > m \iff m < n_m / R_m$. -/
theorem index_lt_primeSucc_div_ratioSeq_iff (m : ℕ) :
    IsA223881 m ↔ (m : ℝ) < (primeSucc m : ℝ) / (ratioSeq m : ℝ) := by
  have hr_pos : (0 : ℝ) < ratioSeq m := by exact_mod_cast ratioSeq_pos m
  have hmul : (primeSucc m : ℝ) / (ratioSeq m : ℝ) = (largestPrimeFactor m : ℝ) := by
    rw [primeSucc_eq_ratioSeq_mul_largestPrimeFactor_real, mul_div_cancel_left₀ _ hr_pos.ne']
  rw [hmul, isA223881_iff, Nat.cast_lt]

end Papers.arxiv_2605_08256
