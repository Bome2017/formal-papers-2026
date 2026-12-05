module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josué Alexander Ibarra, "A counterexample
   to a subadditivity conjecture of Cohen for Sophie Germain cyclic numbers", arXiv:2607.09793,
   https://arxiv.org/abs/2607.09793. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09793.CyclicNumbers

import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Counterexample to Cohen's Subadditivity Conjecture for Sophie Germain Cyclic Numbers

This module formalizes Cohen's subadditivity conjectures for cyclic numbers and Sophie Germain
cyclic numbers together with their disproofs, the worked window analysis on $(3928, 3959]$, and
the exact cumulative counts from Josué Alexander Ibarra, *"A counterexample to a subadditivity
conjecture of Cohen for Sophie Germain cyclic numbers"* (`arXiv:2607.09793`), in Lean with
standard axioms.

Let $C_\sigma(N)$ count the Sophie Germain cyclic integers in $[1, N]$. Cohen conjectured that
$C_\sigma(m + n) \le C_\sigma(m) + C_\sigma(n)$ for all integers $1 \le m \le n$ (Conjecture 66 of
Cohen, *J. Integer Seq.* **28** (2025), Article 25.4.7). At $m = 31$ and $n = 3928$, the half-open
window $(3928, 3959]$ of length $31$ contains eleven Sophie Germain cyclic integers, whereas
$[1, 31]$ contains ten, giving
$$C_\sigma(3959) = 697 > 696 = C_\sigma(31) + C_\sigma(3928)$$
within the range $m, n \le 10^6$. We also formalize the analogous counting function for ordinary
cyclic numbers and verify the failure of its subadditivity (Conjecture 65 of Cohen).

## Main declarations

* `Papers.«arxiv-2607.09793».CohenConjecture66`,
  `Papers.«arxiv-2607.09793».cohenConjecture66_iff`,
  `Papers.«arxiv-2607.09793».cohenConjecture66_iff_window`: Cohen's subadditivity conjecture
  $C_\sigma(m + n) \le C_\sigma(m) + C_\sigma(n)$ for $1 \le m \le n$ and its equivalent window
  density formulation.
* `Papers.«arxiv-2607.09793».cyclicNumberCount`,
  `Papers.«arxiv-2607.09793».CohenConjecture65`,
  `Papers.«arxiv-2607.09793».cohenConjecture65_iff`: the counting function of cyclic numbers in
  $[1, N]$ and Cohen's analogous subadditivity conjecture for cyclic numbers.
* `Papers.«arxiv-2607.09793».prime_3929`, `Papers.«arxiv-2607.09793».totient_3929`,
  `Papers.«arxiv-2607.09793».isCyclicNumber_3929`, `Papers.«arxiv-2607.09793».totient_7859`,
  `Papers.«arxiv-2607.09793».isCyclicNumber_7859`,
  `Papers.«arxiv-2607.09793».isSophieGermainCyclic_3929`: worked verification that $3929$ is
  Sophie Germain cyclic via $7859 = 29 \cdot 271$ and $\varphi(7859) = 7560$.
* `Papers.«arxiv-2607.09793».filter_isSophieGermainCyclic_Ioc_3928_3959`,
  `Papers.«arxiv-2607.09793».card_isSophieGermainCyclic_Ioc_3928_3959`,
  `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_3959_eq_add_eleven`,
  `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_add_lt_31_3928`: exact enumeration of the
  eleven Sophie Germain cyclic integers in $(3928, 3959]$ and the window proof that
  $C_\sigma(31) + C_\sigma(3928) < C_\sigma(31 + 3928)$ without evaluating $C_\sigma(3928)$.
* `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_598`,
  `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_3928`,
  `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_3959`,
  `Papers.«arxiv-2607.09793».sophieGermainCyclicCount_31_add_3928`: exact cumulative counts
  $C_\sigma(598) = 120$, $C_\sigma(3928) = 686$, $C_\sigma(3959) = 697$, and
  $C_\sigma(31) + C_\sigma(3928) = 696$.
* `Papers.«arxiv-2607.09793».counterexample_cohen_conjecture_66`,
  `Papers.«arxiv-2607.09793».not_cohenConjecture66`,
  `Papers.«arxiv-2607.09793».exists_counterexample_cohen_conjecture_66_le_ten_pow_six`,
  `Papers.«arxiv-2607.09793».not_cohenConjecture65`: full main counterexample theorem within
  $m, n \le 10^6$ and disproofs of both subadditivity conjectures.

## Source correspondence

* Section 1 (`arXiv:2607.09793`, lines 64–81): statement of Cohen's Conjecture 66 and Theorem 1
  (`\label{thm:main}`) at $(m, n) = (31, 3928)$ within $m, n \le 10^6$.
* Section 2 (`arXiv:2607.09793`, lines 85–112): window formulation of subadditivity, enumeration
  of the eleven Sophie Germain cyclic integers in $(3928, 3959]$, window proof of
  $C_\sigma(3959) > C_\sigma(31) + C_\sigma(3928)$, and worked illustration for $n = 3929$
  ($2 \cdot 3929 + 1 = 7859 = 29 \cdot 271$, $\varphi(7859) = 28 \cdot 270 = 7560$).
* Section 3 (`arXiv:2607.09793`, lines 116–131): cumulative evaluations $C_\sigma(598) = 120$,
  $C_\sigma(3928) = 686$, and $C_\sigma(3959) = 697$ checked directly in the Lean 4 kernel.
* Remark (`arXiv:2607.09793`, lines 133–140): Cohen's subadditivity conjecture for ordinary cyclic
  numbers (Conjecture 65) and its disproof.
-/

@[expose] public section

namespace Papers.arxiv_2607_09793

/-! ### Subadditivity conjectures for Sophie Germain cyclic and cyclic numbers -/

/-- Cohen's subadditivity conjecture for Sophie Germain cyclic numbers (Conjecture 66 of
J. E. Cohen, *Conjectures about primes and cyclic numbers*, J. Integer Seq. **28** (2025),
Article 25.4.7, `arXiv:2508.08335`): for all integers `1 ≤ m ≤ n`,
`C_σ(m + n) ≤ C_σ(m) + C_σ(n)`. -/
def CohenConjecture66 : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n →
    sophieGermainCyclicCount (m + n) ≤ sophieGermainCyclicCount m + sophieGermainCyclicCount n

/-- Definitional unfolding of `CohenConjecture66`. -/
theorem cohenConjecture66_def :
    CohenConjecture66 =
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n →
        sophieGermainCyclicCount (m + n) ≤
          sophieGermainCyclicCount m + sophieGermainCyclicCount n :=
  rfl

/-- Characterization of `CohenConjecture66` with explicit natural-number quantifiers. -/
@[simp, grind =]
theorem cohenConjecture66_iff :
    CohenConjecture66 ↔
      ∀ m n : ℕ, 1 ≤ m → m ≤ n →
        sophieGermainCyclicCount (m + n) ≤
          sophieGermainCyclicCount m + sophieGermainCyclicCount n :=
  ⟨fun h m n hm hmn ↦ h (m := m) (n := n) hm hmn, fun h m n hm hmn ↦ h m n hm hmn⟩

/-- Window density reformulation of `CohenConjecture66`: subadditivity
`C_σ(m + n) ≤ C_σ(m) + C_σ(n)` holds for all `1 ≤ m ≤ n` if and only if no half-open window
`(n, n + m]` of length `m` (with `1 ≤ m ≤ n`) contains more Sophie Germain cyclic integers than
the initial segment `[1, m]`. -/
theorem cohenConjecture66_iff_window :
    CohenConjecture66 ↔
      ∀ m n : ℕ, 1 ≤ m → m ≤ n →
        ((Finset.Ioc n (n + m)).filter IsSophieGermainCyclic).card ≤
          sophieGermainCyclicCount m := by
  rw [cohenConjecture66_iff]
  refine forall₂_congr fun m n ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [add_comm m n, sophieGermainCyclicCount_add_eq n m, add_comm (sophieGermainCyclicCount m)]
  exact Nat.add_le_add_iff_left

/-- Counting function of cyclic numbers (OEIS A003277) in the closed interval `[1, N]`. -/
def cyclicNumberCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter IsCyclicNumber).card

/-- Definitional unfolding of `cyclicNumberCount`. -/
theorem cyclicNumberCount_def (N : ℕ) :
    cyclicNumberCount N = ((Finset.Icc 1 N).filter IsCyclicNumber).card :=
  rfl

/-- Equivalence of `cyclicNumberCount N` with `Nat.count IsCyclicNumber (N + 1)`, since `0` is not
a cyclic number. -/
theorem cyclicNumberCount_eq_count (N : ℕ) :
    cyclicNumberCount N = Nat.count IsCyclicNumber (N + 1) := by
  rw [cyclicNumberCount_def, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hkN⟩, hcyc⟩ ↦ ⟨Nat.lt_succ_of_le hkN, hcyc⟩,
    fun ⟨hklt, hcyc⟩ ↦ ⟨⟨one_le_of_isCyclicNumber hcyc, Nat.le_of_lt_succ hklt⟩, hcyc⟩⟩

/-- Equivalence of `cyclicNumberCount N` with the `Set.ncard` of cyclic numbers in `[1, N]`. -/
theorem cyclicNumberCount_eq_ncard (N : ℕ) :
    cyclicNumberCount N = {k : ℕ | 1 ≤ k ∧ k ≤ N ∧ IsCyclicNumber k}.ncard := by
  rw [cyclicNumberCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, and_assoc]

/-- At `N = 0`, the interval `[1, 0]` is empty, so `cyclicNumberCount 0 = 0`. -/
@[simp]
theorem cyclicNumberCount_zero : cyclicNumberCount 0 = 0 := by
  decide

/-- The counting function `cyclicNumberCount` is monotone nondecreasing. -/
theorem cyclicNumberCount_mono : Monotone cyclicNumberCount := by
  intro A B hAB
  rw [cyclicNumberCount_eq_count, cyclicNumberCount_eq_count]
  exact Nat.count_monotone IsCyclicNumber (Nat.add_le_add_right hAB 1)

/-- Interval splitting identity for `cyclicNumberCount`: for `A ≤ B`, the count of cyclic numbers
in `[1, B]` equals the count in `[1, A]` plus the count in `(A, B]`. -/
theorem cyclicNumberCount_eq_add_card_Ioc {A B : ℕ} (hAB : A ≤ B) :
    cyclicNumberCount B =
      cyclicNumberCount A + ((Finset.Ioc A B).filter IsCyclicNumber).card := by
  rw [cyclicNumberCount_def, cyclicNumberCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hk1, hkB⟩, hcyc⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt k A with hkA | hAk
      · exact Or.inl ⟨⟨hk1, hkA⟩, hcyc⟩
      · exact Or.inr ⟨⟨hAk, hkB⟩, hcyc⟩
    · rcases h with ⟨⟨hk1, hkA⟩, hcyc⟩ | ⟨⟨hAk, hkB⟩, hcyc⟩
      · exact ⟨⟨hk1, hkA.trans hAB⟩, hcyc⟩
      · exact ⟨⟨(Nat.zero_le A).trans_lt hAk, hkB⟩, hcyc⟩
  · rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk₂
    exact not_lt_of_ge hk₁.1.2 hk₂.1.1

/-- Cohen's subadditivity conjecture for ordinary cyclic numbers (Conjecture 65 of J. E. Cohen,
*Conjectures about primes and cyclic numbers*, J. Integer Seq. **28** (2025), Article 25.4.7,
`arXiv:2508.08335`): for all integers `1 ≤ m ≤ n`,
`cyclicNumberCount (m + n) ≤ cyclicNumberCount m + cyclicNumberCount n`. -/
def CohenConjecture65 : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n →
    cyclicNumberCount (m + n) ≤ cyclicNumberCount m + cyclicNumberCount n

/-- Definitional unfolding of `CohenConjecture65`. -/
theorem cohenConjecture65_def :
    CohenConjecture65 =
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n →
        cyclicNumberCount (m + n) ≤ cyclicNumberCount m + cyclicNumberCount n :=
  rfl

/-- Characterization of `CohenConjecture65` with explicit natural-number quantifiers. -/
@[simp, grind =]
theorem cohenConjecture65_iff :
    CohenConjecture65 ↔
      ∀ m n : ℕ, 1 ≤ m → m ≤ n →
        cyclicNumberCount (m + n) ≤ cyclicNumberCount m + cyclicNumberCount n :=
  ⟨fun h m n hm hmn ↦ h (m := m) (n := n) hm hmn, fun h m n hm hmn ↦ h m n hm hmn⟩

/-! ### Worked illustration: `3929` is a Sophie Germain cyclic number -/

/-- The integer `3929` is prime. -/
theorem prime_3929 : Nat.Prime 3929 := by
  norm_num

/-- Euler's totient at the prime `3929` is `φ(3929) = 3928`. -/
theorem totient_3929 : Nat.totient 3929 = 3928 := by
  rw [Nat.totient_prime prime_3929]

/-- The integer `3929` is a cyclic number since `φ(3929) = 3928` and `gcd(3929, 3928) = 1`. -/
theorem isCyclicNumber_3929 : IsCyclicNumber 3929 := by
  rw [isCyclicNumber_iff, totient_3929]
  norm_num

/-- Since `7859 = 29 * 271` with distinct primes `29` and `271`, Euler's totient satisfies
`φ(7859) = 28 * 270 = 7560`. -/
theorem totient_7859 : Nat.totient 7859 = 7560 := by
  have hp29 : Nat.Prime 29 := by norm_num
  have hp271 : Nat.Prime 271 := by norm_num
  have hcop : Nat.Coprime 29 271 := by norm_num
  calc
    Nat.totient 7859 = Nat.totient (29 * 271) := by norm_num
    _ = Nat.totient 29 * Nat.totient 271 := Nat.totient_mul hcop
    _ = 28 * 270 := by rw [Nat.totient_prime hp29, Nat.totient_prime hp271]
    _ = 7560 := by norm_num

/-- The integer `7859 = 2 * 3929 + 1` is a cyclic number since `φ(7859) = 7560` and
`gcd(7859, 7560) = 1`. -/
theorem isCyclicNumber_7859 : IsCyclicNumber 7859 := by
  rw [isCyclicNumber_iff, totient_7859]
  norm_num

/-- The integer `3929` is Sophie Germain cyclic because both `3929` and `2 * 3929 + 1 = 7859` are
cyclic numbers. -/
theorem isSophieGermainCyclic_3929 : IsSophieGermainCyclic 3929 := by
  rw [isSophieGermainCyclic_iff]
  exact ⟨isCyclicNumber_3929, isCyclicNumber_7859⟩

/-! ### Kernel-friendly trial-division totient for finite window and chunk enumerations -/

/-- Accumulator state `(acc, d, n)` for structural-recursion computation of Euler's totient,
representing the invariant quantity `acc * φ(n)` while testing trial divisors starting at `d`. -/
private inductive TotState where
  | mk (acc d n : ℕ)

/-- Semantic value `acc * φ(n)` represented by a `TotState`. -/
private def totStateVal : TotState → ℕ
  | .mk acc _ n => acc * n.totient

/-- Termination measure for `TotState`, equal to `0` once `n ≤ 1` and `2 * n - d` otherwise. -/
private def totStateMeasure : TotState → ℕ
  | .mk _ d n => if n ≤ 1 then 0 else 2 * n - d

/-- Divisor-freeness invariant on `TotState`: `2 ≤ d` and `n` has no divisor in `[2, d)`. -/
private def TotStateValid : TotState → Prop
  | .mk _ d n => 2 ≤ d ∧ ∀ m, 2 ≤ m → m < d → ¬ m ∣ n

/-- Single trial-division step updating `(acc, d, n)` while preserving `acc * φ(n)`. -/
private def totientStep : TotState → TotState
  | .mk acc d n =>
    match Nat.ble n 1 with
    | true => .mk (acc * n) d 1
    | false =>
      match Nat.ble (d * d) n with
      | false => .mk (acc * (n - 1)) d 1
      | true =>
        match Nat.beq (n % d) 0 with
        | false => .mk acc (d + 1) n
        | true =>
          let q := n / d
          match Nat.beq (q % d) 0 with
          | true => .mk (acc * d) d q
          | false => .mk (acc * (d - 1)) d q

/-- One step of `totientStep` preserves `TotStateValid` and `totStateVal`, and decreases
`totStateMeasure` whenever `totStateMeasure > 0`. -/
private theorem totientStep_spec {s : TotState} (h : TotStateValid s) :
    TotStateValid (totientStep s) ∧
      totStateVal (totientStep s) = totStateVal s ∧
      totStateMeasure (totientStep s) ≤ totStateMeasure s - 1 := by
  rcases s with ⟨acc, d, n⟩
  obtain ⟨hd, hnodvd⟩ := h
  simp only [totientStep]
  cases hn1 : Nat.ble n 1 with
  | true =>
    have hn_le : n ≤ 1 := Nat.ble_eq.mp hn1
    refine ⟨⟨hd, fun m hm2 _ hm1 ↦ absurd (Nat.le_of_dvd zero_lt_one hm1) (by omega)⟩, ?_,
      Nat.zero_le _⟩
    rcases n with _ | _ | k
    · simp [totStateVal]
    · simp [totStateVal]
    · omega
  | false =>
    have hn2 : 2 ≤ n := Nat.lt_of_not_le (mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp hn1))
    have hdn : d ≤ n := by
      by_contra! hlt
      exact hnodvd n hn2 hlt dvd_rfl
    cases hdd : Nat.ble (d * d) n with
    | false =>
      have hdd_lt : n < d * d := Nat.lt_of_not_le (mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp hdd))
      have hn_prime : n.Prime := by
        rw [Nat.prime_def_le_sqrt]
        exact ⟨hn2, fun m hm2 hms ↦ hnodvd m hm2 (lt_of_le_of_lt hms (Nat.sqrt_lt.mpr hdd_lt))⟩
      refine ⟨⟨hd, fun m hm2 _ hm1 ↦ absurd (Nat.le_of_dvd zero_lt_one hm1) (by omega)⟩, ?_,
        Nat.zero_le _⟩
      simp [totStateVal, Nat.totient_prime hn_prime]
    | true =>
      have hd2 : d * d ≤ n := Nat.ble_eq.mp hdd
      cases hmod : Nat.beq (n % d) 0 with
      | false =>
        have hndvd : ¬ d ∣ n := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have := Bool.eq_false_iff.mp hmod
          simpa [Nat.beq_eq] using this
        refine ⟨⟨by omega, fun m hm2 hmd1 ↦ ?_⟩, rfl, ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hmd1) with hmd | rfl
          · exact hnodvd m hm2 hmd
          · exact hndvd
        · simp only [totStateMeasure, show ¬ n ≤ 1 by omega, ↓reduceIte]
          omega
      | true =>
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
        have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hd_prime : d.Prime := by
          rw [Nat.prime_def_lt']
          exact ⟨hd, fun m hm2 hmd hmd_dvd ↦ hnodvd m hm2 hmd (dvd_trans hmd_dvd hdvd)⟩
        have hdq : d ≤ n / d :=
          Nat.le_of_mul_le_mul_left (hn_eq.symm ▸ hd2) (by omega)
        have hq2 : 2 ≤ n / d := le_trans hd hdq
        have h2q : 2 * (n / d) ≤ n := (Nat.mul_le_mul_right (n / d) hd).trans (le_of_eq hn_eq)
        have hq_nodvd : ∀ m, 2 ≤ m → m < d → ¬ m ∣ n / d :=
          fun m hm2 hmd hmq ↦ hnodvd m hm2 hmd (hn_eq ▸ dvd_mul_of_dvd_right hmq d)
        cases hqmod : Nat.beq (n / d % d) 0 with
        | false =>
          have hqndvd : ¬ d ∣ n / d := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have := Bool.eq_false_iff.mp hqmod
            simpa [Nat.beq_eq] using this
          refine ⟨⟨hd, hq_nodvd⟩, ?_, ?_⟩
          · simp only [totStateVal]
            rw [mul_assoc, ← Nat.totient_mul_of_prime_of_not_dvd hd_prime hqndvd, hn_eq]
          · simp only [totStateMeasure, show ¬ n / d ≤ 1 by omega, show ¬ n ≤ 1 by omega,
              ↓reduceIte]
            omega
        | true =>
          have hqdvd : d ∣ n / d := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hqmod)
          refine ⟨⟨hd, hq_nodvd⟩, ?_, ?_⟩
          · simp only [totStateVal]
            rw [mul_assoc, ← Nat.totient_mul_of_dvd hqdvd, hn_eq]
          · simp only [totStateMeasure, show ¬ n / d ≤ 1 by omega, show ¬ n ≤ 1 by omega,
              ↓reduceIte]
            omega

/-- Executes up to `2 ^ k` iterations of `totientStep` with recursion depth `k`, exiting early once
`n ≤ 1`. -/
private def runSteps : ℕ → TotState → TotState
  | 0, s => totientStep s
  | k + 1, s =>
    match runSteps k s with
    | .mk acc d n =>
      match Nat.ble n 1 with
      | true => .mk (acc * n) d 1
      | false => runSteps k (.mk acc d n)

/-- Soundness and progress of `runSteps k`. -/
private theorem runSteps_spec :
    ∀ (k : ℕ) (s : TotState), TotStateValid s →
      TotStateValid (runSteps k s) ∧
        totStateVal (runSteps k s) = totStateVal s ∧
        totStateMeasure (runSteps k s) ≤ totStateMeasure s - 1
  | 0, s, h => totientStep_spec h
  | k + 1, s, h => by
    obtain ⟨h1_valid, h1_val, h1_meas⟩ := runSteps_spec k s h
    rcases h1 : runSteps k s with ⟨acc, d, n⟩
    rw [h1] at h1_valid h1_val h1_meas
    simp only [runSteps, h1]
    cases hn1 : Nat.ble n 1 with
    | false =>
      obtain ⟨h2_valid, h2_val, h2_meas⟩ := runSteps_spec k (.mk acc d n) h1_valid
      exact ⟨h2_valid, h2_val.trans h1_val, (h2_meas.trans (Nat.sub_le _ 1)).trans h1_meas⟩
    | true =>
      have hstep : (.mk (acc * n) d 1 : TotState) = totientStep (.mk acc d n) := by
        simp [totientStep, hn1]
      rw [hstep]
      obtain ⟨h2_valid, h2_val, h2_meas⟩ := totientStep_spec h1_valid
      exact ⟨h2_valid, h2_val.trans h1_val, (h2_meas.trans (Nat.sub_le _ 1)).trans h1_meas⟩

/-- Outer fuel loop advancing `16` trial-division steps (`runSteps 4`) per tick. -/
private def fastTotientLoop : ℕ → TotState → ℕ
  | 0, .mk acc _ n => acc * n
  | fuel + 1, .mk acc d n =>
    match Nat.ble n 1 with
    | true => acc * n
    | false => fastTotientLoop fuel (runSteps 4 (.mk acc d n))

/-- Terminal evaluation `acc * n = acc * φ(n)` when `n ≤ 1`. -/
private theorem acc_mul_eq_totStateVal_of_le_one {acc d n : ℕ} (hn : n ≤ 1) :
    acc * n = totStateVal (.mk acc d n) := by
  rcases n with _ | _ | k
  · simp [totStateVal]
  · simp [totStateVal]
  · omega

/-- Soundness of `fastTotientLoop` whenever `totStateMeasure s ≤ fuel`. -/
private theorem fastTotientLoop_eq :
    ∀ (fuel : ℕ) (s : TotState), TotStateValid s → totStateMeasure s ≤ fuel →
      fastTotientLoop fuel s = totStateVal s
  | 0, .mk acc d n, ⟨_, hnodvd⟩, hmeas => by
    have hn1 : n ≤ 1 := by
      by_contra! hn2
      have hdn : d ≤ n := by
        by_contra! hlt
        exact hnodvd n (by omega) hlt dvd_rfl
      simp only [totStateMeasure, show ¬ n ≤ 1 by omega, ↓reduceIte] at hmeas
      omega
    exact acc_mul_eq_totStateVal_of_le_one hn1
  | fuel + 1, .mk acc d n, hs, hmeas => by
    simp only [fastTotientLoop]
    cases hn1 : Nat.ble n 1 with
    | true => exact acc_mul_eq_totStateVal_of_le_one (Nat.ble_eq.mp hn1)
    | false =>
      have hn2 : 2 ≤ n := Nat.lt_of_not_le (mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp hn1))
      have hdn : d ≤ n := by
        by_contra! hlt
        exact hs.2 n hn2 hlt dvd_rfl
      have hpos : 0 < totStateMeasure (.mk acc d n) := by
        simp only [totStateMeasure, show ¬ n ≤ 1 by omega, ↓reduceIte]
        omega
      obtain ⟨h_valid, h_val, h_step⟩ := runSteps_spec 4 (.mk acc d n) hs
      rw [fastTotientLoop_eq fuel (runSteps 4 (.mk acc d n)) h_valid (by omega), h_val]

/-- Fast structural-recursion implementation of Euler's totient `φ(n)` for kernel evaluation. -/
private def fastTotient (n : ℕ) : ℕ :=
  fastTotientLoop (2 * n) (.mk 1 2 n)

/-- Agreement of `fastTotient` with `Nat.totient` on all natural numbers. -/
private theorem fastTotient_eq_totient (n : ℕ) : fastTotient n = n.totient := by
  have hvalid : TotStateValid (.mk 1 2 n) :=
    ⟨le_rfl, fun _ _ hlt ↦ absurd hlt (by omega)⟩
  have hmeas : totStateMeasure (.mk 1 2 n) ≤ 2 * n := by
    simp only [totStateMeasure]
    split_ifs <;> omega
  simpa [fastTotient, totStateVal] using fastTotientLoop_eq (2 * n) (.mk 1 2 n) hvalid hmeas

/-- Structural-recursion Euclidean algorithm helper for fast kernel evaluation without
`WellFounded.fix`. -/
private def fastGcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | fuel + 1, a, b =>
    match Nat.beq a 0 with
    | true => b
    | false => fastGcdAux fuel (b % a) a

/-- Fast structural-recursion implementation of `Nat.gcd`. -/
private def fastGcd (a b : ℕ) : ℕ :=
  fastGcdAux a a b

/-- Soundness of `fastGcdAux` whenever `a ≤ fuel`. -/
private theorem fastGcdAux_eq_gcd :
    ∀ (fuel a b : ℕ), a ≤ fuel → fastGcdAux fuel a b = a.gcd b
  | 0, a, b, ha => by
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    simp [fastGcdAux]
  | fuel + 1, a, b, ha => by
    simp only [fastGcdAux]
    cases ha0 : Nat.beq a 0 with
    | true =>
      obtain rfl : a = 0 := Nat.beq_eq.mp ha0
      simp
    | false =>
      have hane : a ≠ 0 := by
        have := Bool.eq_false_iff.mp ha0
        simpa [Nat.beq_eq] using this
      have hmod : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero hane)
      rw [fastGcdAux_eq_gcd fuel (b % a) a (by omega), ← Nat.gcd_rec a b]

/-- Agreement of `fastGcd` with `Nat.gcd` on all natural numbers. -/
private theorem fastGcd_eq_gcd (a b : ℕ) : fastGcd a b = a.gcd b :=
  fastGcdAux_eq_gcd a a b le_rfl

/-- Fast boolean test for cyclic numbers based on `fastGcd` and `fastTotient`. -/
private def fastIsCyclicNumber (n : ℕ) : Bool :=
  fastGcd n (fastTotient n) == 1

/-- Equivalence of `fastIsCyclicNumber` with `IsCyclicNumber`. -/
private theorem fastIsCyclicNumber_eq_true_iff (n : ℕ) :
    fastIsCyclicNumber n = true ↔ IsCyclicNumber n := by
  rw [fastIsCyclicNumber, beq_iff_eq, fastGcd_eq_gcd, fastTotient_eq_totient, isCyclicNumber_iff,
    Nat.coprime_iff_gcd_eq_one]

/-- Fast boolean test for Sophie Germain cyclic numbers based on `fastIsCyclicNumber`. -/
private def fastIsSophieGermainCyclic (n : ℕ) : Bool :=
  fastIsCyclicNumber n && fastIsCyclicNumber (2 * n + 1)

/-- Equivalence of `fastIsSophieGermainCyclic` with `IsSophieGermainCyclic`. -/
private theorem fastIsSophieGermainCyclic_eq_true_iff (n : ℕ) :
    fastIsSophieGermainCyclic n = true ↔ IsSophieGermainCyclic n := by
  rw [fastIsSophieGermainCyclic, Bool.and_eq_true, fastIsCyclicNumber_eq_true_iff,
    fastIsCyclicNumber_eq_true_iff, isSophieGermainCyclic_iff]

/-- Rewrites a `Finset.filter` by `IsCyclicNumber` into one by `fastIsCyclicNumber`. -/
private theorem filter_isCyclicNumber_eq (s : Finset ℕ) :
    s.filter IsCyclicNumber = s.filter (fun n ↦ fastIsCyclicNumber n = true) := by
  ext n
  simp only [Finset.mem_filter, fastIsCyclicNumber_eq_true_iff]

/-- Rewrites a `Finset.filter` by `IsSophieGermainCyclic` via `fastIsSophieGermainCyclic`. -/
private theorem filter_isSophieGermainCyclic_eq (s : Finset ℕ) :
    s.filter IsSophieGermainCyclic =
      s.filter (fun n ↦ fastIsSophieGermainCyclic n = true) := by
  ext n
  simp only [Finset.mem_filter, fastIsSophieGermainCyclic_eq_true_iff]

/-! ### Window enumeration on `(3928, 3959]` and disproof of `CohenConjecture66` -/

/-- The Sophie Germain cyclic integers in the half-open window `(3928, 3959]` are precisely
`{3929, 3931, 3935, 3941, 3943, 3945, 3947, 3949, 3953, 3957, 3959}`. -/
theorem filter_isSophieGermainCyclic_Ioc_3928_3959 :
    (Finset.Ioc 3928 3959).filter IsSophieGermainCyclic =
      {3929, 3931, 3935, 3941, 3943, 3945, 3947, 3949, 3953, 3957, 3959} := by
  rw [filter_isSophieGermainCyclic_eq]
  decide

/-- The length-`31` window `(3928, 3959]` contains `11` Sophie Germain cyclic integers. -/
theorem card_isSophieGermainCyclic_Ioc_3928_3959 :
    ((Finset.Ioc 3928 3959).filter IsSophieGermainCyclic).card = 11 := by
  rw [filter_isSophieGermainCyclic_Ioc_3928_3959]
  decide

/-- Window increment identity `C_σ(3959) = C_σ(3928) + 11` obtained by splitting `[1, 3959]` at
`3928`. -/
theorem sophieGermainCyclicCount_3959_eq_add_eleven :
    sophieGermainCyclicCount 3959 = sophieGermainCyclicCount 3928 + 11 := by
  have h := sophieGermainCyclicCount_eq_add_card_Ioc (A := 3928) (B := 3959) (by decide)
  rwa [card_isSophieGermainCyclic_Ioc_3928_3959] at h

/-- Failure of subadditivity of `C_σ` at `(m, n) = (31, 3928)`: proved directly from `C_σ(31) = 10`
and `C_σ(3959) = C_σ(3928) + 11` without evaluating the cumulative count `C_σ(3928)`. -/
theorem sophieGermainCyclicCount_add_lt_31_3928 :
    sophieGermainCyclicCount 31 + sophieGermainCyclicCount 3928 <
      sophieGermainCyclicCount (31 + 3928) := by
  have h31 : sophieGermainCyclicCount 31 = 10 := sophieGermainCyclicCount_thirtyOne
  have hwin : sophieGermainCyclicCount (31 + 3928) = sophieGermainCyclicCount 3928 + 11 :=
    sophieGermainCyclicCount_3959_eq_add_eleven
  omega

/-- Cohen's subadditivity conjecture for Sophie Germain cyclic numbers (`CohenConjecture66`) is
false. -/
theorem not_cohenConjecture66 : ¬ CohenConjecture66 := by
  intro h
  have hle := h (m := 31) (n := 3928) (by decide) (by decide)
  exact not_lt_of_ge hle sophieGermainCyclicCount_add_lt_31_3928

/-- There exist integers `m, n` with `1 ≤ m ≤ n` and `m, n ≤ 10 ^ 6` violating subadditivity of
`sophieGermainCyclicCount`. -/
theorem exists_counterexample_cohen_conjecture_66_le_ten_pow_six :
    ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ m ≤ 10 ^ 6 ∧ n ≤ 10 ^ 6 ∧
      sophieGermainCyclicCount m + sophieGermainCyclicCount n <
        sophieGermainCyclicCount (m + n) :=
  ⟨31, 3928, by decide, by decide, by decide, by decide, sophieGermainCyclicCount_add_lt_31_3928⟩

/-! ### Exact cumulative counts and full counterexample theorem -/

/-- Advances a cumulative evaluation `C_σ(A) = k` across a half-open chunk `(A, B]` using
`fastIsSophieGermainCyclic`. -/
private theorem sophieGermainCyclicCount_step {A k : ℕ} (B m : ℕ)
    (hA : sophieGermainCyclicCount A = k) (hAB : A ≤ B)
    (hm : k + ((Finset.Ioc A B).filter fun n ↦ fastIsSophieGermainCyclic n = true).card = m) :
    sophieGermainCyclicCount B = m := by
  rw [sophieGermainCyclicCount_eq_add_card_Ioc hAB, hA, filter_isSophieGermainCyclic_eq, hm]

/-- Exact evaluation `C_σ(598) = 120`, matching Cohen's tabulated value. -/
theorem sophieGermainCyclicCount_598 : sophieGermainCyclicCount 598 = 120 :=
  have h200 := sophieGermainCyclicCount_step 200 45 sophieGermainCyclicCount_zero
    (by decide) (by decide)
  have h400 := sophieGermainCyclicCount_step 400 85 h200 (by decide) (by decide)
  sophieGermainCyclicCount_step 598 120 h400 (by decide) (by decide)

/-- Intermediate cumulative count `C_σ(1800) = 332`. -/
private theorem sophieGermainCyclicCount_1800 : sophieGermainCyclicCount 1800 = 332 :=
  have h600 := sophieGermainCyclicCount_step 600 121 sophieGermainCyclicCount_598
    (by decide) (by decide)
  have h800 := sophieGermainCyclicCount_step 800 159 h600 (by decide) (by decide)
  have h1000 := sophieGermainCyclicCount_step 1000 190 h800 (by decide) (by decide)
  have h1200 := sophieGermainCyclicCount_step 1200 224 h1000 (by decide) (by decide)
  have h1400 := sophieGermainCyclicCount_step 1400 263 h1200 (by decide) (by decide)
  have h1600 := sophieGermainCyclicCount_step 1600 295 h1400 (by decide) (by decide)
  sophieGermainCyclicCount_step 1800 332 h1600 (by decide) (by decide)

/-- Intermediate cumulative count `C_σ(2800) = 497`. -/
private theorem sophieGermainCyclicCount_2800 : sophieGermainCyclicCount 2800 = 497 :=
  have h2000 := sophieGermainCyclicCount_step 2000 364 sophieGermainCyclicCount_1800
    (by decide) (by decide)
  have h2200 := sophieGermainCyclicCount_step 2200 395 h2000 (by decide) (by decide)
  have h2400 := sophieGermainCyclicCount_step 2400 431 h2200 (by decide) (by decide)
  have h2600 := sophieGermainCyclicCount_step 2600 467 h2400 (by decide) (by decide)
  sophieGermainCyclicCount_step 2800 497 h2600 (by decide) (by decide)

/-- Intermediate cumulative count `C_σ(3600) = 632`. -/
private theorem sophieGermainCyclicCount_3600 : sophieGermainCyclicCount 3600 = 632 :=
  have h3000 := sophieGermainCyclicCount_step 3000 533 sophieGermainCyclicCount_2800
    (by decide) (by decide)
  have h3200 := sophieGermainCyclicCount_step 3200 564 h3000 (by decide) (by decide)
  have h3400 := sophieGermainCyclicCount_step 3400 596 h3200 (by decide) (by decide)
  sophieGermainCyclicCount_step 3600 632 h3400 (by decide) (by decide)

/-- Exact cumulative count `C_σ(3928) = 686` of Sophie Germain cyclic integers in `[1, 3928]`. -/
theorem sophieGermainCyclicCount_3928 : sophieGermainCyclicCount 3928 = 686 :=
  have h3800 := sophieGermainCyclicCount_step 3800 664 sophieGermainCyclicCount_3600
    (by decide) (by decide)
  sophieGermainCyclicCount_step 3928 686 h3800 (by decide) (by decide)

/-- Exact cumulative count `C_σ(3959) = 697` of Sophie Germain cyclic integers in `[1, 3959]`. -/
theorem sophieGermainCyclicCount_3959 : sophieGermainCyclicCount 3959 = 697 := by
  rw [sophieGermainCyclicCount_3959_eq_add_eleven, sophieGermainCyclicCount_3928]

/-- Sum of initial counts `C_σ(31) + C_σ(3928) = 696`. -/
theorem sophieGermainCyclicCount_31_add_3928 :
    sophieGermainCyclicCount 31 + sophieGermainCyclicCount 3928 = 696 := by
  rw [sophieGermainCyclicCount_thirtyOne, sophieGermainCyclicCount_3928]

/-- Main counterexample at `m = 31` and `n = 3928`: `C_σ(3959) = 697 > 696 = C_σ(31) + C_σ(3928)`
with `1 ≤ 31 ≤ 3928` and both `31, 3928 ≤ 10 ^ 6`. -/
theorem counterexample_cohen_conjecture_66 :
    sophieGermainCyclicCount 3959 = 697 ∧
      sophieGermainCyclicCount 31 + sophieGermainCyclicCount 3928 = 696 ∧
      sophieGermainCyclicCount 31 + sophieGermainCyclicCount 3928 <
        sophieGermainCyclicCount (31 + 3928) ∧
      1 ≤ 31 ∧ 31 ≤ 3928 ∧ 31 ≤ 10 ^ 6 ∧ 3928 ≤ 10 ^ 6 :=
  ⟨sophieGermainCyclicCount_3959, sophieGermainCyclicCount_31_add_3928,
    sophieGermainCyclicCount_add_lt_31_3928, by decide, by decide, by decide, by decide⟩

/-! ### Disproof of Cohen's subadditivity conjecture for ordinary cyclic numbers -/

/-- Evaluates `cyclicNumberCount N` via `fastIsCyclicNumber`. -/
private theorem cyclicNumberCount_eval (N c : ℕ)
    (hc : ((Finset.Icc 1 N).filter fun n ↦ fastIsCyclicNumber n = true).card = c) :
    cyclicNumberCount N = c := by
  rw [cyclicNumberCount_def, filter_isCyclicNumber_eq, hc]

/-- There are `21` cyclic numbers in `[1, 57]`. -/
theorem cyclicNumberCount_57 : cyclicNumberCount 57 = 21 :=
  cyclicNumberCount_eval 57 21 (by decide)

/-- There are `21` cyclic numbers in `[1, 58]`. -/
theorem cyclicNumberCount_58 : cyclicNumberCount 58 = 21 :=
  cyclicNumberCount_eval 58 21 (by decide)

/-- There are `43` cyclic numbers in `[1, 115]`. -/
theorem cyclicNumberCount_115 : cyclicNumberCount 115 = 43 :=
  cyclicNumberCount_eval 115 43 (by decide)

/-- Failure of subadditivity of `cyclicNumberCount` at `(m, n) = (57, 58)`:
`cyclicNumberCount 57 + cyclicNumberCount 58 = 42 < 43 = cyclicNumberCount (57 + 58)`. -/
theorem cyclicNumberCount_add_lt_57_58 :
    cyclicNumberCount 57 + cyclicNumberCount 58 < cyclicNumberCount (57 + 58) := by
  have h57 := cyclicNumberCount_57
  have h58 := cyclicNumberCount_58
  have h115 : cyclicNumberCount (57 + 58) = 43 := cyclicNumberCount_115
  omega

/-- Cohen's subadditivity conjecture for ordinary cyclic numbers (`CohenConjecture65`) is false. -/
theorem not_cohenConjecture65 : ¬ CohenConjecture65 := by
  intro h
  have hle := h (m := 57) (n := 58) (by decide) (by decide)
  exact not_lt_of_ge hle cyclicNumberCount_add_lt_57_58

end Papers.arxiv_2607_09793
