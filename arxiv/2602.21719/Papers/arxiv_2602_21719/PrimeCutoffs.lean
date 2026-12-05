module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FinitePrimeCert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Exact Prime-Cutoff Counts

This module formalizes the exact prime-cutoff counts of Section 6, Remark 2 of Jouni J. Takalo,
*Prime-Weighted Interference Patterns Inspired by the Euler Product* (`arXiv:2602.21719`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.primeCounting_hundred`: exact prime count `Nat.primeCounting 100 = 25`.
* `Papers.arxiv_2602_21719.card_primesLE_hundred`: cardinality `(Nat.primesLE 100).card = 25`.
* `Papers.arxiv_2602_21719.primeCounting_million`: exact prime count
  `Nat.primeCounting (10 ^ 6) = 78498`.
* `Papers.arxiv_2602_21719.card_primesLE_million`: cardinality
  `(Nat.primesLE (10 ^ 6)).card = 78498`.

## Source correspondence

* Section 6, Remark 2 (`primeCounting_hundred`, `card_primesLE_hundred`, `primeCounting_million`,
  `card_primesLE_million`): `Manuscript_1.tex`, lines 192–196.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21719

section PrimeCutoffs

private lemma prime_dvd_list_prod_lt {p bound : ℕ} {L : List ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ L.prod) (hL : ∀ q ∈ L, 0 < q ∧ q < bound) :
    p < bound := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by have := hp.two_le; omega)
  | cons a as ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpas
    · have ha := hL a (by simp); exact lt_of_le_of_lt (Nat.le_of_dvd ha.1 hpa) ha.2
    · exact ih hpas (fun q hq ↦ hL q (List.mem_cons_of_mem a hq))

private lemma prime_iff_gcd_eq_one_of_primorial {P bound n : ℕ}
    (hbound : 2 ≤ bound) (hprod : ∀ p, Nat.Prime p → p ∣ P → p < bound)
    (hcov : ∀ m, 2 ≤ m → m < bound → 1 < Nat.gcd m P) (hlo : bound ≤ n)
    (hhi : n < bound * bound) : Nat.Prime n ↔ Nat.gcd n P = 1 := by
  constructor
  · intro hn; by_contra hne
    rcases hn.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left n P) with h1 | hself
    · exact hne h1
    · have := hprod n hn (hself ▸ Nat.gcd_dvd_right n P); omega
  · intro hg; by_contra hnp
    set d := n.minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hd_sq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hgd : 1 < Nat.gcd d P := hcov d hd_prime.two_le (by nlinarith)
    have hgg : Nat.gcd d P ∣ Nat.gcd n P := Nat.gcd_dvd_gcd_of_dvd_left P (Nat.minFac_dvd n)
    rw [hg] at hgg; have := Nat.le_of_dvd (by omega) hgg; omega

private def checkAll2 (pred : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => pred a
  | d + 1, a => checkAll2 pred d a && checkAll2 pred d (a + 2 ^ d)

private lemma checkAll2_sound (pred : ℕ → Bool) :
    ∀ d a, checkAll2 pred d a = true → ∀ m, a ≤ m → m < a + 2 ^ d → pred m = true := by
  intro d; induction d with
  | zero => intro a h m h1 h2; unfold checkAll2 at h; rw [show m = a by omega]; exact h
  | succ d ih =>
    intro a h m h1 h2; unfold checkAll2 at h; rw [Bool.and_eq_true] at h
    by_cases hmid : m < a + 2 ^ d
    · exact ih a h.1 m h1 hmid
    · exact ih (a + 2 ^ d) h.2 m (by omega) (by rw [pow_succ'] at h2; omega)

private def cntPred2 (pred : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => if pred a then 1 else 0
  | d + 1, a => cntPred2 pred d a + cntPred2 pred d (a + 2 ^ d)

private lemma cntPred2_eq_card (pred : ℕ → Bool) : ∀ d a,
    cntPred2 pred d a = ((Finset.Ico a (a + 2 ^ d)).filter (fun m ↦ pred m = true)).card := by
  intro d; induction d with
  | zero =>
    intro a; unfold cntPred2; simp only [pow_zero, Nat.Ico_succ_singleton]
    cases hp : pred a <;> simp [Finset.filter_singleton, hp]
  | succ d ih =>
    intro a
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2s : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    unfold cntPred2
    rw [ih a, ih (a + 2 ^ d), h2s, show a + (2 ^ d + 2 ^ d) = a + 2 ^ d + 2 ^ d by omega]
    have hsplit := (Finset.Ico_union_Ico_eq_Ico (a := a) (b := a + 2 ^ d)
      (c := a + 2 ^ d + 2 ^ d) (by omega) (by omega)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive a (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma list_all_pos_lt {L : List ℕ} {bound : ℕ}
    (h : L.all (fun q ↦ Nat.blt 0 q && Nat.blt q bound) = true) :
    ∀ q ∈ L, 0 < q ∧ q < bound := fun q hq ↦ by
  have h1 := List.all_eq_true.mp h q hq
  rwa [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h1

private lemma count_add_Ico {lo hi : ℕ} (hle : lo ≤ hi) :
    Nat.count Nat.Prime hi =
      Nat.count Nat.Prime lo + ((Finset.Ico lo hi).filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsplit : Finset.range hi = Finset.range lo ∪ Finset.Ico lo hi := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range lo) (Finset.Ico lo hi) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private def isPrime100 (n : ℕ) : Bool :=
  Nat.blt n 101 &&
    (if Nat.blt n 11 then (Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5 || Nat.beq n 7)
    else Nat.beq (Nat.gcd n 210) 1)

private lemma count101_cert : cntPred2 isPrime100 7 0 = 25 := rfl

/-- Exact prime count at cutoff `P = 100`: `Nat.primeCounting 100 = 25`. -/
theorem primeCounting_hundred : Nat.primeCounting 100 = 25 := by
  change Nat.count Nat.Prime 101 = 25
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hiff : ∀ n < 101, isPrime100 n = true ↔ Nat.Prime n := by
    intro n hn101
    unfold isPrime100; rw [Bool.and_eq_true, Nat.blt_eq]; simp only [hn101, true_and]
    by_cases hn11 : n < 11
    · simp only [Nat.blt_eq.mpr hn11, ↓reduceIte]; interval_cases n <;> decide
    · have hblt : Nat.blt n 11 = false := by
        cases h : Nat.blt n 11 <;> [rfl; exact absurd (Nat.blt_eq.mp h) (by omega)]
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq]
      refine (prime_iff_gcd_eq_one_of_primorial (P := 210) (bound := 11) (by omega) ?_ ?_
        (by omega) (by omega)).symm
      · intro p hp hdvd
        have h210 : ([2, 3, 5, 7] : List ℕ).prod = 210 := rfl
        rw [← h210] at hdvd; exact prime_dvd_list_prod_lt hp hdvd (by decide)
      · intro m hm2 hmlt
        have hcov : ∀ k ∈ Finset.Ico 2 11, 1 < Nat.gcd k 210 := by decide
        exact hcov m (Finset.mem_Ico.mpr ⟨hm2, hmlt⟩)
  have htree := cntPred2_eq_card isPrime100 7 0
  rw [count101_cert] at htree
  have hfil : Finset.filter Nat.Prime (Finset.Ico 0 101) =
      Finset.filter (fun m ↦ isPrime100 m = true) (Finset.Ico 0 (0 + 2 ^ 7)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hp⟩; exact ⟨⟨hm.1, by omega⟩, (hiff m hm.2).mpr hp⟩
    · rintro ⟨hm, hq⟩
      have hm101 : m < 101 := by
        have hq' := hq; unfold isPrime100 at hq'
        rw [Bool.and_eq_true, Nat.blt_eq] at hq'; exact hq'.1
      exact ⟨⟨hm.1, hm101⟩, (hiff m hm101).mp hq⟩
  rw [hfil, ← htree]

/-- Cardinality of `Nat.primesLE 100` equals `25`. -/
theorem card_primesLE_hundred : (Nat.primesLE 100).card = 25 := by simp [primeCounting_hundred]

private def primes11to43 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
private def primes47to109 : List ℕ :=
  [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
private def primes113to293 : List ℕ :=
  [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
private def primes307to607 : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]
private def primes613to997 : List ℕ :=
  [613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
   839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
   967, 971, 977, 983, 991, 997]

private def primG0 : ℕ := 62298863484143
private def primG1 : ℕ := 21381953681344611984282084241
private def primG2 : ℕ :=
  730612823298591300517 * 10 ^ 55 + 2912157274962235758203427571390809000173717827118507427
private def primG3 : ℕ :=
  (56392674806524541091 * 10 ^ 55 +
    5908686133647571260131655257602707177647523200440021646) * 10 ^ 55 +
    8593810979462565754115195167778778779062617567404491017
private def primG4 : ℕ :=
  ((1 * 10 ^ 55 +
    6997505869106925041272732635843981694748274692538120805) * 10 ^ 55 +
    8859077415962955429712071220688533219423935909685112251) * 10 ^ 55 +
    701695238198320787921648670738543372661799937117402263
private def prim997All : ℕ := 210 * primG0 * primG1 * primG2 * primG3 * primG4

private lemma primG0_prod_eq : primes11to43.prod = primG0 := rfl
private lemma primG1_prod_eq : primes47to109.prod = primG1 := rfl
private lemma primG2_prod_eq : primes113to293.prod = primG2 := rfl
private lemma primG3_prod_eq : primes307to607.prod = primG3 := rfl
private lemma primG4_prod_eq : primes613to997.prod = primG4 := rfl

private lemma primG0_lt : primes11to43.all (fun q ↦ Nat.blt 0 q && Nat.blt q 1009) = true := rfl
private lemma primG1_lt : primes47to109.all (fun q ↦ Nat.blt 0 q && Nat.blt q 1009) = true := rfl
private lemma primG2_lt : primes113to293.all (fun q ↦ Nat.blt 0 q && Nat.blt q 1009) = true := rfl
private lemma primG3_lt : primes307to607.all (fun q ↦ Nat.blt 0 q && Nat.blt q 1009) = true := rfl
private lemma primG4_lt : primes613to997.all (fun q ↦ Nat.blt 0 q && Nat.blt q 1009) = true := rfl

private def covPred997 (m : ℕ) : Bool :=
  !Nat.blt m 1009 ||
    Nat.blt 1 (Nat.gcd m 210) || Nat.blt 1 (Nat.gcd m primG0) || Nat.blt 1 (Nat.gcd m primG1) ||
    Nat.blt 1 (Nat.gcd m primG2) || Nat.blt 1 (Nat.gcd m primG3) || Nat.blt 1 (Nat.gcd m primG4)

private lemma prim997_cov_cert : checkAll2 covPred997 10 2 = true := rfl

private lemma gcd_prim997All_gt_one_of_cov {m : ℕ} (hm : 0 < m) (hmlt : m < 1009)
    (hc : covPred997 m = true) : 1 < Nat.gcd m prim997All := by
  have hdvd : ∀ a : ℕ, a ∣ prim997All → 1 < Nat.gcd m a → 1 < Nat.gcd m prim997All := fun a ha hlt ↦
    lt_of_lt_of_le hlt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left prim997All hm)
      (Nat.gcd_dvd_gcd_of_dvd_right m ha))
  unfold covPred997 at hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
  rcases hc with (((((hm1009 | h210) | h0) | h1) | h2) | h3) | h4
  · exact absurd (Nat.blt_eq.mpr hmlt) (by rw [hm1009]; decide)
  · exact hdvd 210 (by unfold prim997All; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 210 _) _) _) _) _) h210
  · exact hdvd primG0 (by unfold prim997All; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left primG0 210) _) _) _) _) h0
  · exact hdvd primG1 (by unfold prim997All; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left primG1 _) _) _) _) h1
  · exact hdvd primG2 (by unfold prim997All; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left primG2 _) _) _) h2
  · exact hdvd primG3 (by unfold prim997All; exact dvd_mul_of_dvd_left (dvd_mul_left primG3 _) _) h3
  · exact hdvd primG4 (by unfold prim997All; exact dvd_mul_left primG4 _) h4

private lemma prime_iff_gcd_prim997All {n : ℕ} (hlo : 1009 ≤ n) (hhi : n < 1018081) :
    Nat.Prime n ↔ Nat.gcd n prim997All = 1 := by
  refine prime_iff_gcd_eq_one_of_primorial (bound := 1009) (by omega) ?_ ?_ hlo hhi
  · intro p hp hdvd; unfold prim997All at hdvd
    rcases hp.dvd_mul.mp hdvd with h0123 | h4
    · rcases hp.dvd_mul.mp h0123 with h012 | h3
      · rcases hp.dvd_mul.mp h012 with h01 | h2
        · rcases hp.dvd_mul.mp h01 with h210 | h1
          · rcases hp.dvd_mul.mp h210 with h210' | h0
            · have h210_eq : ([2, 3, 5, 7] : List ℕ).prod = 210 := rfl
              rw [← h210_eq] at h210'; exact prime_dvd_list_prod_lt hp h210' (by decide)
            · rw [← primG0_prod_eq] at h0
              exact prime_dvd_list_prod_lt hp h0 (list_all_pos_lt primG0_lt)
          · rw [← primG1_prod_eq] at h1
            exact prime_dvd_list_prod_lt hp h1 (list_all_pos_lt primG1_lt)
        · rw [← primG2_prod_eq] at h2
          exact prime_dvd_list_prod_lt hp h2 (list_all_pos_lt primG2_lt)
      · rw [← primG3_prod_eq] at h3
        exact prime_dvd_list_prod_lt hp h3 (list_all_pos_lt primG3_lt)
    · rw [← primG4_prod_eq] at h4
      exact prime_dvd_list_prod_lt hp h4 (list_all_pos_lt primG4_lt)
  · intro m hm2 hmlt
    exact gcd_prim997All_gt_one_of_cov (by omega) hmlt
      (checkAll2_sound covPred997 10 2 prim997_cov_cert m hm2 (by omega))

private def isPrimeQ997 (n : ℕ) : Bool :=
  Nat.beq (Nat.gcd n primG0) 1 && Nat.beq (Nat.gcd n primG1) 1 &&
    Nat.beq (Nat.gcd n primG2) 1 && Nat.beq (Nat.gcd n primG3) 1 &&
    Nat.beq (Nat.gcd n primG4) 1

private def isPrimeQ997Full (n : ℕ) : Bool := Nat.beq (Nat.gcd n 210) 1 && isPrimeQ997 n

private lemma isPrimeQ997_iff {n : ℕ} :
    isPrimeQ997 n = true ↔ Nat.gcd n (primG0 * primG1 * primG2 * primG3 * primG4) = 1 := by
  unfold isPrimeQ997; simp only [Bool.and_eq_true, Nat.beq_eq]
  change _ ↔ Nat.Coprime n (primG0 * primG1 * primG2 * primG3 * primG4)
  simp only [Nat.coprime_mul_iff_right, Nat.Coprime, and_assoc]

private lemma isPrimeQ997Full_iff {n : ℕ} :
    isPrimeQ997Full n = true ↔ Nat.gcd n prim997All = 1 := by
  unfold isPrimeQ997Full; rw [Bool.and_eq_true, Nat.beq_eq, isPrimeQ997_iff]
  change (Nat.Coprime n 210 ∧ Nat.Coprime n (primG0 * primG1 * primG2 * primG3 * primG4)) ↔
    Nat.Coprime n (210 * primG0 * primG1 * primG2 * primG3 * primG4)
  simp only [Nat.coprime_mul_iff_right, and_assoc]

private def residues210Lo : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
private def residues210Hi : List ℕ :=
  [107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157,
   163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]
private def residues210 : List ℕ := residues210Lo ++ residues210Hi
private lemma res210_nodup : residues210.Nodup := by decide
private lemma res210_props_cert :
    residues210.all (fun r ↦ Nat.blt r 210 && Nat.beq (Nat.gcd r 210) 1) = true := rfl
private lemma res210_cov_cert :
    checkAll2 (fun r ↦ !Nat.blt r 210 || !Nat.beq (Nat.gcd r 210) 1 || residues210.elem r) 8 0 =
      true := rfl

private lemma mem_residues210_iff {r : ℕ} : r ∈ residues210 ↔ r < 210 ∧ Nat.gcd r 210 = 1 := by
  constructor
  · intro hr
    have h := List.all_eq_true.mp res210_props_cert r hr
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h; exact h
  · rintro ⟨hlt, hg⟩
    have hc := checkAll2_sound _ 8 0 res210_cov_cert r (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq.mpr hlt, Nat.beq_eq.mpr hg] at hc
    rcases hc with (hfalse | hfalse) | he
    · exact absurd hfalse (by decide)
    · exact absurd hfalse (by decide)
    · simpa using he

private def cntResList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, base => cntResList rs base + (if isPrimeQ997 (r + base) then 1 else 0)

private def cntBlock (b : ℕ) : ℕ :=
  cntResList residues210Lo (210 * b) + cntResList residues210Hi (210 * b)

private def cntTree : ℕ → ℕ → ℕ
  | 0, b => cntBlock b
  | k + 1, b => cntTree k b + cntTree k (b + 2 ^ k)

private lemma cntResList_eq_card (L : List ℕ) (base : ℕ) (hnd : L.Nodup) :
    cntResList L base = (L.toFinset.filter (fun r ↦ isPrimeQ997 (r + base) = true)).card := by
  induction L with
  | nil => simp [cntResList]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd; unfold cntResList
    rw [ih hnd.2, List.toFinset_cons, Finset.filter_insert]
    have hnotmem : a ∉ as.toFinset.filter (fun r ↦ isPrimeQ997 (r + base) = true) := by simp [hnd.1]
    cases isPrimeQ997 (a + base) <;> simp [Finset.card_insert_of_notMem hnotmem]

private lemma cntBlock_eq_card {b : ℕ} (hlo : 5 ≤ b) (hhi : 210 * (b + 1) ≤ 1018081) :
    cntBlock b = ((Finset.Ico (210 * b) (210 * (b + 1))).filter Nat.Prime).card := by
  have hnd_app : (residues210Lo ++ residues210Hi).Nodup := res210_nodup
  rw [List.nodup_append] at hnd_app
  have hdisj : Disjoint residues210Lo.toFinset residues210Hi.toFinset := by
    rw [Finset.disjoint_left]; intro x hxLo hxHi
    exact hnd_app.2.2 x (List.mem_toFinset.mp hxLo) x (List.mem_toFinset.mp hxHi) rfl
  unfold cntBlock
  rw [cntResList_eq_card _ _ hnd_app.1, cntResList_eq_card _ _ hnd_app.2.1,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    ← Finset.filter_union, ← List.toFinset_append]
  change (residues210.toFinset.filter (fun r ↦ isPrimeQ997 (r + 210 * b) = true)).card = _
  refine Finset.card_bij (fun r _ ↦ r + 210 * b) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_Ico] at hr ⊢
    rcases mem_residues210_iff.mp hr.1 with ⟨hrlt, hrg⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [prime_iff_gcd_prim997All (by omega) (by omega), ← isPrimeQ997Full_iff, isPrimeQ997Full,
      Bool.and_eq_true, Nat.beq_eq]
    exact ⟨by rw [Nat.gcd_add_mul_left_left]; exact hrg, hr.2⟩
  · intro r₁ _ r₂ _ heq; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨m - 210 * b, ?_, by omega⟩
    simp only [Finset.mem_filter, List.mem_toFinset]
    have hmp := isPrimeQ997Full_iff.mpr ((prime_iff_gcd_prim997All (by omega) (by omega)).mp hm.2)
    unfold isPrimeQ997Full at hmp; rw [Bool.and_eq_true, Nat.beq_eq] at hmp
    have hr_add : m - 210 * b + 210 * b = m := by omega
    exact ⟨mem_residues210_iff.mpr ⟨by omega, by
      have h210 := hmp.1; rw [← hr_add, Nat.gcd_add_mul_left_left] at h210; exact h210⟩,
      by rw [hr_add]; exact hmp.2⟩

private lemma cntTree_eq_card : ∀ k b, 5 ≤ b → 210 * (b + 2 ^ k) ≤ 1018081 →
    cntTree k b = ((Finset.Ico (210 * b) (210 * (b + 2 ^ k))).filter Nat.Prime).card := by
  intro k; induction k with
  | zero => intro b hlo hhi; simpa [cntTree] using cntBlock_eq_card hlo hhi
  | succ k ih =>
    intro b hlo hhi
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2s : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; omega
    rw [h2s] at hhi ⊢; unfold cntTree
    have hhi1 : 210 * (b + 2 ^ k) ≤ 1018081 := by omega
    have hhi2 : 210 * (b + 2 ^ k + 2 ^ k) ≤ 1018081 := by omega
    rw [ih b hlo hhi1, ih (b + 2 ^ k) (by omega) hhi2,
      show b + (2 ^ k + 2 ^ k) = b + 2 ^ k + 2 ^ k by omega]
    have hsplit := (Finset.Ico_union_Ico_eq_Ico (a := 210 * b) (b := 210 * (b + 2 ^ k))
      (c := 210 * (b + 2 ^ k + 2 ^ k)) (by omega) (by omega)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive
      (210 * b) (210 * (b + 2 ^ k)) (210 * (b + 2 ^ k + 2 ^ k))
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma ico_prime_count_of_cntPred2 {lo hi ans : ℕ} (hlo : 1009 ≤ lo) (hhi : hi ≤ 1018081)
    (hdiff : hi ≤ lo + 2 ^ 8)
    (hcert : cntPred2 (fun m ↦ Nat.blt m hi && isPrimeQ997Full m) 8 lo = ans) :
    ((Finset.Ico lo hi).filter Nat.Prime).card = ans := by
  have htree := cntPred2_eq_card (fun m ↦ Nat.blt m hi && isPrimeQ997Full m) 8 lo
  rw [hcert] at htree
  have hfil : Finset.filter Nat.Prime (Finset.Ico lo hi) =
      Finset.filter (fun m ↦ (Nat.blt m hi && isPrimeQ997Full m) = true)
        (Finset.Ico lo (lo + 2 ^ 8)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, Nat.blt_eq]
    constructor
    · rintro ⟨hm, hp⟩
      exact ⟨⟨hm.1, by omega⟩, hm.2,
        isPrimeQ997Full_iff.mpr ((prime_iff_gcd_prim997All (by omega) (by omega)).mp hp)⟩
    · rintro ⟨hm, hlt, hq⟩
      exact ⟨⟨hm.1, hlt⟩,
        (prime_iff_gcd_prim997All (by omega) (by omega)).mpr (isPrimeQ997Full_iff.mp hq)⟩
  rw [hfil, ← htree]

private lemma ico_cntTree {lo hi k b ans : ℕ}
    (hlo_eq : lo = 210 * b) (hhi_eq : hi = 210 * (b + 2 ^ k))
    (hlo : 5 ≤ b) (hhi : 210 * (b + 2 ^ k) ≤ 1018081) (hc : cntTree k b = ans) :
    ((Finset.Ico lo hi).filter Nat.Prime).card = ans := by
  subst hlo_eq hhi_eq; exact hc ▸ (cntTree_eq_card k b hlo hhi).symm

private lemma head_count_cert :
    cntPred2 (fun m ↦ Nat.blt m 200130 && isPrimeQ997Full m) 8 200001 = 10 := rfl
private lemma chunkM1_cert : cntTree 9 953 = 8630 := rfl
private lemma chunkM2_cert : cntTree 9 1465 = 8392 := rfl
private lemma chunkM3_cert : cntTree 9 1977 = 8255 := rfl
private lemma chunkM4_cert : cntTree 9 2489 = 8085 := rfl
private lemma chunkM5_cert : cntTree 9 3001 = 8004 := rfl
private lemma chunkM6_cert : cntTree 9 3513 = 7918 := rfl
private lemma chunkM7_cert : cntTree 9 4025 = 7832 := rfl
private lemma chunkM8_cert : cntTree 7 4537 = 1938 := rfl
private lemma chunkM9_cert : cntTree 6 4665 = 950 := rfl
private lemma chunkM10_cert : cntTree 5 4729 = 489 := rfl
private lemma tail_count_cert :
    cntPred2 (fun m ↦ Nat.blt m 1000001 && isPrimeQ997Full m) 8 999810 = 11 := rfl

/-- Exact prime count at cutoff `P = 10 ^ 6`: `Nat.primeCounting (10 ^ 6) = 78498`. -/
theorem primeCounting_million : Nat.primeCounting (10 ^ 6) = 78498 := by
  change Nat.count Nat.Prime (10 ^ 6 + 1) = 78498
  rw [show (10 ^ 6 + 1 : ℕ) = 1000001 by norm_num]
  have h200k : Nat.count Nat.Prime 200001 = 17984 :=
    Nat.ExplicitPrimeAbundancy.primeCounting_200000
  rw [count_add_Ico (lo := 999810) (hi := 1000001) (by omega),
    ico_prime_count_of_cntPred2 (by omega) (by omega) (by omega) tail_count_cert,
    count_add_Ico (lo := 993090) (hi := 999810) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM10_cert,
    count_add_Ico (lo := 979650) (hi := 993090) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM9_cert,
    count_add_Ico (lo := 952770) (hi := 979650) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM8_cert,
    count_add_Ico (lo := 845250) (hi := 952770) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM7_cert,
    count_add_Ico (lo := 737730) (hi := 845250) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM6_cert,
    count_add_Ico (lo := 630210) (hi := 737730) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM5_cert,
    count_add_Ico (lo := 522690) (hi := 630210) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM4_cert,
    count_add_Ico (lo := 415170) (hi := 522690) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM3_cert,
    count_add_Ico (lo := 307650) (hi := 415170) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM2_cert,
    count_add_Ico (lo := 200130) (hi := 307650) (by omega),
    ico_cntTree (by norm_num) (by norm_num) (by omega) (by omega) chunkM1_cert,
    count_add_Ico (lo := 200001) (hi := 200130) (by omega),
    ico_prime_count_of_cntPred2 (by omega) (by omega) (by omega) head_count_cert,
    h200k]

/-- Cardinality of `Nat.primesLE (10 ^ 6)` equals `78498`. -/
theorem card_primesLE_million : (Nat.primesLE (10 ^ 6)).card = 78498 := by
  rw [Nat.primesLE_card_eq_primeCounting, primeCounting_million]

end PrimeCutoffs

end Papers.arxiv_2602_21719
