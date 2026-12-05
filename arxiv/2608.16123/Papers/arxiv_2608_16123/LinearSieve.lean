module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Linear Sieve and Bertrand Prime Selection

Cost-tracked Euler linear sieve and next-prime lookup table supporting Section 5
(`main.tex:475-478`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `linearSieveM`: Euler's linear sieve up to `M`, marking every composite once in $O(M)$ time.
- `nextPrimeTableM`: $O(M)$-time construction of the lookup table `k ↦ smallest prime > k`.

## Main results

- `linearSieveM_spec`: correctness and `time ≤ 5 * M` bound for `linearSieveM`.
- `nextPrimeTableM_bertrand`, `nextPrimeTableM_time_le`: for `1 ≤ k` with `2 * k ≤ M`,
  `(nextPrimeTableM M).ret k` is prime in `(k, 2 * k]` (via Bertrand's postulate) and
  `(nextPrimeTableM M).time ≤ 6 * M + 1`.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean

/-- State of Euler's linear sieve: smallest-prime-factor array `spf` and sorted prime list. -/
private structure SieveState where
  spf : ℕ → ℕ
  primes : List ℕ

/-- Inner loop of Euler's linear sieve at index `i`, marking multiples `i * p` for primes
`p ≤ spfI` with `i * p ≤ M`. Returns `(updatedSpf, steps)`. -/
private def sieveInner (M i spfI : ℕ) (spf : ℕ → ℕ) : List ℕ → (ℕ → ℕ) × ℕ
  | [] => (spf, 0)
  | p :: rest =>
    if i * p > M then
      (spf, 1)
    else
      let spf' := Function.update spf (i * p) p
      if p = spfI then
        (spf', 2)
      else
        let res := sieveInner M i spfI spf' rest
        (res.1, res.2 + 2)

/-- Outer loop of Euler's linear sieve processing indices `2 .. k`. -/
private def sieveLoop (M : ℕ) : ℕ → TimeM ℕ SieveState
  | 0 => pure ⟨fun _ ↦ 0, []⟩
  | 1 => pure ⟨fun _ ↦ 0, []⟩
  | k + 2 => do
    let st ← sieveLoop M (k + 1)
    let i := k + 2
    let isP := st.spf i == 0
    let spf₁ := if isP then Function.update st.spf i i else st.spf
    let primes₁ := if isP then st.primes ++ [i] else st.primes
    let spfI := if isP then i else st.spf i
    let inner := sieveInner M i spfI spf₁ primes₁
    TimeM.tick (inner.2 + 2)
    return ⟨inner.1, primes₁⟩

/-- Euler's linear sieve up to `M`, returning a smallest-prime-factor map `spf : ℕ → ℕ`. -/
def linearSieveM (M : ℕ) : TimeM ℕ (ℕ → ℕ) := do
  let st ← sieveLoop M M
  return st.spf

private theorem minFac_mul_prime_of_le {i p : ℕ} (hi : 2 ≤ i) (hp : p.Prime)
    (hle : p ≤ i.minFac) : (i * p).minFac = p := by
  have him_ne1 : i * p ≠ 1 := by nlinarith [hp.two_le]
  have hle1 : (i * p).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p i)
  have hdvd : (i * p).minFac ∣ i * p := Nat.minFac_dvd (i * p)
  have hmp : (i * p).minFac.Prime := Nat.minFac_prime him_ne1
  rcases hmp.dvd_mul.mp hdvd with hdi | hdp
  · have hle2 : i.minFac ≤ (i * p).minFac := Nat.minFac_le_of_dvd hmp.two_le hdi
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdp

private theorem sieveInner_spec (M i spfI : ℕ) (hi : 2 ≤ i) (hspfI : spfI = i.minFac)
    (spf : ℕ → ℕ) (primes : List ℕ)
    (hprime : ∀ p ∈ primes, p.Prime)
    (hsorted : primes.Pairwise (· < ·))
    (hmem_min : i.minFac ∈ primes) :
    let res := sieveInner M i spfI spf primes
    (∀ m, res.1 m =
      if ∃ p ∈ primes, m = i * p ∧ m ≤ M ∧ p ≤ i.minFac then m.minFac else spf m) ∧
    res.2 ≤ 2 * (primes.filter fun p ↦ i * p ≤ M ∧ p ≤ i.minFac).length + 1 := by
  induction primes generalizing spf with
  | nil => simp at hmem_min
  | cons p rest ih =>
    have hsort' := List.pairwise_cons.mp hsorted
    have hp_prime : p.Prime := hprime p List.mem_cons_self
    unfold sieveInner
    dsimp only
    by_cases hgt : i * p > M
    · simp only [hgt, ↓reduceIte]
      refine ⟨fun m ↦ ?_, by omega⟩
      have hno : ¬∃ q ∈ p :: rest, m = i * q ∧ m ≤ M ∧ q ≤ i.minFac := by
        rintro ⟨q, hq, rfl, hleM, _⟩
        rcases List.mem_cons.mp hq with rfl | hqrest
        · omega
        · have hpq : p < q := hsort'.1 q hqrest
          have : i * p < i * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
          omega
      simp only [hno, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      have hip_leM : i * p ≤ M := by omega
      have hmin_ge : p ≤ i.minFac := by
        rcases List.mem_cons.mp hmem_min with heq | hrest
        · omega
        · exact le_of_lt (hsort'.1 i.minFac hrest)
      have hmf : (i * p).minFac = p := minFac_mul_prime_of_le hi hp_prime hmin_ge
      by_cases hpeq : p = spfI
      · subst hpeq
        simp only [↓reduceIte]
        refine ⟨fun m ↦ ?_, ?_⟩
        · by_cases hm : m = i * p
          · subst hm
            have hex : ∃ q ∈ p :: rest, i * p = i * q ∧ i * p ≤ M ∧ q ≤ i.minFac :=
              ⟨p, List.mem_cons_self, rfl, hip_leM, hmin_ge⟩
            simp only [hex, ↓reduceIte, Function.update_self, hmf]
          · have hno : ¬∃ q ∈ p :: rest, m = i * q ∧ m ≤ M ∧ q ≤ i.minFac := by
              rintro ⟨q, hq, rfl, _, hqle⟩
              rcases List.mem_cons.mp hq with rfl | hqrest
              · exact hm rfl
              · have := hsort'.1 q hqrest
                omega
            simp only [hno, ↓reduceIte, Function.update_of_ne hm]
        · simp only [List.filter_cons, hip_leM, hmin_ge, and_self, decide_true, ↓reduceIte,
            List.length_cons]
          omega
      · simp only [hpeq, ↓reduceIte]
        have hmin_rest : i.minFac ∈ rest := by
          rcases List.mem_cons.mp hmem_min with heq | hrest
          · exact absurd (heq.symm.trans hspfI.symm) hpeq
          · exact hrest
        have ⟨hupd, hsteps⟩ := ih (Function.update spf (i * p) p)
          (fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)) hsort'.2 hmin_rest
        refine ⟨fun m ↦ ?_, ?_⟩
        · rw [hupd m]
          by_cases hm : m = i * p
          · subst hm
            have hnot_rest : ¬∃ q ∈ rest, i * p = i * q ∧ i * p ≤ M ∧ q ≤ i.minFac := by
              rintro ⟨q, hq, hmul, _, _⟩
              have hpq : p < q := hsort'.1 q hq
              have : i * p < i * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
              omega
            have hex : ∃ q ∈ p :: rest, i * p = i * q ∧ i * p ≤ M ∧ q ≤ i.minFac :=
              ⟨p, List.mem_cons_self, rfl, hip_leM, hmin_ge⟩
            simp only [hnot_rest, hex, ↓reduceIte, Function.update_self, hmf]
          · have hiff : (∃ q ∈ p :: rest, m = i * q ∧ m ≤ M ∧ q ≤ i.minFac) ↔
                (∃ q ∈ rest, m = i * q ∧ m ≤ M ∧ q ≤ i.minFac) := by
              constructor
              · rintro ⟨q, hq, hm_eq, hleM, hqle⟩
                rcases List.mem_cons.mp hq with rfl | hqrest
                · exact absurd hm_eq hm
                · exact ⟨q, hqrest, hm_eq, hleM, hqle⟩
              · rintro ⟨q, hq, h⟩
                exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
            rw [Function.update_of_ne hm]
            simp only [hiff]
        · simp only [List.filter_cons, hip_leM, hmin_ge, and_self, decide_true, ↓reduceIte,
            List.length_cons]
          omega

private def SieveInv (M k : ℕ) (st : SieveState) : Prop :=
  (∀ p, p ∈ st.primes ↔ p.Prime ∧ p ≤ k) ∧
  st.primes.Pairwise (· < ·) ∧
  (∀ m ≤ M, st.spf m =
    if (m.Prime ∧ m ≤ k) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ k) then m.minFac else 0)

private theorem sieveLoop_spec (M k : ℕ) (hk : k ≤ M) :
    SieveInv M k (sieveLoop M k).ret ∧
    (sieveLoop M k).time ≤
      3 * k + 2 * ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ k).card := by
  induction k with
  | zero =>
    refine ⟨⟨fun p ↦ ⟨by simp [sieveLoop], fun ⟨hp, hle⟩ ↦ by have := hp.two_le; omega⟩,
      by simp [sieveLoop], fun m _ ↦ ?_⟩, by simp [sieveLoop]⟩
    have hno : ¬((m.Prime ∧ m ≤ 0) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ 0)) := by
      rintro (⟨hp, hle⟩ | ⟨hm2, _, hdiv⟩)
      · have := hp.two_le; omega
      · have hmf_le : m.minFac ≤ m := Nat.minFac_le (by omega)
        have hmf_pos : 0 < m.minFac := Nat.minFac_pos m
        have : 1 ≤ m / m.minFac := Nat.div_pos hmf_le hmf_pos
        omega
    simp only [sieveLoop, TimeM.ret_pure, hno, ↓reduceIte]
  | succ k' ih =>
    cases k' with
    | zero =>
      refine ⟨⟨fun p ↦ ⟨by simp [sieveLoop], fun ⟨hp, hle⟩ ↦ by have := hp.two_le; omega⟩,
        by simp [sieveLoop], fun m _ ↦ ?_⟩, by simp [sieveLoop]⟩
      have hno : ¬((m.Prime ∧ m ≤ 1) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ 1)) := by
        rintro (⟨hp, hle⟩ | ⟨hm2, hnp, hdiv⟩)
        · have := hp.two_le; omega
        · have hmf_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
          have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
          have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hdvd
          have hq_pos : 1 ≤ m / m.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hmf_prime.pos
          have hq1 : m / m.minFac = 1 := by omega
          rw [hq1, mul_one] at hmul
          exact hnp (hmul ▸ hmf_prime)
      simp only [sieveLoop, TimeM.ret_pure, hno, ↓reduceIte]
    | succ k =>
      have ⟨hinv, htime⟩ := ih (by omega)
      set i := k + 2
      have hi2 : 2 ≤ i := by omega
      have hiM : i ≤ M := hk
      set st := (sieveLoop M (k + 1)).ret
      have hspf_i : st.spf i = if i.Prime then 0 else i.minFac := by
        have h := hinv.2.2 i hiM
        rw [h]
        by_cases hip : i.Prime
        · have hno : ¬((i.Prime ∧ i ≤ k + 1) ∨ (2 ≤ i ∧ ¬i.Prime ∧ i / i.minFac ≤ k + 1)) := by
            rintro (⟨_, hle⟩ | ⟨_, hnp, _⟩)
            · omega
            · exact hnp hip
          simp only [hno, ↓reduceIte]; simp [hip]
        · have hmf_prime : i.minFac.Prime := Nat.minFac_prime (by omega)
          have hdiv_lt : i / i.minFac < i := Nat.div_lt_self (by omega) hmf_prime.one_lt
          have hyes : (i.Prime ∧ i ≤ k + 1) ∨ (2 ≤ i ∧ ¬i.Prime ∧ i / i.minFac ≤ k + 1) :=
            Or.inr ⟨hi2, hip, by omega⟩
          simp only [hyes, ↓reduceIte]; simp [hip]
      have hisP : (st.spf i == 0) = decide i.Prime := by
        rw [hspf_i]
        by_cases hip : i.Prime
        · simp [hip]
        · have hne : i.minFac ≠ 0 := (Nat.minFac_pos i).ne'
          simp [hip, hne]
      let spf₁ := if i.Prime then Function.update st.spf i i else st.spf
      let primes₁ := if i.Prime then st.primes ++ [i] else st.primes
      let spfI := if i.Prime then i else st.spf i
      have hspfI_eq : spfI = i.minFac := by
        dsimp [spfI]
        by_cases hip : i.Prime
        · simp [hip]
        · simp [hip, hspf_i]
      have hprimes₁_mem : ∀ p, p ∈ primes₁ ↔ p.Prime ∧ p ≤ i := by
        intro p
        dsimp [primes₁]
        by_cases hip : i.Prime
        · simp only [hip, ↓reduceIte, List.mem_append, List.mem_singleton, hinv.1]
          constructor
          · rintro (⟨hp, hle⟩ | rfl)
            · exact ⟨hp, by omega⟩
            · exact ⟨hip, le_refl i⟩
          · rintro ⟨hp, hle⟩
            by_cases hpi : p = i
            · exact Or.inr hpi
            · exact Or.inl ⟨hp, by omega⟩
        · simp only [hip, ↓reduceIte, hinv.1]
          constructor
          · rintro ⟨hp, hle⟩; exact ⟨hp, by omega⟩
          · rintro ⟨hp, hle⟩
            have hne : p ≠ i := fun heq ↦ hip (heq ▸ hp)
            exact ⟨hp, by omega⟩
      have hprimes₁_sorted : primes₁.Pairwise (· < ·) := by
        dsimp [primes₁]
        by_cases hip : i.Prime
        · simp only [hip, ↓reduceIte]
          rw [List.pairwise_append]
          refine ⟨hinv.2.1, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
          rw [List.mem_singleton] at hq; subst hq
          have hle := (hinv.1 p).mp hp |>.2
          omega
        · simp only [hip, ↓reduceIte]; exact hinv.2.1
      have hmin_mem : i.minFac ∈ primes₁ :=
        (hprimes₁_mem i.minFac).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_le (by omega)⟩
      have hinner := sieveInner_spec M i spfI hi2 hspfI_eq spf₁ primes₁
        (fun p hp ↦ (hprimes₁_mem p).mp hp |>.1) hprimes₁_sorted hmin_mem
      have hinner_iff : ∀ m ≤ M,
          (∃ p ∈ primes₁, m = i * p ∧ m ≤ M ∧ p ≤ i.minFac) ↔
          (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac = i) := by
        intro m hmM
        constructor
        · rintro ⟨p, hp, rfl, _, hple⟩
          have hpP : p.Prime := (hprimes₁_mem p).mp hp |>.1
          have hmf : (i * p).minFac = p := minFac_mul_prime_of_le hi2 hpP hple
          refine ⟨by nlinarith [hpP.two_le], ?_, by rw [hmf, Nat.mul_div_cancel i hpP.pos]⟩
          exact Nat.not_prime_mul (by omega) hpP.ne_one
        · rintro ⟨hm2, hnp, hdiv⟩
          have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
          have hmul : i * m.minFac = m := by
            rw [← hdiv, Nat.div_mul_cancel (Nat.minFac_dvd m)]
          have hple : m.minFac ≤ i.minFac := by
            have hdvd : i.minFac ∣ m := dvd_trans (Nat.minFac_dvd i) ⟨m.minFac, hmul.symm⟩
            exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hdvd
          have hpmem : m.minFac ∈ primes₁ :=
            (hprimes₁_mem m.minFac).mpr ⟨hmp, hple.trans (Nat.minFac_le (by omega))⟩
          exact ⟨m.minFac, hpmem, hmul.symm, hmM, hple⟩
      have hstep_ret : (sieveLoop M i).ret = ⟨(sieveInner M i spfI spf₁ primes₁).1, primes₁⟩ := by
        change (sieveLoop M (k + 2)).ret = _
        unfold sieveLoop
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        change (⟨(sieveInner M i (if (st.spf i == 0) = true then i else st.spf i)
          (if (st.spf i == 0) = true then Function.update st.spf i i else st.spf)
          (if (st.spf i == 0) = true then st.primes ++ [i] else st.primes)).1,
          if (st.spf i == 0) = true then st.primes ++ [i] else st.primes⟩ : SieveState) = _
        rw [hisP]
        by_cases hip : i.Prime <;> simp [hip, spf₁, primes₁, spfI]
      have hstep_time : (sieveLoop M i).time =
          (sieveLoop M (k + 1)).time + (sieveInner M i spfI spf₁ primes₁).2 + 2 := by
        change (sieveLoop M (k + 2)).time = _
        conv_lhs => rw [sieveLoop]
        simp only [TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, add_zero]
        change (sieveLoop M (k + 1)).time +
          ((sieveInner M i (if (st.spf i == 0) = true then i else st.spf i)
            (if (st.spf i == 0) = true then Function.update st.spf i i else st.spf)
            (if (st.spf i == 0) = true then st.primes ++ [i] else st.primes)).2 + 2) = _
        rw [hisP]
        by_cases hip : i.Prime <;> simp [hip, spf₁, primes₁, spfI, add_assoc]
      refine ⟨?_, ?_⟩
      · rw [hstep_ret]
        refine ⟨hprimes₁_mem, hprimes₁_sorted, fun m hmM ↦ ?_⟩
        dsimp only
        rw [hinner.1 m]
        simp only [hinner_iff m hmM]
        by_cases hnew : 2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac = i
        · simp [hnew]
        · simp only [hnew, ↓reduceIte]
          dsimp [spf₁]
          by_cases hmi : m = i
          · subst hmi
            by_cases hip : i.Prime
            · simp [hip]
            · simp [hip, hspf_i]
              have hmf_prime : i.minFac.Prime := Nat.minFac_prime (by omega)
              have hdiv_lt : i / i.minFac < i := Nat.div_lt_self (by omega) hmf_prime.one_lt
              simp [hi2, le_of_lt hdiv_lt]
          · have hupd : (if i.Prime then Function.update st.spf i i else st.spf) m = st.spf m := by
              split_ifs <;> simp [Function.update, hmi]
            rw [hupd, hinv.2.2 m hmM]
            have hiff : ((m.Prime ∧ m ≤ k + 1) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ k + 1)) ↔
                ((m.Prime ∧ m ≤ i) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ i)) := by
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl ⟨h1, by omega⟩
                · exact Or.inr ⟨h1, h2, by omega⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl ⟨h1, by omega⟩
                · have hne : m / m.minFac ≠ i := fun heq ↦ hnew ⟨h1, h2, heq⟩
                  exact Or.inr ⟨h1, h2, by omega⟩
            simp [hiff]
      · rw [hstep_time]
        have hlen_le : (primes₁.filter fun p ↦ i * p ≤ M ∧ p ≤ i.minFac).length ≤
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i).card := by
          let Lf := primes₁.filter fun p ↦ i * p ≤ M ∧ p ≤ i.minFac
          have hnd : Lf.Nodup := (hprimes₁_sorted.imp fun {a b} hab ↦ ne_of_lt hab).filter _
          have hcard : Lf.length = Lf.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          rw [hcard]
          have hmap_sub : Lf.toFinset.image (fun p ↦ i * p) ⊆
              (Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i := by
            intro m hm
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
            have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
            have hp_prop : i * p ≤ M ∧ p ≤ i.minFac := by simpa using hp'.2
            have hres := (hinner_iff (i * p) hp_prop.1).mp
              ⟨p, hp'.1, rfl, hp_prop.1, hp_prop.2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hres.1, hp_prop.1⟩, hres.2⟩
          calc Lf.toFinset.card
              = (Lf.toFinset.image (fun p ↦ i * p)).card :=
                (Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))).symm
            _ ≤ ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i).card :=
                Finset.card_le_card hmap_sub
        have hdisj : Disjoint
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ k + 1)
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i) := by
          rw [Finset.disjoint_filter]
          intro m _ h1 h2; omega
        have hunion : ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ k + 1) ∪
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i) ⊆
            (Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ i := by
          intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · have h1' := Finset.mem_filter.mp h1
            exact Finset.mem_filter.mpr ⟨h1'.1, h1'.2.1, by omega⟩
          · have h2' := Finset.mem_filter.mp h2
            exact Finset.mem_filter.mpr ⟨h2'.1, h2'.2.1, by omega⟩
        have hcard_add : ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ k + 1).card +
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac = i).card ≤
            ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ i).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hunion
        have h2 := hinner.2
        omega

/-- Correctness and $O(M)$ operation bound for `linearSieveM M`:
for every `m ≤ M`, `(linearSieveM M).ret m = m ∧ 2 ≤ m ↔ m.Prime`, and
`(linearSieveM M).time ≤ 5 * M`. -/
theorem linearSieveM_spec (M : ℕ) :
    (∀ m ≤ M, ((linearSieveM M).ret m = m ∧ 2 ≤ m) ↔ m.Prime) ∧
    (linearSieveM M).time ≤ 5 * M := by
  have ⟨hinv, htime⟩ := sieveLoop_spec M M (le_refl M)
  unfold linearSieveM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  refine ⟨fun m hmM ↦ ?_, ?_⟩
  · rw [hinv.2.2 m hmM]
    constructor
    · rintro ⟨heq, hm2⟩
      by_cases hmp : m.Prime
      · exact hmp
      · have hdiv_le : m / m.minFac ≤ M := (Nat.div_le_self m m.minFac).trans hmM
        have hyes : (m.Prime ∧ m ≤ M) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ M) :=
          Or.inr ⟨hm2, hmp, hdiv_le⟩
        simp only [hyes, ↓reduceIte] at heq
        exact absurd (heq ▸ Nat.minFac_prime (by omega)) hmp
    · intro hmp
      have hyes : (m.Prime ∧ m ≤ M) ∨ (2 ≤ m ∧ ¬m.Prime ∧ m / m.minFac ≤ M) :=
        Or.inl ⟨hmp, hmM⟩
      simp only [hyes, ↓reduceIte]
      exact ⟨hmp.minFac_eq, hmp.two_le⟩
  · have hcard : ((Finset.Icc 2 M).filter fun m ↦ ¬m.Prime ∧ m / m.minFac ≤ M).card ≤ M := by
      calc _ ≤ (Finset.Icc 2 M).card := Finset.card_filter_le _ _
        _ = M + 1 - 2 := Nat.card_Icc 2 M
        _ ≤ M := by omega
    omega

/-- Backward scan filling the next-prime table `k ↦ smallest prime > k` in `M + 1` steps. -/
private def nextPrimeAux (spf : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, lastP, tbl => Function.update tbl 0 lastP
  | k + 1, lastP, tbl =>
    let tbl' := Function.update tbl (k + 1) lastP
    let lastP' := if 2 ≤ k + 1 ∧ spf (k + 1) = k + 1 then k + 1 else lastP
    nextPrimeAux spf k lastP' tbl'

/-- Cost-tracked construction of the next-prime lookup table up to `M` from `linearSieveM M`. -/
def nextPrimeTableM (M : ℕ) : TimeM ℕ (ℕ → ℕ) := do
  let spf ← linearSieveM M
  TimeM.tick (M + 1)
  return nextPrimeAux spf M 0 (fun _ ↦ 0)

private theorem nextPrimeAux_spec (M : ℕ) {spf : ℕ → ℕ}
    (hspf : ∀ m ≤ M, (spf m = m ∧ 2 ≤ m) ↔ m.Prime) :
    ∀ k ≤ M, ∀ (lastP : ℕ) (tbl : ℕ → ℕ),
      (∀ p, k < p → p ≤ M → p.Prime → lastP ≠ 0 ∧ k < lastP ∧ lastP ≤ p ∧ lastP.Prime) →
      (lastP ≠ 0 → k < lastP ∧ lastP ≤ M ∧ lastP.Prime) →
      ∀ j ≤ k, ∀ p, j < p → p ≤ M → p.Prime →
        let q := nextPrimeAux spf k lastP tbl j
        q.Prime ∧ j < q ∧ q ≤ p := by
  intro k
  induction k with
  | zero =>
    intro _ lastP tbl hlast _ j hj p hjp hpM hpP
    have hj0 : j = 0 := by omega
    subst hj0
    have ⟨_, hlt, hle, hqP⟩ := hlast p hjp hpM hpP
    simp only [nextPrimeAux, Function.update_self]
    exact ⟨hqP, hlt, hle⟩
  | succ k ih =>
    intro hkM lastP tbl hlast hlast_ok j hj p hjp hpM hpP
    unfold nextPrimeAux
    set tbl' := Function.update tbl (k + 1) lastP
    set lastP' := if 2 ≤ k + 1 ∧ spf (k + 1) = k + 1 then k + 1 else lastP
    have hprime_iff : (2 ≤ k + 1 ∧ spf (k + 1) = k + 1) ↔ (k + 1).Prime := by
      rw [← hspf (k + 1) hkM]; exact and_comm
    by_cases hjk : j = k + 1
    · subst hjk
      have hpres : ∀ m ≤ k, ∀ lp t, nextPrimeAux spf m lp t (k + 1) = t (k + 1) := by
        intro m
        induction m with
        | zero => intro _ lp t; simp [nextPrimeAux, Function.update_of_ne]
        | succ m ihm =>
          intro hm lp t
          unfold nextPrimeAux
          rw [ihm (by omega)]
          have hne : k + 1 ≠ m + 1 := by omega
          exact Function.update_of_ne hne lp t
      rw [hpres k (le_refl k)]
      simp only [tbl', Function.update_self]
      have ⟨_, hlt, hle, hqP⟩ := hlast p hjp hpM hpP
      exact ⟨hqP, hlt, hle⟩
    · apply ih (by omega) lastP' tbl'
      · intro q hqk hqM hqP
        by_cases hqk1 : q = k + 1
        · subst hqk1
          have hcond : 2 ≤ k + 1 ∧ spf (k + 1) = k + 1 := hprime_iff.mpr hqP
          dsimp only [lastP']
          simp only [hcond, and_self, ↓reduceIte]
          exact ⟨by omega, by omega, le_refl (k + 1), hqP⟩
        · have ⟨hne, hlt, hle, hlP⟩ := hlast q (by omega) hqM hqP
          dsimp only [lastP']
          split_ifs with hcond
          · exact ⟨by omega, by omega, by omega, hprime_iff.mp hcond⟩
          · exact ⟨hne, by omega, hle, hlP⟩
      · intro hne'
        dsimp only [lastP'] at hne' ⊢
        split_ifs at hne' ⊢ with hcond
        · exact ⟨by omega, hkM, hprime_iff.mp hcond⟩
        · have ⟨h1, h2, h3⟩ := hlast_ok hne'
          exact ⟨by omega, h2, h3⟩
      · omega
      · exact hjp
      · exact hpM
      · exact hpP

/-- **Bertrand prime selection via linear sieve**: for every `1 ≤ k` with `2 * k ≤ M`,
`(nextPrimeTableM M).ret k` is a prime in `(k, 2 * k]`. -/
theorem nextPrimeTableM_bertrand {M k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ M) :
    let q := (nextPrimeTableM M).ret k
    q.Prime ∧ k < q ∧ q ≤ 2 * k := by
  have ⟨hspf, _⟩ := linearSieveM_spec M
  obtain ⟨p, hpP, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  unfold nextPrimeTableM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have h := nextPrimeAux_spec M hspf M (le_refl M) 0 (fun _ ↦ 0)
    (fun q hq1 hq2 _ ↦ by omega) (by simp) k (by omega) p hkp (hp2k.trans h2k) hpP
  exact ⟨h.1, h.2.1, h.2.2.trans hp2k⟩

/-- Operation count of `nextPrimeTableM M`: at most `6 * M + 1`. -/
theorem nextPrimeTableM_time_le (M : ℕ) : (nextPrimeTableM M).time ≤ 6 * M + 1 := by
  unfold nextPrimeTableM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have := (linearSieveM_spec M).2
  omega

end Papers.arxiv_2608_16123
