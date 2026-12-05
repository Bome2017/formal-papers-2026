module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Nyadjo Fonga, "The Multiplicative
   Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets",
   arXiv:2608.27802, https://arxiv.org/abs/2608.27802. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_27802/README.md.
-/

public import Papers.arxiv_2608_27802.ExactSearch

import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Example `{4, 4, 7}` and Table of Exact `2`-Adic Valuation Maxima

This module formalizes the worked trace for $\mathcal{D} = \{4, 4, 7\}$ and the complete
four-row table of exact $2$-adic valuation maxima and maximizing witnesses from Section 4
(`sec:sharp`) of Patrick Nyadjo Fonga, *The Multiplicative Persistence Conjecture: Resolving the
$2$-Adic Obstruction for Nonzero Even Targets* (`arXiv:2608.27802`).

## Main declarations

- `Papers.arxiv_2608_27802.mult447`, `Papers.arxiv_2608_27802.mult278`,
  `Papers.arxiv_2608_27802.mult2247`, `Papers.arxiv_2608_27802.mult22227`:
  multiplicity functions for the four exceptional-digit multisets $\{4, 4, 7\}$, $\{2, 7, 8\}$,
  $\{2, 2, 4, 7\}$, and $\{2, 2, 2, 2, 7\}$.
- `Papers.arxiv_2608_27802.worked_trace_447`: verification of the intermediate partial sums and
  $2$-adic valuations in the worked example $\mathcal{D} = \{4, 4, 7\}$.
- `Papers.arxiv_2608_27802.exactMaxVal_mult447`, `Papers.arxiv_2608_27802.exactMaxVal_mult278`,
  `Papers.arxiv_2608_27802.exactMaxVal_mult2247`,
  `Papers.arxiv_2608_27802.exactMaxVal_mult22227`:
  exact maxima $7, 9, 15, 13$ of `exactMaxVal 2 10` on the four families.
- `Papers.arxiv_2608_27802.isGreatest_padicValNat_mult447`,
  `Papers.arxiv_2608_27802.isGreatest_padicValNat_mult278`,
  `Papers.arxiv_2608_27802.isGreatest_padicValNat_mult2247`,
  `Papers.arxiv_2608_27802.isGreatest_padicValNat_mult22227`:
  `IsGreatest` optimality certificates over each `FixedDigitFamily 10`.
- `Papers.arxiv_2608_27802.witness_111744`, `Papers.arxiv_2608_27802.witness_1178112`,
  `Papers.arxiv_2608_27802.witness_211111411712`,
  `Papers.arxiv_2608_27802.witness_172122112`:
  family membership, exact $2$-adic valuation, and explicit factorization for each maximizing
  integer in the Section 4 table.

## Source correspondence

- `main.tex` (`arXiv:2608.27802`), Section 4 (`sec:sharp`,
  lines 941--1055):
  - Worked example for $\mathcal{D} = \{4, 4, 7\}$ (lines 941--1028): `mult447`,
    `worked_trace_447`, `exactValSearch_447`, `exactMaxVal_mult447`, `witness_111744`.
  - Four-row table of exact maxima and maximizing integers (lines 1030--1050):
    `exactMaxVal_mult22227`, `isGreatest_padicValNat_mult22227`, `witness_172122112`,
    `exactMaxVal_mult2247`, `isGreatest_padicValNat_mult2247`, `witness_211111411712`,
    `exactMaxVal_mult447`, `isGreatest_padicValNat_mult447`, `witness_111744`,
    `exactMaxVal_mult278`, `isGreatest_padicValNat_mult278`, `witness_1178112`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27802

/-! ### 1. Computable Bridge for Exact Search Evaluation -/

private def padicValNatTwoCompAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n =>
      if n % 2 = 0 then
        1 + padicValNatTwoCompAux fuel (n / 2)
      else
        0

private def padicValNatTwoComp (n : ℕ) : ℕ :=
  padicValNatTwoCompAux (Nat.log2 n + 1) n

private lemma padicValNatTwoCompAux_eq (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    padicValNatTwoCompAux fuel n = padicValNat 2 n := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rw [padicValNatTwoCompAux, Nat.padicValNat_def]
    simp
  | succ fuel ih =>
    cases n with
    | zero =>
      rw [padicValNatTwoCompAux, Nat.padicValNat_def]
      simp
    | succ m =>
      change (if (m + 1) % 2 = 0 then 1 + padicValNatTwoCompAux fuel ((m + 1) / 2) else 0) =
        padicValNat 2 (m + 1)
      by_cases hmod : (m + 1) % 2 = 0
      · have hdvd : 2 ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨k, hk⟩ := hdvd
        have hdiv : (m + 1) / 2 = k := by omega
        have hk_pos : 0 < k := by omega
        have hk_lt : k < 2 ^ fuel := by
          have : 2 * k < 2 * 2 ^ fuel := by
            calc
              2 * k = m + 1 := hk.symm
              _ < 2 ^ (fuel + 1) := hn
              _ = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        simp only [hmod, ↓reduceIte, hdiv, ih k hk_lt]
        change 1 + padicValNat 2 k = padicValNat 2 (m + 1)
        rw [hk, Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by decide) hk_pos.ne', multiplicity_self (by decide)]
      · have hndvd : ¬ 2 ∣ m + 1 := fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)
        simp only [hmod, ↓reduceIte, Nat.padicValNat_def]
        exact (multiplicity_eq_zero_of_not_dvd hndvd).symm

private lemma padicValNatTwoComp_eq (n : ℕ) :
    padicValNatTwoComp n = padicValNat 2 n := by
  rw [padicValNatTwoComp]
  refine padicValNatTwoCompAux_eq (Nat.log2 n + 1) n ?_
  by_cases hn0 : n = 0
  · subst hn0
    decide
  · rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

private lemma padicValNat_two_eq_of_mul_odd {n q v : ℕ} (hn : n = q * 2 ^ v) (hq : q % 2 = 1) :
    padicValNat 2 n = v := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq0 : q ≠ 0 := by omega
  have hndvd : ¬ 2 ∣ q := fun hdvd ↦ by omega
  rw [hn, Nat.padicValNat_def, Nat.multiplicity_mul hq0 (pow_ne_zero v (by decide)),
    multiplicity_eq_zero_of_not_dvd hndvd, zero_add,
    multiplicity_pow_self (Nat.Prime.ne_zero Nat.prime_two)]
  simp

private def multisetEraseOne (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = d then xs else x :: multisetEraseOne d xs

private lemma multisetEraseOne_coe (d : ℕ) (xs : List ℕ) :
    ((multisetEraseOne d xs : List ℕ) : Multiset ℕ) = (xs : Multiset ℕ).erase d := by
  induction xs with
  | nil => simp [multisetEraseOne]
  | cons x xs ih =>
    rw [multisetEraseOne]
    by_cases hxd : x = d
    · subst hxd
      simp
    · simp only [hxd, ↓reduceIte]
      change (x ::ₘ (multisetEraseOne d xs : Multiset ℕ)) = (x ::ₘ (xs : Multiset ℕ)).erase d
      rw [Multiset.erase_cons_tail (xs : Multiset ℕ) hxd, ih]

private lemma multisetEraseOne_length_lt {d : ℕ} {xs : List ℕ} (hd : d ∈ xs) :
    (multisetEraseOne d xs).length < xs.length := by
  have hcoe := multisetEraseOne_coe d xs
  have hcard := congrArg Multiset.card hcoe
  rw [Multiset.coe_card, Multiset.card_erase_of_mem (Multiset.mem_coe.mpr hd),
    Multiset.coe_card] at hcard
  have hpos : 0 < xs.length := List.length_pos_of_mem hd
  rw [hcard]
  exact Nat.pred_lt hpos.ne'

private def listIoc (a b : ℕ) : List ℕ :=
  (List.range (b + 1)).filter (fun t ↦ a < t)

private lemma mem_listIoc_iff {a b t : ℕ} : t ∈ listIoc a b ↔ t ∈ Finset.Ioc a b := by
  simp [listIoc, Finset.mem_Ioc, List.mem_filter, List.mem_range, and_comm]

private def listMax (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => max (f x) (listMax f xs)

private lemma le_listMax_of_mem (f : ℕ → ℕ) {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    f x ≤ listMax f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [listMax]
    rcases List.mem_cons.mp hx with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih hy) (le_max_right _ _)

private lemma listMax_le (f : ℕ → ℕ) (xs : List ℕ) (m : ℕ) (h : ∀ x ∈ xs, f x ≤ m) :
    listMax f xs ≤ m := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih =>
    rw [listMax]
    exact max_le (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma listMax_eq_sup (f : ℕ → ℕ) (xs : List ℕ) (s : Finset ℕ)
    (hs : ∀ x, x ∈ xs ↔ x ∈ s) :
    listMax f xs = s.sup f := by
  refine le_antisymm ?_ ?_
  · exact listMax_le f xs (s.sup f) fun x hx ↦ Finset.le_sup ((hs x).mp hx)
  · exact Finset.sup_le fun x hx ↦ le_listMax_of_mem f ((hs x).mpr hx)

private def exactValSearchFuel : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, _, T => padicValNatTwoComp T
  | _ + 1, [], a, T =>
      let v := padicValNatTwoComp T
      max v (listMax (fun L ↦ padicValNatTwoComp (T + 10 ^ L)) (listIoc a v))
  | fuel + 1, M, a, T =>
      let v := padicValNatTwoComp T
      max v (listMax (fun d ↦
        listMax (fun t ↦
          exactValSearchFuel fuel (multisetEraseOne d M) t (T + 9 * (d - 1) * 10 ^ t))
          (listIoc a v)) M)

private lemma exactValSearchFuel_eq :
    ∀ (fuel : ℕ) (M : List ℕ) (a T : ℕ),
      M.length < fuel →
      exactValSearchFuel fuel M a T = exactValSearch 2 10 (M : Multiset ℕ) a T
  | 0, _, _, _, hlen => by omega
  | fuel + 1, [], a, T, _ => by
    have h10 : padicValNat 2 10 = 1 := padicValNat_two_eq_of_mul_odd (q := 5) (v := 1) rfl rfl
    change max (padicValNatTwoComp T)
        (listMax (fun L ↦ padicValNatTwoComp (T + 10 ^ L)) (listIoc a (padicValNatTwoComp T))) =
      exactValSearch 2 10 0 a T
    rw [exactValSearch_zero, padicValNatTwoComp_eq T, h10, Nat.div_one]
    congr 1
    refine (listMax_eq_sup _ _ _ (fun L ↦ mem_listIoc_iff)).trans ?_
    refine Finset.sup_congr rfl fun L _ ↦ padicValNatTwoComp_eq _
  | fuel + 1, x :: xs, a, T, hlen => by
    have h10 : padicValNat 2 10 = 1 := padicValNat_two_eq_of_mul_odd (q := 5) (v := 1) rfl rfl
    have hM : ((x :: xs : List ℕ) : Multiset ℕ) ≠ 0 := by simp
    change max (padicValNatTwoComp T) (listMax (fun d ↦ listMax (fun t ↦
        exactValSearchFuel fuel (multisetEraseOne d (x :: xs)) t (T + 9 * (d - 1) * 10 ^ t))
        (listIoc a (padicValNatTwoComp T))) (x :: xs)) =
      exactValSearch 2 10 ((x :: xs : List ℕ) : Multiset ℕ) a T
    rw [exactValSearch_ne_zero hM, padicValNatTwoComp_eq T, h10, Nat.div_one]
    congr 1
    refine (listMax_eq_sup _ (x :: xs) ((x :: xs : List ℕ) : Multiset ℕ).toFinset
      (fun d ↦ by simp)).trans ?_
    refine Finset.sup_congr rfl fun d hd ↦ ?_
    refine (listMax_eq_sup _ _ _ (fun t ↦ mem_listIoc_iff)).trans ?_
    refine Finset.sup_congr rfl fun t _ ↦ ?_
    have hmemL : d ∈ x :: xs := Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hd)
    have hlen' : (multisetEraseOne d (x :: xs)).length < fuel := by
      have hlt := multisetEraseOne_length_lt hmemL
      omega
    have heq := exactValSearchFuel_eq fuel (multisetEraseOne d (x :: xs)) t
      (T + 9 * (d - 1) * 10 ^ t) hlen'
    rw [multisetEraseOne_coe] at heq
    exact heq

private lemma exactValSearch_two_ten_eq (M : List ℕ) (a T v : ℕ)
    (h : exactValSearchFuel (M.length + 1) M a T = v) :
    exactValSearch 2 10 (M : Multiset ℕ) a T = v :=
  (exactValSearchFuel_eq (M.length + 1) M a T (Nat.lt_succ_self _)).symm.trans h

private lemma exactMaxVal_two_ten_eq (ν : ℕ → ℕ) (D : List ℕ)
    (hD : exceptionalMultiset 10 ν = (D : Multiset ℕ)) (v : ℕ)
    (h : listMax (fun d ↦
      if d % 2 = 0 then
        exactValSearchFuel D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1)
      else 0) D = v) :
    exactMaxVal 2 10 ν = v := by
  rw [exactMaxVal_def, hD]
  have hsup : ((D : Multiset ℕ).toFinset.filter (2 ∣ ·)).sup
      (fun d ↦ exactValSearch 2 10 ((D : Multiset ℕ).erase d) 0 (initialPartialSum 10 d)) =
      (D : Multiset ℕ).toFinset.sup (fun d ↦
        if d % 2 = 0 then
          exactValSearchFuel D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1)
        else 0) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun d hd ↦ ?_
      rcases Finset.mem_filter.mp hd with ⟨hdmem, h2d⟩
      have hmod : d % 2 = 0 := Nat.mod_eq_zero_of_dvd h2d
      have hmemL : d ∈ D := Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hdmem)
      have hlen : (multisetEraseOne d D).length < D.length := multisetEraseOne_length_lt hmemL
      have hstep : exactValSearch 2 10 ((D : Multiset ℕ).erase d) 0 (initialPartialSum 10 d) =
          exactValSearchFuel D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1) := by
        rw [initialPartialSum_def]
        have hcalc : (10 - 1) * (d - 1) - 1 = 9 * (d - 1) - 1 := by rfl
        rw [hcalc, ← multisetEraseOne_coe]
        exact (exactValSearchFuel_eq D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1) hlen).symm
      rw [hstep]
      have hle := Finset.le_sup (f := fun d ↦
        if d % 2 = 0 then
          exactValSearchFuel D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1)
        else 0) hdmem
      simpa [hmod] using hle
    · refine Finset.sup_le fun d hd ↦ ?_
      by_cases hmod : d % 2 = 0
      · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hmod
        have hmemL : d ∈ D := Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hd)
        have hlen : (multisetEraseOne d D).length < D.length := multisetEraseOne_length_lt hmemL
        have hstep : exactValSearchFuel D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1) =
            exactValSearch 2 10 ((D : Multiset ℕ).erase d) 0 (initialPartialSum 10 d) := by
          rw [initialPartialSum_def]
          have hcalc : (10 - 1) * (d - 1) - 1 = 9 * (d - 1) - 1 := by rfl
          rw [hcalc, ← multisetEraseOne_coe]
          exact exactValSearchFuel_eq D.length (multisetEraseOne d D) 0 (9 * (d - 1) - 1) hlen
        simp only [hmod, ↓reduceIte, hstep]
        exact Finset.le_sup (f := fun d ↦
          exactValSearch 2 10 ((D : Multiset ℕ).erase d) 0 (initialPartialSum 10 d))
          (Finset.mem_filter.mpr ⟨hd, h2d⟩)
      · simp [hmod]
  rw [hsup, ← listMax_eq_sup _ D (D : Multiset ℕ).toFinset (fun d ↦ by simp)]
  exact h

private lemma fixedDigitFamily_ten_mem_of_digits {ν : ℕ → ℕ} {x : ℕ} {L : List ℕ}
    (hx : Nat.ofDigits 10 L = x) (hL : L ≠ [])
    (hdig : ∀ d ∈ L, 1 ≤ d ∧ d < 10)
    (hcnt : ∀ d, 2 ≤ d → d < 10 → L.count d = ν d) :
    x ∈ FixedDigitFamily 10 ν := by
  rw [← hx]
  exact ofDigits_mem_fixedDigitFamily (by decide) hL hdig hcnt

/-! ### 2. Multiplicity Functions for the Four Table Multisets -/

/-- Multiplicity function for the exceptional-digit multiset `{4, 4, 7}`. -/
def mult447 : ℕ → ℕ
  | 4 => 2
  | 7 => 1
  | _ => 0

/-- Definitional equality for `mult447`. -/
theorem mult447_def (d : ℕ) :
    mult447 d = match d with | 4 => 2 | 7 => 1 | _ => 0 := by
  rfl

/-- Multiplicity function for the exceptional-digit multiset `{2, 7, 8}`. -/
def mult278 : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 8 => 1
  | _ => 0

/-- Definitional equality for `mult278`. -/
theorem mult278_def (d : ℕ) :
    mult278 d = match d with | 2 => 1 | 7 => 1 | 8 => 1 | _ => 0 := by
  rfl

/-- Multiplicity function for the exceptional-digit multiset `{2, 2, 4, 7}`. -/
def mult2247 : ℕ → ℕ
  | 2 => 2
  | 4 => 1
  | 7 => 1
  | _ => 0

/-- Definitional equality for `mult2247`. -/
theorem mult2247_def (d : ℕ) :
    mult2247 d = match d with | 2 => 2 | 4 => 1 | 7 => 1 | _ => 0 := by
  rfl

/-- Multiplicity function for the exceptional-digit multiset `{2, 2, 2, 2, 7}`. -/
def mult22227 : ℕ → ℕ
  | 2 => 4
  | 7 => 1
  | _ => 0

/-- Definitional equality for `mult22227`. -/
theorem mult22227_def (d : ℕ) :
    mult22227 d = match d with | 2 => 4 | 7 => 1 | _ => 0 := by
  rfl

private lemma exceptionalMultiset_mult447 :
    exceptionalMultiset 10 mult447 = ([4, 4, 7] : Multiset ℕ) := by
  ext d
  rw [count_exceptionalMultiset]
  rcases eq_or_ne d 4 with rfl | h4
  · decide
  rcases eq_or_ne d 7 with rfl | h7
  · decide
  have h1 : mult447 d = 0 := by
    rw [mult447_def]
    split <;> simp_all
  have h2 : ([4, 4, 7] : Multiset ℕ).count d = 0 := by
    simp [h4, h7]
  rw [h1, h2]
  simp

private lemma exceptionalMultiset_mult278 :
    exceptionalMultiset 10 mult278 = ([2, 7, 8] : Multiset ℕ) := by
  ext d
  rw [count_exceptionalMultiset]
  rcases eq_or_ne d 2 with rfl | h2
  · decide
  rcases eq_or_ne d 7 with rfl | h7
  · decide
  rcases eq_or_ne d 8 with rfl | h8
  · decide
  have h1 : mult278 d = 0 := by
    rw [mult278_def]
    split <;> simp_all
  have h2 : ([2, 7, 8] : Multiset ℕ).count d = 0 := by
    simp [h2, h7, h8]
  rw [h1, h2]
  simp

private lemma exceptionalMultiset_mult2247 :
    exceptionalMultiset 10 mult2247 = ([2, 2, 4, 7] : Multiset ℕ) := by
  ext d
  rw [count_exceptionalMultiset]
  rcases eq_or_ne d 2 with rfl | h2
  · decide
  rcases eq_or_ne d 4 with rfl | h4
  · decide
  rcases eq_or_ne d 7 with rfl | h7
  · decide
  have h1 : mult2247 d = 0 := by
    rw [mult2247_def]
    split <;> simp_all
  have h2 : ([2, 2, 4, 7] : Multiset ℕ).count d = 0 := by
    simp [h2, h4, h7]
  rw [h1, h2]
  simp

private lemma exceptionalMultiset_mult22227 :
    exceptionalMultiset 10 mult22227 = ([2, 2, 2, 2, 7] : Multiset ℕ) := by
  ext d
  rw [count_exceptionalMultiset]
  rcases eq_or_ne d 2 with rfl | h2
  · decide
  rcases eq_or_ne d 7 with rfl | h7
  · decide
  have h1 : mult22227 d = 0 := by
    rw [mult22227_def]
    split <;> simp_all
  have h2 : ([2, 2, 2, 2, 7] : Multiset ℕ).count d = 0 := by
    simp [h2, h7]
  rw [h1, h2]
  simp

/-! ### 3. Worked Trace for `𝒟 = {4, 4, 7}` -/

/-- Exact intermediate partial sums and `2`-adic valuations along the worked trace for
`𝒟 = {4, 4, 7}` in base `10` with `p = 2`. -/
theorem worked_trace_447 :
    padicValNat 2 10 = 1 ∧
      initialPartialSum 10 4 = 26 ∧
      padicValNat 2 26 = 1 ∧
      26 + 9 * (4 - 1) * 10 = 296 ∧
      padicValNat 2 296 = 3 ∧
      26 + 9 * (7 - 1) * 10 = 566 ∧
      padicValNat 2 566 = 1 ∧
      296 + 54 * 10 ^ 2 = 5696 ∧
      padicValNat 2 5696 = 6 ∧
      296 + 54 * 10 ^ 3 = 54296 ∧
      padicValNat 2 54296 = 3 ∧
      5696 + 10 ^ 3 = 6696 ∧
      padicValNat 2 6696 = 3 ∧
      5696 + 10 ^ 4 = 15696 ∧
      padicValNat 2 15696 = 4 ∧
      5696 + 10 ^ 5 = 105696 ∧
      padicValNat 2 105696 = 5 ∧
      5696 + 10 ^ 6 = 1005696 ∧
      padicValNat 2 1005696 = 7 ∧
      1005696 = 9 * 111744 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact padicValNat_two_eq_of_mul_odd (q := 5) (v := 1) rfl rfl
  · rw [initialPartialSum_def]
  · exact padicValNat_two_eq_of_mul_odd (q := 13) (v := 1) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 37) (v := 3) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 283) (v := 1) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 89) (v := 6) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 6787) (v := 3) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 837) (v := 3) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 981) (v := 4) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 3303) (v := 5) rfl rfl
  · norm_num
  · exact padicValNat_two_eq_of_mul_odd (q := 7857) (v := 7) rfl rfl
  · norm_num

/-- Exact evaluation of the intermediate and initial recursive search states for `{4, 4, 7}`. -/
theorem exactValSearch_447 :
    exactValSearch 2 10 0 2 5696 = 7 ∧
      exactValSearch 2 10 ([7] : Multiset ℕ) 1 296 = 7 ∧
      exactValSearch 2 10 ([4, 7] : Multiset ℕ) 0 26 = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact exactValSearch_two_ten_eq [] 2 5696 7 (by decide)
  · exact exactValSearch_two_ten_eq [7] 1 296 7 (by decide)
  · exact exactValSearch_two_ten_eq [4, 7] 0 26 7 (by decide)

/-! ### 4. Four-Row Table of Exact Maxima and Maximizing Witnesses -/

/-- Exact value `exactMaxVal 2 10 mult447 = 7` for `𝒟 = {4, 4, 7}`. -/
theorem exactMaxVal_mult447 : exactMaxVal 2 10 mult447 = 7 :=
  exactMaxVal_two_ten_eq mult447 [4, 4, 7] exceptionalMultiset_mult447 7 (by decide)

/-- The maximum `2`-adic valuation on `FixedDigitFamily 10 mult447` is `7`. -/
theorem isGreatest_padicValNat_mult447 :
    IsGreatest ((padicValNat 2) '' FixedDigitFamily 10 mult447) 7 := by
  rw [← exactMaxVal_mult447]
  exact isGreatest_padicValNat_exactMaxVal Nat.prime_two (by decide) (by decide) mult447

/-- Maximizing integer `111744 = 3 ^ 2 * 97 * 2 ^ 7` for `𝒟 = {4, 4, 7}`. -/
theorem witness_111744 :
    111744 ∈ FixedDigitFamily 10 mult447 ∧
      padicValNat 2 111744 = 7 ∧
      111744 = 3 ^ 2 * 97 * 2 ^ 7 := by
  refine ⟨?_, ?_, ?_⟩
  · refine fixedDigitFamily_ten_mem_of_digits (L := [4, 4, 7, 1, 1, 1]) (by decide)
      (by simp) (by decide) ?_
    intro d hd1 hd2
    interval_cases d <;> decide
  · exact padicValNat_two_eq_of_mul_odd (q := 3 ^ 2 * 97) (v := 7) (by norm_num) (by norm_num)
  · norm_num

/-- Exact value `exactMaxVal 2 10 mult278 = 9` for `𝒟 = {2, 7, 8}`. -/
theorem exactMaxVal_mult278 : exactMaxVal 2 10 mult278 = 9 :=
  exactMaxVal_two_ten_eq mult278 [2, 7, 8] exceptionalMultiset_mult278 9 (by decide)

/-- The maximum `2`-adic valuation on `FixedDigitFamily 10 mult278` is `9`. -/
theorem isGreatest_padicValNat_mult278 :
    IsGreatest ((padicValNat 2) '' FixedDigitFamily 10 mult278) 9 := by
  rw [← exactMaxVal_mult278]
  exact isGreatest_padicValNat_exactMaxVal Nat.prime_two (by decide) (by decide) mult278

/-- Maximizing integer `1178112 = 3 * 13 * 59 * 2 ^ 9` for `𝒟 = {2, 7, 8}`. -/
theorem witness_1178112 :
    1178112 ∈ FixedDigitFamily 10 mult278 ∧
      padicValNat 2 1178112 = 9 ∧
      1178112 = 3 * 13 * 59 * 2 ^ 9 := by
  refine ⟨?_, ?_, ?_⟩
  · refine fixedDigitFamily_ten_mem_of_digits (L := [2, 1, 1, 8, 7, 1, 1]) (by decide)
      (by simp) (by decide) ?_
    intro d hd1 hd2
    interval_cases d <;> decide
  · exact padicValNat_two_eq_of_mul_odd (q := 3 * 13 * 59) (v := 9) (by norm_num) (by norm_num)
  · norm_num

/-- Exact value `exactMaxVal 2 10 mult2247 = 15` for `𝒟 = {2, 2, 4, 7}`. -/
theorem exactMaxVal_mult2247 : exactMaxVal 2 10 mult2247 = 15 :=
  exactMaxVal_two_ten_eq mult2247 [2, 2, 4, 7] exceptionalMultiset_mult2247 15 (by decide)

/-- The maximum `2`-adic valuation on `FixedDigitFamily 10 mult2247` is `15`. -/
theorem isGreatest_padicValNat_mult2247 :
    IsGreatest ((padicValNat 2) '' FixedDigitFamily 10 mult2247) 15 := by
  rw [← exactMaxVal_mult2247]
  exact isGreatest_padicValNat_exactMaxVal Nat.prime_two (by decide) (by decide) mult2247

/-- Maximizing integer `211111411712 = 17 * 378977 * 2 ^ 15` for `𝒟 = {2, 2, 4, 7}`. -/
theorem witness_211111411712 :
    211111411712 ∈ FixedDigitFamily 10 mult2247 ∧
      padicValNat 2 211111411712 = 15 ∧
      211111411712 = 17 * 378977 * 2 ^ 15 := by
  refine ⟨?_, ?_, ?_⟩
  · refine fixedDigitFamily_ten_mem_of_digits
      (L := [2, 1, 7, 1, 1, 4, 1, 1, 1, 1, 1, 2]) (by decide) (by simp) (by decide) ?_
    intro d hd1 hd2
    interval_cases d <;> decide
  · exact padicValNat_two_eq_of_mul_odd (q := 17 * 378977) (v := 15) (by norm_num) (by norm_num)
  · norm_num

/-- Exact value `exactMaxVal 2 10 mult22227 = 13` for `𝒟 = {2, 2, 2, 2, 7}`. -/
theorem exactMaxVal_mult22227 : exactMaxVal 2 10 mult22227 = 13 :=
  exactMaxVal_two_ten_eq mult22227 [2, 2, 2, 2, 7] exceptionalMultiset_mult22227 13 (by decide)

/-- The maximum `2`-adic valuation on `FixedDigitFamily 10 mult22227` is `13`. -/
theorem isGreatest_padicValNat_mult22227 :
    IsGreatest ((padicValNat 2) '' FixedDigitFamily 10 mult22227) 13 := by
  rw [← exactMaxVal_mult22227]
  exact isGreatest_padicValNat_exactMaxVal Nat.prime_two (by decide) (by decide) mult22227

/-- Maximizing integer `172122112 = 21011 * 2 ^ 13` for `𝒟 = {2, 2, 2, 2, 7}`. -/
theorem witness_172122112 :
    172122112 ∈ FixedDigitFamily 10 mult22227 ∧
      padicValNat 2 172122112 = 13 ∧
      172122112 = 21011 * 2 ^ 13 := by
  refine ⟨?_, ?_, ?_⟩
  · refine fixedDigitFamily_ten_mem_of_digits
      (L := [2, 1, 1, 2, 2, 1, 2, 7, 1]) (by decide) (by simp) (by decide) ?_
    intro d hd1 hd2
    interval_cases d <;> decide
  · exact padicValNat_two_eq_of_mul_odd (q := 21011) (v := 13) (by norm_num) (by norm_num)
  · norm_num

end Papers.arxiv_2608_27802
