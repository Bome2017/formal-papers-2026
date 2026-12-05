module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Removing $m$ from $m$-pile
   Divisor Nim", arXiv:2610.06925 (v1), https://arxiv.org/abs/2610.06925. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06925.Periods

/-!
# Explicit Common Periods, Prime Divisor Pool, and Worked Examples

This module formalizes Section 3.3--3.6 of the paper, constructing an explicit common eventual
period `T_0(h_max) * K(h_max) ^ s(A)` for all recursive successor layers, proving the finite
prime-divisor pool `p ≤ N_max(h_max)`, specializing Theorem `thm:period` to `leastEventualPeriod`,
and verifying concrete evaluations (`g(1^k, n)`, `g(2, 3)`, `g(2, 4)`, `g(2, 3, n)`) and the
period comparison example for `A = {2, 3}`.

## Main declarations

- `Papers.«arxiv-2610.06925».maxBlockCount`, `Papers.«arxiv-2610.06925».layerMultiplier`,
  `Papers.«arxiv-2610.06925».baseCommonPeriod`, `Papers.«arxiv-2610.06925».stoneLayerBound`:
  uniform layer constants `N_max`, `K(h_max)`, `T_0(h_max)`, and `s(A) = A.sum - 1`
  (`\label{tab:commonmultipliers}`, `\label{tab:periodlayers}`).
- `Papers.«arxiv-2610.06925».common_period_next_layer`: one-layer induction step
  `\label{lem:commonlayer}`.
- `Papers.«arxiv-2610.06925».explicit_eventualPeriod`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_dvd_explicit`: explicit eventual period and
  divisibility bound `\label{prop:explicitperiod,eq:explicitperiod,eq:explicitdivisibility}`.
- `Papers.«arxiv-2610.06925».leastEventualPeriod_isEventualPeriod`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_le_fine_self`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_le_separated_self`: unconditional specialization
  of Theorem `thm:period` using `leastEventualPeriod` on all valid nonempty boards.
- `Papers.«arxiv-2610.06925».prime_le_maxBlockCount_of_dvd_leastEventualPeriod`: prime-factor
  pool `\label{cor:primepool}`.
- `Papers.«arxiv-2610.06925».leastEventualPeriod_replicate_one`: exact period `2` for
  `Multiset.replicate k 1` (`k ≥ 1`).
- `Papers.«arxiv-2610.06925».grundy_two_three`, `Papers.«arxiv-2610.06925».grundy_two_four`,
  `Papers.«arxiv-2610.06925».grundy_two_three_pair`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_two_three`,
  `Papers.«arxiv-2610.06925».present_bound_two_three_example`: concrete evaluations and the
  `24` vs `19,765,032` comparison (`\label{tab:periods}`).

## Source correspondence

- `Removing_m_from_m_Pile_Divisor_Nim.tex` (`arXiv:2610.06925v1`):
  - `\label{tab:commonmultipliers}`, `\label{lem:commonlayer}`: `maxBlockCount`, `layerMultiplier`,
    `common_period_next_layer`.
  - `\label{tab:periodlayers}`, `\label{prop:explicitperiod}`, `\label{eq:explicitperiod}`,
    `\label{eq:explicitdivisibility}`: `baseCommonPeriod`, `stoneLayerBound`,
    `explicit_eventualPeriod`, `leastEventualPeriod_dvd_explicit`,
    `leastEventualPeriod_isEventualPeriod`, `leastEventualPeriod_le_fine_self`,
    `leastEventualPeriod_le_separated_self`.
  - `\label{cor:primepool}`: `prime_le_maxBlockCount_of_dvd_leastEventualPeriod`.
  - `\label{sec:periods}`, `\label{tab:periods}`: `leastEventualPeriod_replicate_one`,
    `grundy_two_three`, `grundy_two_four`, `grundy_two_three_pair`,
    `leastEventualPeriod_two_three`, `present_bound_two_three_example`.
-/

public section

namespace Papers.arxiv_2610_06925

open Finset

private lemma add_singleton_erase (B : Multiset ℕ) (h : ℕ) : (B + {h}).erase h = B := by
  rw [add_comm]
  exact Multiset.erase_cons_head h B

private lemma mem_le_sum {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : h ≤ P.sum := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  simp

private lemma gcd_le_minHeap {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0) :
    A.gcd ≤ minHeap A :=
  Nat.le_of_dvd (minHeap_pos hA hAne) (Multiset.gcd_dvd (minHeap_mem hAne))

private lemma filter_heapDepth_singleton_pos {h k : ℕ} (hk : heapDepth h = k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {h} := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = h ::ₘ 0
  rw [Multiset.filter_cons_of_pos (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

private lemma filter_heapDepth_singleton_neg {h k : ℕ} (hk : heapDepth h ≠ k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = 0 := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = 0
  rw [Multiset.filter_cons_of_neg (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

private lemma heapDepth_two : heapDepth 2 = 1 := by
  rw [← pow_one 2, heapDepth_def, Nat.padicValNat_def, multiplicity_pow_self (by decide)
    (by decide)]

private lemma isValidBoard_pair (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsValidBoard ({a, b} : Multiset ℕ) := by
  simp only [isValidBoard_iff, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  rintro x (rfl | rfl) <;> omega

private lemma isValidBoard_triple (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsValidBoard ({a, b, c} : Multiset ℕ) := by
  simp only [isValidBoard_iff, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  rintro x (rfl | rfl | rfl) <;> omega

private lemma minDepthCount_two_pair_eq_two {n : ℕ} (hn : heapDepth n = 1) :
    minDepthCount ({2, n} : Multiset ℕ) = 2 := by
  have hm : minDepth ({2, n} : Multiset ℕ) = 1 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq heapDepth_two)
      ((le_minDepth_iff (by simp)).mpr fun x hx ↦ ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact heapDepth_two.ge
    · exact hn.ge
  have hpair : ({2, n} : Multiset ℕ) = {2} + {n} := rfl
  rw [minDepthCount_def, hm, hpair, Multiset.filter_add, Multiset.card_add,
    filter_heapDepth_singleton_pos heapDepth_two, filter_heapDepth_singleton_pos hn,
    Multiset.card_singleton, Multiset.card_singleton]

private lemma minDepthCount_two_two_n_eq_two {n : ℕ} (hn : 2 ≤ heapDepth n) :
    minDepthCount ({2, 2, n} : Multiset ℕ) = 2 := by
  have hm : minDepth ({2, 2, n} : Multiset ℕ) = 1 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq heapDepth_two)
      ((le_minDepth_iff (by simp)).mpr fun x hx ↦ ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact heapDepth_two.ge
    · exact heapDepth_two.ge
    · omega
  have hne : heapDepth n ≠ 1 := by omega
  have htri : ({2, 2, n} : Multiset ℕ) = {2} + {2} + {n} := rfl
  rw [minDepthCount_def, hm, htri, Multiset.filter_add, Multiset.filter_add,
    Multiset.card_add, Multiset.card_add, filter_heapDepth_singleton_pos heapDepth_two,
    filter_heapDepth_singleton_neg hne, Multiset.card_singleton, Multiset.card_zero]

/-! ### 1. Common-period construction and explicit prime pool -/

/-- Block-count bound `N_max(h_max) = (C(h_max) + 1) ^ h_max` (`\label{tab:commonmultipliers}`). -/
def maxBlockCount (hmax : ℕ) : ℕ :=
  (sgCeiling hmax + 1) ^ hmax

/-- Definitional unfolding of `maxBlockCount`. -/
lemma maxBlockCount_def (hmax : ℕ) : maxBlockCount hmax = (sgCeiling hmax + 1) ^ hmax := (rfl)

/-- Layer multiplier `K(h_max) = lcmUpto (N_max(h_max))` (`\label{tab:commonmultipliers}`). -/
def layerMultiplier (hmax : ℕ) : ℕ :=
  Nat.lcmUpto (maxBlockCount hmax)

/-- Definitional unfolding of `layerMultiplier`. -/
lemma layerMultiplier_def (hmax : ℕ) :
    layerMultiplier hmax = Nat.lcmUpto (maxBlockCount hmax) := (rfl)

/-- Base common period `T_0(h_max) = lcm(2, lcmUpto h_max)` (`\label{tab:periodlayers}`). -/
def baseCommonPeriod (hmax : ℕ) : ℕ :=
  Nat.lcm 2 (Nat.lcmUpto hmax)

/-- Definitional unfolding of `baseCommonPeriod`. -/
lemma baseCommonPeriod_def (hmax : ℕ) :
    baseCommonPeriod hmax = Nat.lcm 2 (Nat.lcmUpto hmax) := (rfl)

/-- Stone layer bound `s(A) = A.sum - 1` (`\label{tab:periodlayers}`). -/
def stoneLayerBound (A : Multiset ℕ) : ℕ :=
  A.sum - 1

/-- Definitional unfolding of `stoneLayerBound`. -/
lemma stoneLayerBound_def (A : Multiset ℕ) : stoneLayerBound A = A.sum - 1 := (rfl)

/-- `max 2 hmax ≤ maxBlockCount hmax` when `1 ≤ hmax`. -/
theorem max_two_le_maxBlockCount {hmax : ℕ} (hh : 1 ≤ hmax) :
    max 2 hmax ≤ maxBlockCount hmax := by
  rw [maxBlockCount_def, sgCeiling_def]
  have hbase : 2 * hmax + 1 ≤ 2 * hmax + Nat.log 2 hmax + 1 := by omega
  have hpow : 2 * hmax + 1 ≤ (2 * hmax + Nat.log 2 hmax + 1) ^ hmax :=
    le_trans hbase (Nat.le_self_pow (by omega) _)
  omega

/-- `baseCommonPeriod hmax ∣ layerMultiplier hmax` for `1 ≤ hmax`. -/
theorem baseCommonPeriod_dvd_layerMultiplier {hmax : ℕ} (hh : 1 ≤ hmax) :
    baseCommonPeriod hmax ∣ layerMultiplier hmax := by
  rw [baseCommonPeriod_def, layerMultiplier_def]
  have hmax2 := max_two_le_maxBlockCount hh
  exact Nat.lcm_dvd (Nat.dvd_lcmUpto (by decide) (by omega))
    (Nat.lcmUpto_dvd_lcmUpto (by omega))

/-- **One common period for the next layer** (`\label{lem:commonlayer}`): if every heap of valid
nonempty `A` is `≤ hmax`, `T` is a positive multiple of `lcmUpto hmax`, and `T` is an eventual
period of every nonempty direct fixed-heap successor of `A`, then `T * K(hmax)` is an eventual
period of `A`. -/
theorem common_period_next_layer {A : Multiset ℕ} {hmax T : ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) (hmax_ge : maxHeap A ≤ hmax) (hT0 : 0 < T)
    (hT_dvd : Nat.lcmUpto hmax ∣ T)
    (hsucc : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) T) :
    IsEventualPeriod (attachedGrundySeq A) (T * layerMultiplier hmax) := by
  have hmin_le : minHeap A ≤ hmax := (minHeap_le_maxHeap A).trans hmax_ge
  have hleg : legalityShift A ∣ T :=
    (legalityShift_dvd_lcmUpto A).trans ((Nat.lcmUpto_dvd_lcmUpto hmin_le).trans hT_dvd)
  obtain ⟨q, hq1, hqle, hp⟩ := exists_eventualPeriod_mul hA hAne hT0 hleg hsucc
  have hq_max : q ≤ maxBlockCount hmax := by
    refine hqle.trans ?_
    rw [maxBlockCount_def]
    calc (sgCeiling (minHeap A) + 1) ^ A.gcd
        ≤ (sgCeiling hmax + 1) ^ A.gcd :=
            Nat.pow_le_pow_left (Nat.add_le_add_right (sgCeiling_mono hmin_le) 1) _
      _ ≤ (sgCeiling hmax + 1) ^ hmax :=
            Nat.pow_le_pow_right (Nat.succ_pos _) ((gcd_le_minHeap hA hAne).trans hmin_le)
  have hqdvd : q ∣ layerMultiplier hmax := Nat.dvd_lcmUpto hq1 hq_max
  have hKpos : 0 < layerMultiplier hmax := Nat.lcmUpto_pos _
  refine hp.of_dvd (Nat.mul_pos hT0 hKpos) ?_
  rw [mul_comm q T]
  exact Nat.mul_dvd_mul_left T hqdvd

private lemma attachedGrundySeq_one_period :
    IsEventualPeriod (attachedGrundySeq ({1} : Multiset ℕ)) 2 := by
  refine isEventualPeriod_iff.mpr ⟨by decide, 1, fun t ↦ ?_⟩
  have h1 : 1 ≤ 1 + t := by omega
  have h2 : 1 ≤ 1 + 2 + t := by omega
  have hne1 : 1 + t ≠ 0 := by omega
  have hne2 : 1 + 2 + t ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachedGrundySeq_def, attachHeap_of_ne_zero _ hne1,
    attachHeap_of_ne_zero _ hne2]
  have hpair1 : ({1} + {1 + t} : Multiset ℕ) = {1, 1 + t} := rfl
  have hpair2 : ({1} + {1 + 2 + t} : Multiset ℕ) = {1, 1 + 2 + t} := rfl
  rw [hpair1, hpair2, grundy_one_pair (1 + t) h1, grundy_one_pair (1 + 2 + t) h2]
  have hev : Even (1 + 2 + t) ↔ Even (1 + t) := by
    constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m - 1, by omega⟩; exact ⟨m + 1, by omega⟩]
  simp [hev]

private lemma eq_singleton_one_of_sum_eq_one {A : Multiset ℕ} (hA : IsValidBoard A)
    (hsum : A.sum = 1) : A = {1} := by
  have hAne : A ≠ 0 := by
    rintro rfl
    simp at hsum
  obtain ⟨h, hh⟩ := Multiset.exists_mem_of_ne_zero hAne
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  have hh1 : 1 ≤ h := (isValidBoard_iff.mp hA) h (Multiset.mem_cons_self h B)
  rw [Multiset.sum_cons] at hsum
  have hBsum : B.sum = 0 := by omega
  have hB0 : B = 0 := by
    by_contra hBne
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hBne
    have hy0 := (isValidBoard_iff.mp hA) y (Multiset.mem_cons_of_mem hy)
    have := mem_le_sum hy
    omega
  subst hB0
  have hh_eq : h = 1 := by omega
  subst hh_eq
  simp

private lemma explicit_eventualPeriod_aux (hmax : ℕ) :
    ∀ n : ℕ, ∀ A : Multiset ℕ, A.sum = n → IsValidBoard A → A ≠ 0 → maxHeap A ≤ hmax →
      IsEventualPeriod (attachedGrundySeq A)
        (baseCommonPeriod hmax * layerMultiplier hmax ^ stoneLayerBound A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hsum hA hAne hmax_le
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain ⟨h, hh⟩ := Multiset.exists_mem_of_ne_zero hAne
      have hh1 : 1 ≤ h := (isValidBoard_iff.mp hA) h hh
      have := mem_le_sum hh
      omega
    · rw [eq_singleton_one_of_sum_eq_one hA hsum, stoneLayerBound_def]
      simp only [Multiset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
      have hTpos : 0 < baseCommonPeriod hmax := Nat.lcm_pos (by decide) (Nat.lcmUpto_pos hmax)
      exact attachedGrundySeq_one_period.of_dvd hTpos (Nat.dvd_lcm_left _ _)
    · have hs_pos : 1 ≤ stoneLayerBound A := by rw [stoneLayerBound_def]; omega
      set T := baseCommonPeriod hmax * layerMultiplier hmax ^ (stoneLayerBound A - 1)
      have hTpos : 0 < T :=
        Nat.mul_pos (Nat.lcm_pos (by decide) (Nat.lcmUpto_pos hmax))
          (pow_pos (Nat.lcmUpto_pos _) _)
      have hTdvd : Nat.lcmUpto hmax ∣ T :=
        (Nat.dvd_lcm_right 2 (Nat.lcmUpto hmax)).trans (dvd_mul_right _ _)
      have hsucc : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) T := by
        intro Q hQ
        rw [mem_nonemptyDirectSuccs_iff, divisorNimDigraph_adj_iff] at hQ
        rcases hQ with ⟨⟨d, hstep⟩, hQne⟩
        have hQ : IsValidBoard Q := hA.of_fixedStep hstep
        have hQsum_lt : Q.sum < n := hsum ▸ sum_lt_of_fixedStep hstep
        have hQmax : maxHeap Q ≤ hmax := (maxHeap_le_of_fixedStep hstep).trans hmax_le
        have hQper := ih Q.sum hQsum_lt Q rfl hQ hQne hQmax
        have hsQ_le : stoneLayerBound Q ≤ stoneLayerBound A - 1 := by
          obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hQne
          have hy1 : 1 ≤ y := (isValidBoard_iff.mp hQ) y hy
          have := mem_le_sum hy
          rw [stoneLayerBound_def, stoneLayerBound_def]
          omega
        refine hQper.of_dvd hTpos ?_
        exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hsQ_le)
      have hres := common_period_next_layer hA hAne hmax_le hTpos hTdvd hsucc
      have hpow_eq : T * layerMultiplier hmax =
          baseCommonPeriod hmax * layerMultiplier hmax ^ stoneLayerBound A := by
        dsimp [T]
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs_pos]
      rwa [hpow_eq] at hres

/-- **Explicit eventual period without successor periods**
(`\label{prop:explicitperiod,eq:explicitperiod}`): for every valid nonempty fixed board `A` with
`maxHeap A ≤ hmax`, `T_0(hmax) * K(hmax) ^ s(A)` is an eventual period of `n ↦ g(A, n)`. -/
theorem explicit_eventualPeriod {A : Multiset ℕ} {hmax : ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hmax_le : maxHeap A ≤ hmax) :
    IsEventualPeriod (attachedGrundySeq A)
      (baseCommonPeriod hmax * layerMultiplier hmax ^ stoneLayerBound A) :=
  explicit_eventualPeriod_aux hmax A.sum A rfl hA hAne hmax_le

/-- **Explicit divisibility bound** (`\label{prop:explicitperiod,eq:explicitdivisibility}`):
for every valid nonempty `A` with `maxHeap A ≤ hmax`, `leastEventualPeriod A` divides
`T_0(hmax) * K(hmax) ^ s(A)`. -/
theorem leastEventualPeriod_dvd_explicit {A : Multiset ℕ} {hmax : ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) (hmax_le : maxHeap A ≤ hmax) :
    leastEventualPeriod A ∣ baseCommonPeriod hmax * layerMultiplier hmax ^ stoneLayerBound A :=
  leastEventualPeriod_dvd (explicit_eventualPeriod hA hAne hmax_le)

/-- Every valid nonempty fixed board `A` has `leastEventualPeriod A` as an eventual period of
`n ↦ g(A, n)`. -/
theorem leastEventualPeriod_isEventualPeriod {A : Multiset ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) :
    IsEventualPeriod (attachedGrundySeq A) (leastEventualPeriod A) :=
  (leastEventualPeriod_spec ⟨_, explicit_eventualPeriod hA hAne le_rfl⟩).1

/-- Unconditional fine bound of Theorem `thm:period` (`\label{eq:periodfine}`) using each
successor's own `leastEventualPeriod`. -/
theorem leastEventualPeriod_le_fine_self {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0) :
    leastEventualPeriod A ≤
      comparisonSpacing A leastEventualPeriod * (sgCeiling (minHeap A) + 1) ^ A.gcd := by
  refine leastEventualPeriod_le_fine hA hAne leastEventualPeriod fun Q hQ ↦ ?_
  rw [mem_nonemptyDirectSuccs_iff] at hQ
  exact leastEventualPeriod_isEventualPeriod (hA.of_adj hQ.1) hQ.2

/-- Unconditional separated bound of Theorem `thm:period` (`\label{eq:periodseparated}`) using
each successor's own `leastEventualPeriod`. -/
theorem leastEventualPeriod_le_separated_self {A : Multiset ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) :
    leastEventualPeriod A ≤
      (nonemptyDirectSuccs A).lcm leastEventualPeriod *
        (Nat.lcmUpto (minHeap A) * (sgCeiling (minHeap A) + 1) ^ minHeap A) := by
  refine leastEventualPeriod_le_separated hA hAne leastEventualPeriod fun Q hQ ↦ ?_
  rw [mem_nonemptyDirectSuccs_iff] at hQ
  exact leastEventualPeriod_isEventualPeriod (hA.of_adj hQ.1) hQ.2

/-- **Fixed set of possible prime divisors** (`\label{cor:primepool}`): for any valid nonempty
fixed board `A` with `maxHeap A ≤ hmax`, every prime divisor `p` of `leastEventualPeriod A`
satisfies `p ≤ N_max(hmax) = (C(hmax) + 1) ^ hmax`, independently of heap count. -/
theorem prime_le_maxBlockCount_of_dvd_leastEventualPeriod {A : Multiset ℕ} {hmax p : ℕ}
    (hA : IsValidBoard A) (hAne : A ≠ 0) (hmax_le : maxHeap A ≤ hmax) (hp : p.Prime)
    (hdvd : p ∣ leastEventualPeriod A) : p ≤ maxBlockCount hmax := by
  have hhmax : 1 ≤ hmax := (maxHeap_pos hA hAne).trans_le hmax_le
  have hdvd1 := hdvd.trans (leastEventualPeriod_dvd_explicit hA hAne hmax_le)
  have hdvd2 : p ∣ layerMultiplier hmax ^ (stoneLayerBound A + 1) := by
    refine hdvd1.trans ?_
    rw [pow_succ']
    exact Nat.mul_dvd_mul_right (baseCommonPeriod_dvd_layerMultiplier hhmax)
      (layerMultiplier hmax ^ stoneLayerBound A)
  have hdvdK : p ∣ Nat.lcmUpto (maxBlockCount hmax) := by
    rw [← layerMultiplier_def hmax]
    exact hp.dvd_of_dvd_pow hdvd2
  exact hp.dvd_lcmUpto_iff.mp hdvdK

/-! ### 2. Worked examples (`g(1^k, n)`, `g(2, 3)`, `g(2, 4)`, `g(2, 3, n)`) -/

private lemma leastEventualPeriod_eq_two_of_parity {A : Multiset ℕ} {a b : ℕ} (hab : a ≠ b)
    (hval : ∀ n : ℕ, 1 ≤ n → attachedGrundySeq A n = if Even n then a else b) :
    leastEventualPeriod A = 2 := by
  have hper : IsEventualPeriod (attachedGrundySeq A) 2 := by
    refine isEventualPeriod_iff.mpr ⟨by decide, 1, fun t ↦ ?_⟩
    rw [hval (1 + t) (by omega), hval (1 + 2 + t) (by omega)]
    have hev : Even (1 + 2 + t) ↔ Even (1 + t) := by
      constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m - 1, by omega⟩; exact ⟨m + 1, by omega⟩]
    simp only [hev]
  obtain ⟨h1, h2⟩ := leastEventualPeriod_spec ⟨2, hper⟩
  have hdvd : leastEventualPeriod A ∣ 2 := h2 2 hper
  have hpos : 0 < leastEventualPeriod A := (isEventualPeriod_iff.mp h1).1
  have hle := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : leastEventualPeriod A = 1 ∨ leastEventualPeriod A = 2) with h_1 | h_2
  · rw [h_1] at h1
    rcases isEventualPeriod_iff.mp h1 with ⟨_, n₀, htail⟩
    have hneq := htail 1
    rw [hval (n₀ + 1) (by omega), hval (n₀ + 1 + 1) (by omega)] at hneq
    by_cases hev : Even (n₀ + 1)
    · have hnot : ¬ Even (n₀ + 1 + 1) := by obtain ⟨m, hm⟩ := hev; intro ⟨c, hc⟩; omega
      simp only [eq_true hev, eq_false hnot, ↓reduceIte] at hneq
      exact absurd hneq hab
    · have hev' : Even (n₀ + 1 + 1) := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨m + 1, by omega⟩
      simp only [eq_false hev, eq_true hev', ↓reduceIte] at hneq
      exact absurd hneq.symm hab
  · exact h_2

private lemma oddHeapCount_replicate_one (k : ℕ) :
    oddHeapCount (Multiset.replicate k 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, oddHeapCount_add,
      oddHeapCount_singleton, ih]
    simp only [eq_true (by decide : Odd (1 : ℕ)), ↓reduceIte]
    omega

/-- For any number `k ≥ 1` of fixed heaps of size `1`, `leastEventualPeriod (replicate k 1) = 2`,
illustrating in Section 3.5 that growing `s(A)` need not increase the actual period. -/
theorem leastEventualPeriod_replicate_one {k : ℕ} (hk : 1 ≤ k) :
    leastEventualPeriod (Multiset.replicate k 1) = 2 := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · refine leastEventualPeriod_eq_two_of_parity (a := 1) (b := 0) (by decide) fun n hn ↦ ?_
    have hne : n ≠ 0 := by omega
    rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
    have hpair : (Multiset.replicate 1 1 + {n} : Multiset ℕ) = {1, n} := rfl
    rw [hpair, grundy_one_pair n hn]
  · have hrep_odd := oddHeapCount_replicate_one k
    have hrep_val : IsValidBoard (Multiset.replicate k 1) := by
      rw [isValidBoard_iff]
      intro x hx
      rw [(Multiset.mem_replicate.mp hx).2]
      decide
    rcases Nat.even_or_odd k with hevk | hoddk
    · refine leastEventualPeriod_eq_two_of_parity (a := 0) (b := 1) (by decide) fun n hn ↦ ?_
      have hne : n ≠ 0 := by omega
      rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
      have hval : IsValidBoard (Multiset.replicate k 1 + {n}) :=
        isValidBoard_add.mpr ⟨hrep_val, isValidBoard_singleton.mpr hn⟩
      by_cases hevn : Even n
      · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hevn
        simp only [eq_true hevn, ↓reduceIte]
        have hcnt : oddHeapCount (Multiset.replicate k 1 + {n}) = k := by
          rw [oddHeapCount_add, hrep_odd, oddHeapCount_singleton]
          simp only [eq_false hnot, ↓reduceIte, add_zero]
        exact grundy_eq_zero_of_two_le_even_oddHeapCount hval (by omega)
          (by rw [hcnt]; exact hevk)
      · have hoddn : Odd n := Nat.not_even_iff_odd.mp hevn
        simp only [eq_false hevn, ↓reduceIte]
        have hcnt : oddHeapCount (Multiset.replicate k 1 + {n}) = k + 1 := by
          rw [oddHeapCount_add, hrep_odd, oddHeapCount_singleton]
          simp only [eq_true hoddn, ↓reduceIte]
        have hodd_sum : Odd (k + 1) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m, by omega⟩
        exact grundy_eq_one_of_two_le_odd_oddHeapCount hval (by omega)
          (by rw [hcnt]; exact hodd_sum)
    · refine leastEventualPeriod_eq_two_of_parity (a := 1) (b := 0) (by decide) fun n hn ↦ ?_
      have hne : n ≠ 0 := by omega
      rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
      have hval : IsValidBoard (Multiset.replicate k 1 + {n}) :=
        isValidBoard_add.mpr ⟨hrep_val, isValidBoard_singleton.mpr hn⟩
      by_cases hevn : Even n
      · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hevn
        simp only [eq_true hevn, ↓reduceIte]
        have hcnt : oddHeapCount (Multiset.replicate k 1 + {n}) = k := by
          rw [oddHeapCount_add, hrep_odd, oddHeapCount_singleton]
          simp only [eq_false hnot, ↓reduceIte, add_zero]
        exact grundy_eq_one_of_two_le_odd_oddHeapCount hval (by omega)
          (by rw [hcnt]; exact hoddk)
      · have hoddn : Odd n := Nat.not_even_iff_odd.mp hevn
        simp only [eq_false hevn, ↓reduceIte]
        have hcnt : oddHeapCount (Multiset.replicate k 1 + {n}) = k + 1 := by
          rw [oddHeapCount_add, hrep_odd, oddHeapCount_singleton]
          simp only [eq_true hoddn, ↓reduceIte]
        have hev_sum : Even (k + 1) := by obtain ⟨m, hm⟩ := hoddk; exact ⟨m + 1, by omega⟩
        exact grundy_eq_zero_of_two_le_even_oddHeapCount hval (by omega)
          (by rw [hcnt]; exact hev_sum)

private lemma adj_pair_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Q : Multiset ℕ} :
    divisorNimDigraph.Adj ({a, b} : Multiset ℕ) Q ↔
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ d ∣ b ∧
        Q = if d = a then ({b} : Multiset ℕ) else ({a - d, b} : Multiset ℕ)) ∨
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ b ∧ d ∣ a ∧
        Q = if d = b then ({a} : Multiset ℕ) else ({a, b - d} : Multiset ℕ)) := by
  have hpair1 : ({a, b} : Multiset ℕ) = {b} + {a} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hpair2 : ({a, b} : Multiset ℕ) = {a} + {b} := rfl
  constructor
  · intro hadj
    rw [divisorNimDigraph_adj_iff] at hadj
    rcases hadj with ⟨d, hstep⟩
    rw [fixedStep_iff] at hstep
    rcases hstep with ⟨h, B, heq, _, hd1, hdh, hdvd, rfl⟩
    have hmem : h ∈ ({a, b} : Multiset ℕ) :=
      heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have hB : B = {b} := by
        have h1 := congrArg (·.erase h) heq
        rw [hpair1, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inl ⟨d, hd1, hdh, hdvd b (Multiset.mem_singleton_self b), ?_⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · have hB : B = {a} := by
        have h1 := congrArg (·.erase h) heq
        rw [hpair2, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inr ⟨d, hd1, hdh, hdvd a (Multiset.mem_singleton_self a), ?_⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  · rintro (⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩)
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨a, {b}, hpair1, ha, hd1, hda,
        fun y hy ↦ (Multiset.mem_singleton.mp hy) ▸ hdb, ?_⟩⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨b, {a}, hpair2, hb, hd1, hdb,
        fun y hy ↦ (Multiset.mem_singleton.mp hy) ▸ hda, ?_⟩⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

private lemma adj_triple_iff {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {Q : Multiset ℕ} :
    divisorNimDigraph.Adj ({a, b, n} : Multiset ℕ) Q ↔
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ d ∣ b ∧ d ∣ n ∧
        Q = if d = a then ({b, n} : Multiset ℕ) else ({a - d, b, n} : Multiset ℕ)) ∨
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ b ∧ d ∣ a ∧ d ∣ n ∧
        Q = if d = b then ({a, n} : Multiset ℕ) else ({a, b - d, n} : Multiset ℕ)) ∨
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ d ∣ a ∧ d ∣ b ∧
        Q = if d = n then ({a, b} : Multiset ℕ) else ({a, b, n - d} : Multiset ℕ)) := by
  have htri1 : ({a, b, n} : Multiset ℕ) = {b, n} + {a} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have htri2 : ({a, b, n} : Multiset ℕ) = {a, n} + {b} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have htri3 : ({a, b, n} : Multiset ℕ) = {a, b} + {n} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  constructor
  · intro hadj
    rw [divisorNimDigraph_adj_iff] at hadj
    rcases hadj with ⟨d, hstep⟩
    rw [fixedStep_iff] at hstep
    rcases hstep with ⟨h, B, heq, _, hd1, hdh, hdvd, rfl⟩
    have hmem : h ∈ ({a, b, n} : Multiset ℕ) :=
      heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hB : B = {b, n} := by
        have h1 := congrArg (·.erase h) heq
        rw [htri1, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inl ⟨d, hd1, hdh, hdvd b (by simp), hdvd n (by simp), ?_⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · have hB : B = {a, n} := by
        have h1 := congrArg (·.erase h) heq
        rw [htri2, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inr (Or.inl ⟨d, hd1, hdh, hdvd a (by simp), hdvd n (by simp), ?_⟩)
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · have hB : B = {a, b} := by
        have h1 := congrArg (·.erase h) heq
        rw [htri3, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inr (Or.inr ⟨d, hd1, hdh, hdvd a (by simp), hdvd b (by simp), ?_⟩)
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rintro (⟨d, hd1, hda, hdb, hdn, rfl⟩ | ⟨d, hd1, hdb, hda, hdn, rfl⟩ |
      ⟨d, hd1, hdn, hda, hdb, rfl⟩)
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨a, {b, n}, htri1, ha, hd1, hda,
        fun y hy ↦ ?_, ?_⟩⟩
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · split_ifs with hdeq
        · rfl
        · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨b, {a, n}, htri2, hb, hd1, hdb,
        fun y hy ↦ ?_, ?_⟩⟩
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · split_ifs with hdeq
        · rfl
        · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨n, {a, b}, htri3, hn, hd1, hdn,
        fun y hy ↦ ?_, ?_⟩⟩
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · split_ifs with hdeq
        · rfl
        · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel

private lemma grundy_two_pair_ne_one {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    grundy ({2, n} : Multiset ℕ) ≠ 1 := by
  have hadj : divisorNimDigraph.Adj ({2, n} : Multiset ℕ) {1, n} := by
    refine (adj_pair_iff (a := 2) (b := n) (by decide) hn).mpr
      (Or.inl ⟨1, le_rfl, by decide, one_dvd _, ?_⟩)
    simp
  have hg1 : grundy ({1, n} : Multiset ℕ) = 1 := by
    rw [grundy_one_pair n hn]
    simp only [eq_true heven, ↓reduceIte]
  rw [← hg1]
  exact (grundy_ne_of_adj hadj).symm

/-- Exact evaluation `g(1, 2, n)`: `1` for even `n ≥ 2` and `0` for odd `n ≥ 1`. -/
theorem grundy_one_two_pair {n : ℕ} (hn : 1 ≤ n) :
    grundy ({1, 2, n} : Multiset ℕ) = if Even n then 1 else 0 := by
  have hnot2 : ¬ Odd (2 : ℕ) := by decide
  by_cases hev : Even n
  · simp only [eq_true hev, ↓reduceIte]
    refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
    · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
      rcases hQ with ⟨d, hd1, hda, _, _, rfl⟩ | ⟨d, hd1, hdb, hda, _, rfl⟩ |
        ⟨d, hd1, hdn, hda, _, rfl⟩
      · have hd_eq : d = 1 := by omega
        simp only [hd_eq, ↓reduceIte]
        exact grundy_two_pair_ne_one hn hev
      · have hd_eq : d = 1 := Nat.dvd_one.mp hda
        simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
        have hQval := isValidBoard_triple 1 1 n (by decide) (by decide) hn
        have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
        have hodd_cnt : oddHeapCount ({1, 1, n} : Multiset ℕ) = 2 := by
          simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot]
        rw [grundy_eq_zero_of_two_le_even_oddHeapCount hQval (by omega)
          (by rw [hodd_cnt]; decide)]
        decide
      · have hd_eq : d = 1 := Nat.dvd_one.mp hda
        have hne_n : 1 ≠ n := by obtain ⟨k, hk⟩ := hev; omega
        simp only [hd_eq, hne_n, ↓reduceIte]
        have hQval := isValidBoard_triple 1 2 (n - 1) (by decide) (by decide) (by omega)
        have hodd_sub : Odd (n - 1) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        have hodd_cnt : oddHeapCount ({1, 2, n - 1} : Multiset ℕ) = 2 := by
          simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot2, hodd_sub]
        rw [grundy_eq_zero_of_two_le_even_oddHeapCount hQval (by omega)
          (by rw [hodd_cnt]; decide)]
        decide
    · have hb0 : b = 0 := by omega
      subst hb0
      refine ⟨{1, 1, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
        (Or.inr (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩)), ?_⟩
      have hQval := isValidBoard_triple 1 1 n (by decide) (by decide) hn
      have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
      have hodd_cnt : oddHeapCount ({1, 1, n} : Multiset ℕ) = 2 := by
        simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot]
      exact grundy_eq_zero_of_two_le_even_oddHeapCount hQval (by omega)
        (by rw [hodd_cnt]; decide)
  · simp only [eq_false hev, ↓reduceIte]
    have hoddn : Odd n := Nat.not_even_iff_odd.mp hev
    have hQval := isValidBoard_triple 1 2 n (by decide) (by decide) hn
    have hodd_cnt : oddHeapCount ({1, 2, n} : Multiset ℕ) = 2 := by
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot2, hoddn]
    exact grundy_eq_zero_of_two_le_even_oddHeapCount hQval (by omega)
      (by rw [hodd_cnt]; decide)

/-- Exact evaluation `g(1, 3, n)`: `0` for even `n ≥ 1` and `1` for odd `n ≥ 1`. -/
theorem grundy_one_three_pair {n : ℕ} (hn : 1 ≤ n) :
    grundy ({1, 3, n} : Multiset ℕ) = if Even n then 0 else 1 := by
  have hQval := isValidBoard_triple 1 3 n (by decide) (by decide) hn
  have hodd3 : Odd (3 : ℕ) := by decide
  by_cases hev : Even n
  · simp only [eq_true hev, ↓reduceIte]
    have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    have hodd_cnt : oddHeapCount ({1, 3, n} : Multiset ℕ) = 2 := by
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot, hodd3]
    exact grundy_eq_zero_of_two_le_even_oddHeapCount hQval (by omega) (by rw [hodd_cnt]; decide)
  · simp only [eq_false hev, ↓reduceIte]
    have hoddn : Odd n := Nat.not_even_iff_odd.mp hev
    have hodd_cnt : oddHeapCount ({1, 3, n} : Multiset ℕ) = 3 := by
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hoddn, hodd3]
    exact grundy_eq_one_of_two_le_odd_oddHeapCount hQval (by omega) (by rw [hodd_cnt]; decide)

/-- Concrete evaluation `g(2, 3) = 2`. -/
theorem grundy_two_three : grundy ({2, 3} : Multiset ℕ) = 2 := by
  refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
  · rw [adj_pair_iff (by decide) (by decide)] at hQ
    rcases hQ with ⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
    · have hd_eq : d = 1 := by
        have : d = 1 ∨ d = 2 := by omega
        rcases this with rfl | rfl <;> [rfl; exact absurd hdb (by decide)]
      simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
      have hpair : ({2 - 1, 3} : Multiset ℕ) = {1, 3} := rfl
      rw [hpair, grundy_one_pair 3 (by decide)]
      decide
    · have hd_cases : d = 1 ∨ d = 2 := by
        have := Nat.le_of_dvd (by decide) hda
        omega
      rcases hd_cases with rfl | rfl
      · simp only [(by decide : (1 : ℕ) ≠ 3), ↓reduceIte]
        have hpair : ({2, 3 - 1} : Multiset ℕ) = {2, 2} := rfl
        have h0 : grundy ({2, 2} : Multiset ℕ) = 0 :=
          (morisawa_outcome_criterion (isValidBoard_pair 2 2 (by decide) (by decide))).mpr
            (by rw [minDepthCount_two_pair_eq_two heapDepth_two]; decide)
        rw [hpair, h0]
        decide
      · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
        have hpair : ({2, 3 - 2} : Multiset ℕ) = {1, 2} := Multiset.pair_comm 2 1
        rw [hpair, grundy_one_pair 2 (by decide)]
        decide
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · refine ⟨{1, 3}, (adj_pair_iff (by decide) (by decide)).mpr
        (Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), ?_⟩
      rw [grundy_one_pair 3 (by decide)]
      decide
    · refine ⟨{1, 2}, (adj_pair_iff (by decide) (by decide)).mpr
        (Or.inr ⟨2, by decide, by decide, dvd_rfl, ?_⟩), ?_⟩
      · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
        exact Multiset.pair_comm 1 2
      · rw [grundy_one_pair 2 (by decide)]
        decide

/-- Concrete evaluation from Section 2.2: `g(2, 4) = 3` (whereas common halving gives
`g(1, 2) = 1`). -/
theorem grundy_two_four : grundy ({2, 4} : Multiset ℕ) = 3 := by
  refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
  · rw [adj_pair_iff (by decide) (by decide)] at hQ
    rcases hQ with ⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
    · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
        have hpair : ({2 - 1, 4} : Multiset ℕ) = {1, 4} := rfl
        rw [hpair, grundy_one_pair 4 (by decide)]
        decide
      · simp only [↓reduceIte, grundy_singleton (by decide : 0 < 4)]
        decide
    · have hd_cases : d = 1 ∨ d = 2 := by
        have := Nat.le_of_dvd (by decide) hda
        omega
      rcases hd_cases with rfl | rfl
      · simp only [(by decide : (1 : ℕ) ≠ 4), ↓reduceIte]
        have hpair : ({2, 4 - 1} : Multiset ℕ) = {2, 3} := rfl
        rw [hpair, grundy_two_three]
        decide
      · simp only [(by decide : (2 : ℕ) ≠ 4), ↓reduceIte]
        have hpair : ({2, 4 - 2} : Multiset ℕ) = {2, 2} := rfl
        have h0 : grundy ({2, 2} : Multiset ℕ) = 0 :=
          (morisawa_outcome_criterion (isValidBoard_pair 2 2 (by decide) (by decide))).mpr
            (by rw [minDepthCount_two_pair_eq_two heapDepth_two]; decide)
        rw [hpair, h0]
        decide
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · refine ⟨{2, 2}, (adj_pair_iff (by decide) (by decide)).mpr
        (Or.inr ⟨2, by decide, by decide, dvd_rfl, by simp⟩), ?_⟩
      exact (morisawa_outcome_criterion (isValidBoard_pair 2 2 (by decide) (by decide))).mpr
        (by rw [minDepthCount_two_pair_eq_two heapDepth_two]; decide)
    · refine ⟨{1, 4}, (adj_pair_iff (by decide) (by decide)).mpr
        (Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), ?_⟩
      rw [grundy_one_pair 4 (by decide)]
      decide
    · refine ⟨{2, 3}, (adj_pair_iff (by decide) (by decide)).mpr
        (Or.inr ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), grundy_two_three⟩

private lemma heapDepth_ge_two_of_mod_four {n : ℕ} (hn : 1 ≤ n) (hmod : n % 4 = 0) :
    2 ≤ heapDepth n :=
  (pow_dvd_iff_le_heapDepth hn).mp ⟨n / 4, by omega⟩

private lemma heapDepth_eq_one_of_mod_four {n : ℕ} (hn : 1 ≤ n) (hmod : n % 4 = 2) :
    heapDepth n = 1 := by
  refine le_antisymm ?_ ((pow_dvd_iff_le_heapDepth hn).mp ⟨n / 2, by omega⟩)
  by_contra! hlt
  have h4 : 2 ^ 2 ∣ n := (pow_dvd_iff_le_heapDepth hn).mpr hlt
  omega

/-- Exact evaluation `g(2, 2, n) = n % 4` for all `n ≥ 1`. -/
theorem grundy_two_two_pair : ∀ n : ℕ, 1 ≤ n → grundy ({2, 2, n} : Multiset ℕ) = n % 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hval := isValidBoard_triple 2 2 n (by decide) (by decide) hn
    have hval22 := isValidBoard_pair 2 2 (by decide) (by decide)
    have hval2n := isValidBoard_pair 2 n (by decide) hn
    have h0_22 : grundy ({2, 2} : Multiset ℕ) = 0 :=
      (morisawa_outcome_criterion hval22).mpr
        (by rw [minDepthCount_two_pair_eq_two heapDepth_two]; decide)
    have hmod_cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod_cases with h0 | h1 | h2 | h3
    · rw [h0]
      have hdn : 2 ≤ heapDepth n := heapDepth_ge_two_of_mod_four hn h0
      exact (morisawa_outcome_criterion hval).mpr
        (by rw [minDepthCount_two_two_n_eq_two hdn]; decide)
    · rw [h1]
      have hoddn : Odd n := ⟨n / 2, by omega⟩
      have hev_not : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, _, hdn, rfl⟩ | ⟨d, hd1, hdb, _, hdn, rfl⟩ |
          ⟨d, hd1, hdn, hda, _, rfl⟩
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdn
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, 2, n} : Multiset ℕ) = {1, 2, n}), grundy_one_two_pair hn]
          simp [hev_not]
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdn
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          have hpair : ({2, 2 - 1, n} : Multiset ℕ) = {1, 2, n} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          rw [hpair, grundy_one_two_pair hn]
          simp [hev_not]
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · by_cases hn1 : 1 = n
            · subst hn1; simp only [↓reduceIte, h0_22]; decide
            · simp only [hn1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
              omega
          · have hne2 : 2 ≠ n := by omega
            simp only [hne2, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
            omega
      · have hb0 : b = 0 := by omega
        subst hb0
        refine ⟨{1, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
          (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩), ?_⟩
        rw [grundy_one_two_pair hn]
        simp [hev_not]
    · rw [h2]
      have hevn : Even n := ⟨n / 2, by omega⟩
      have hdn1 : heapDepth n = 1 := heapDepth_eq_one_of_mod_four hn h2
      have h0_2n : grundy ({2, n} : Multiset ℕ) = 0 :=
        (morisawa_outcome_criterion hval2n).mpr
          (by rw [minDepthCount_two_pair_eq_two hdn1]; decide)
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, _, _, rfl⟩ | ⟨d, hd1, hdb, _, _, rfl⟩ |
          ⟨d, hd1, hdn, hda, _, rfl⟩
        · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
            rw [(by rfl : ({2 - 1, 2, n} : Multiset ℕ) = {1, 2, n}), grundy_one_two_pair hn]
            simp [hevn]
          · simp only [↓reduceIte, h0_2n]; decide
        · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
            have hpair : ({2, 2 - 1, n} : Multiset ℕ) = {1, 2, n} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [hpair, grundy_one_two_pair hn]
            simp [hevn]
          · simp only [↓reduceIte, h0_2n]; decide
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · have hne1 : 1 ≠ n := by omega
            simp only [hne1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
            omega
          · by_cases hn2eq : 2 = n
            · subst hn2eq; simp only [↓reduceIte, h0_22]; decide
            · simp only [hn2eq, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
              omega
      · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · exact ⟨{2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inl ⟨2, by decide, le_rfl, dvd_rfl, even_iff_two_dvd.mp hevn, by simp⟩), h0_2n⟩
        · refine ⟨{1, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_two_pair hn]
          simp [hevn]
    · rw [h3]
      have hoddn : Odd n := ⟨n / 2, by omega⟩
      have hev_not : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, _, hdn, rfl⟩ | ⟨d, hd1, hdb, _, hdn, rfl⟩ |
          ⟨d, hd1, hdn, hda, _, rfl⟩
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdn
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, 2, n} : Multiset ℕ) = {1, 2, n}), grundy_one_two_pair hn]
          simp [hev_not]
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdn
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          have hpair : ({2, 2 - 1, n} : Multiset ℕ) = {1, 2, n} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          rw [hpair, grundy_one_two_pair hn]
          simp [hev_not]
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · have hne1 : 1 ≠ n := by omega
            simp only [hne1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
            omega
          · have hne2 : 2 ≠ n := by omega
            simp only [hne2, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
            omega
      · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        · refine ⟨{1, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_two_pair hn]
          simp [hev_not]
        · have hne2 : (2 : ℕ) ≠ n := by omega
          refine ⟨{2, 2, n - 2}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inr (Or.inr ⟨2, by decide, by omega, dvd_rfl, dvd_rfl, ?_⟩)), ?_⟩
          · simp only [hne2, ↓reduceIte]
          · rw [ih (n - 2) (by omega) (by omega)]; omega
        · have hne1 : (1 : ℕ) ≠ n := by omega
          refine ⟨{2, 2, n - 1}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inr (Or.inr ⟨1, le_rfl, by omega, one_dvd _, one_dvd _, ?_⟩)), ?_⟩
          · simp only [hne1, ↓reduceIte]
          · rw [ih (n - 1) (by omega) (by omega)]; omega

/-- **Exact formula for `g(2, 3, n)`** (`\label{sec:periods}`):
`0` if `n` is odd, `2` if `n ≡ 0 (mod 4)`, and `3` if `n ≡ 2 (mod 4)`. -/
theorem grundy_two_three_pair {n : ℕ} (hn : 1 ≤ n) :
    grundy ({2, 3, n} : Multiset ℕ) =
      if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else 3 := by
  have hval := isValidBoard_triple 2 3 n (by decide) (by decide) hn
  have hnot2 : ¬ Odd (2 : ℕ) := by decide
  have hodd3 : Odd (3 : ℕ) := by decide
  by_cases hodd_mod : n % 2 = 1
  · simp only [hodd_mod, ↓reduceIte]
    have hoddn : Odd n := ⟨n / 2, by omega⟩
    have hodd_cnt : oddHeapCount ({2, 3, n} : Multiset ℕ) = 2 := by
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot2, hodd3, hoddn]
    exact grundy_eq_zero_of_two_le_even_oddHeapCount hval (by omega) (by rw [hodd_cnt]; decide)
  · simp only [hodd_mod, ↓reduceIte]
    have hevn : Even n := ⟨n / 2, by omega⟩
    have hsub_zero : grundy ({2, 3, n - 1} : Multiset ℕ) = 0 := by
      have hval' := isValidBoard_triple 2 3 (n - 1) (by decide) (by decide) (by omega)
      have hodd_sub : Odd (n - 1) := ⟨n / 2 - 1, by omega⟩
      have hodd_cnt : oddHeapCount ({2, 3, n - 1} : Multiset ℕ) = 2 := by
        simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hnot2, hodd3, hodd_sub]
      exact grundy_eq_zero_of_two_le_even_oddHeapCount hval' (by omega) (by rw [hodd_cnt]; decide)
    by_cases hmod4 : n % 4 = 0
    · simp only [hmod4, ↓reduceIte]
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, hdb, _, rfl⟩ | ⟨d, hd1, hdb, hda, _, rfl⟩ |
          ⟨d, hd1, hdn, hda, hdb, rfl⟩
        · have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hdb (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, 3, n} : Multiset ℕ) = {1, 3, n}), grundy_one_three_pair hn]
          simp [hevn]
        · have hd_cases : d = 1 ∨ d = 2 := by
            have := Nat.le_of_dvd (by decide) hda; omega
          rcases hd_cases with rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 3), ↓reduceIte]
            rw [(by rfl : ({2, 3 - 1, n} : Multiset ℕ) = {2, 2, n}), grundy_two_two_pair n hn,
              hmod4]
            decide
          · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
            have hpair : ({2, 3 - 2, n} : Multiset ℕ) = {1, 2, n} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [hpair, grundy_one_two_pair hn]
            simp [hevn]
        · have hd_eq : d = 1 := by
            have := Nat.le_of_dvd (by decide) hda
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hdb (by decide)]
          have hne1 : 1 ≠ n := by omega
          simp only [hd_eq, hne1, ↓reduceIte, hsub_zero]
          decide
      · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · refine ⟨{1, 3, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_three_pair hn]
          simp [hevn]
        · refine ⟨{1, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inr (Or.inl ⟨2, by decide, by decide, dvd_rfl, even_iff_two_dvd.mp hevn, ?_⟩)),
            ?_⟩
          · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          · rw [grundy_one_two_pair hn]
            simp [hevn]
    · have hmod4_2 : n % 4 = 2 := by omega
      simp only [hmod4, ↓reduceIte]
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_triple_iff (by decide) (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, hdb, _, rfl⟩ | ⟨d, hd1, hdb, hda, _, rfl⟩ |
          ⟨d, hd1, hdn, hda, hdb, rfl⟩
        · have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hdb (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, 3, n} : Multiset ℕ) = {1, 3, n}), grundy_one_three_pair hn]
          simp [hevn]
        · have hd_cases : d = 1 ∨ d = 2 := by
            have := Nat.le_of_dvd (by decide) hda; omega
          rcases hd_cases with rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 3), ↓reduceIte]
            rw [(by rfl : ({2, 3 - 1, n} : Multiset ℕ) = {2, 2, n}), grundy_two_two_pair n hn,
              hmod4_2]
            decide
          · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
            have hpair : ({2, 3 - 2, n} : Multiset ℕ) = {1, 2, n} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [hpair, grundy_one_two_pair hn]
            simp [hevn]
        · have hd_eq : d = 1 := by
            have := Nat.le_of_dvd (by decide) hda
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hdb (by decide)]
          have hne1 : 1 ≠ n := by omega
          simp only [hd_eq, hne1, ↓reduceIte, hsub_zero]
          decide
      · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        · refine ⟨{1, 3, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_three_pair hn]
          simp [hevn]
        · refine ⟨{1, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inr (Or.inl ⟨2, by decide, by decide, dvd_rfl, even_iff_two_dvd.mp hevn, ?_⟩)),
            ?_⟩
          · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          · rw [grundy_one_two_pair hn]
            simp [hevn]
        · refine ⟨{2, 2, n}, (adj_triple_iff (by decide) (by decide) hn).mpr
            (Or.inr (Or.inl ⟨1, le_rfl, by decide, one_dvd _, one_dvd _, by simp⟩)), ?_⟩
          rw [grundy_two_two_pair n hn, hmod4_2]

private lemma attachedGrundySeq_pair_two_three (n : ℕ) (hn : 1 ≤ n) :
    attachedGrundySeq ({2, 3} : Multiset ℕ) n =
      if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else 3 := by
  have hne : n ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
  have hpair : ({2, 3} + {n} : Multiset ℕ) = {2, 3, n} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  rw [hpair, grundy_two_three_pair hn]

private lemma attachedGrundySeq_pair_two_two (n : ℕ) (hn : 1 ≤ n) :
    attachedGrundySeq ({2, 2} : Multiset ℕ) n = n % 4 := by
  have hne : n ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
  have hpair : ({2, 2} + {n} : Multiset ℕ) = {2, 2, n} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  rw [hpair, grundy_two_two_pair n hn]

private lemma attachedGrundySeq_pair_one_two (n : ℕ) (hn : 1 ≤ n) :
    attachedGrundySeq ({1, 2} : Multiset ℕ) n = if Even n then 1 else 0 := by
  have hne : n ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
  have hpair : ({1, 2} + {n} : Multiset ℕ) = {1, 2, n} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  rw [hpair, grundy_one_two_pair hn]

private lemma attachedGrundySeq_pair_one_three (n : ℕ) (hn : 1 ≤ n) :
    attachedGrundySeq ({1, 3} : Multiset ℕ) n = if Even n then 0 else 1 := by
  have hne : n ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
  have hpair : ({1, 3} + {n} : Multiset ℕ) = {1, 3, n} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  rw [hpair, grundy_one_three_pair hn]

/-- Exact least eventual period `ω_{2, 3} = 4` (`\label{sec:periods,tab:periods}`). -/
theorem leastEventualPeriod_two_three :
    leastEventualPeriod ({2, 3} : Multiset ℕ) = 4 := by
  have hper4 : IsEventualPeriod (attachedGrundySeq ({2, 3} : Multiset ℕ)) 4 := by
    refine isEventualPeriod_iff.mpr ⟨by decide, 1, fun t ↦ ?_⟩
    rw [attachedGrundySeq_pair_two_three (1 + t) (by omega),
      attachedGrundySeq_pair_two_three (1 + 4 + t) (by omega)]
    have hmod2 : (1 + 4 + t) % 2 = (1 + t) % 2 := by omega
    have hmod4 : (1 + 4 + t) % 4 = (1 + t) % 4 := by omega
    rw [hmod2, hmod4]
  obtain ⟨hleast_per, hleast_dvd⟩ := leastEventualPeriod_spec ⟨4, hper4⟩
  have hdvd4 : leastEventualPeriod ({2, 3} : Multiset ℕ) ∣ 4 := hleast_dvd 4 hper4
  have hpos : 0 < leastEventualPeriod ({2, 3} : Multiset ℕ) :=
    (isEventualPeriod_iff.mp hleast_per).1
  have hle : leastEventualPeriod ({2, 3} : Multiset ℕ) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  rcases (by omega : leastEventualPeriod ({2, 3} : Multiset ℕ) = 1 ∨
      leastEventualPeriod ({2, 3} : Multiset ℕ) = 2 ∨
      leastEventualPeriod ({2, 3} : Multiset ℕ) = 3 ∨
      leastEventualPeriod ({2, 3} : Multiset ℕ) = 4) with h1 | h2 | h3 | h4
  · rw [h1] at hleast_per
    rcases isEventualPeriod_iff.mp hleast_per with ⟨_, n₀, htail⟩
    have hneq := htail 1
    rw [attachedGrundySeq_pair_two_three (n₀ + 1) (by omega),
      attachedGrundySeq_pair_two_three (n₀ + 1 + 1) (by omega)] at hneq
    split_ifs at hneq <;> omega
  · rw [h2] at hleast_per
    rcases isEventualPeriod_iff.mp hleast_per with ⟨_, n₀, htail⟩
    by_cases hmod : n₀ % 2 = 0
    · have hneq := htail 2
      rw [attachedGrundySeq_pair_two_three (n₀ + 2) (by omega),
        attachedGrundySeq_pair_two_three (n₀ + 2 + 2) (by omega)] at hneq
      split_ifs at hneq <;> omega
    · have hneq := htail 1
      rw [attachedGrundySeq_pair_two_three (n₀ + 1) (by omega),
        attachedGrundySeq_pair_two_three (n₀ + 2 + 1) (by omega)] at hneq
      split_ifs at hneq <;> omega
  · exfalso
    rw [h3] at hdvd4
    exact absurd hdvd4 (by decide)
  · exact h4

/-- Concrete direct-successor periods and period comparison for `A = {2, 3}`
(`\label{sec:periods}`): `minHeap {2, 3} = 2`, `({2, 3} : Multiset ℕ).gcd = 1`, `sgCeiling 2 = 5`,
`morisawaLegalityLcm {2, 3} = 6`, `legalityShift {2, 3} = 2`, `{4} ∈ morisawaSmallerBoards {2, 3}`,
direct successors `{1, 3}, {2, 2}, {1, 2}` with least periods `2, 4, 2`,
`comparisonSpacing {2, 3} leastEventualPeriod = 4`, present bound `4 * 6 ^ 1 = 24`, and Morisawa
counting bound `24 * (3 * 2 + 1) ^ (6 + 1) = 19,765,032`. -/
theorem present_bound_two_three_example :
    minHeap ({2, 3} : Multiset ℕ) = 2 ∧
      ({2, 3} : Multiset ℕ).gcd = 1 ∧
      sgCeiling 2 = 5 ∧
      morisawaLegalityLcm ({2, 3} : Multiset ℕ) = 6 ∧
      legalityShift ({2, 3} : Multiset ℕ) = 2 ∧
      ({4} : Multiset ℕ) ∈ morisawaSmallerBoards ({2, 3} : Multiset ℕ) ∧
      leastEventualPeriod ({1, 3} : Multiset ℕ) = 2 ∧
      leastEventualPeriod ({2, 2} : Multiset ℕ) = 4 ∧
      leastEventualPeriod ({1, 2} : Multiset ℕ) = 2 ∧
      comparisonSpacing ({2, 3} : Multiset ℕ) leastEventualPeriod = 4 ∧
      comparisonSpacing ({2, 3} : Multiset ℕ) leastEventualPeriod *
        (sgCeiling (minHeap ({2, 3} : Multiset ℕ)) + 1) ^ ({2, 3} : Multiset ℕ).gcd = 24 ∧
      24 * ((({2, 3} : Multiset ℕ).card + 1) * minHeap ({2, 3} : Multiset ℕ) + 1) ^
        (morisawaLegalityLcm ({2, 3} : Multiset ℕ) + 1) = 19765032 := by
  have hmin : minHeap ({2, 3} : Multiset ℕ) = 2 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hgcd : ({2, 3} : Multiset ℕ).gcd = 1 := by decide
  have hceil : sgCeiling 2 = 5 := by rw [sgCeiling_def]; decide
  have hM : morisawaLegalityLcm ({2, 3} : Multiset ℕ) = 6 := by
    rw [morisawaLegalityLcm_def]; decide
  have hJ : legalityShift ({2, 3} : Multiset ℕ) = 2 := by
    rw [legalityShift_def, hmin, hM]; decide
  have h4mem : ({4} : Multiset ℕ) ∈ morisawaSmallerBoards ({2, 3} : Multiset ℕ) := by
    rw [mem_morisawaSmallerBoards_iff]
    refine ⟨isValidBoard_singleton.mpr (by decide), by simp, by decide, by decide⟩
  have hp13 : leastEventualPeriod ({1, 3} : Multiset ℕ) = 2 :=
    leastEventualPeriod_eq_two_of_parity (a := 0) (b := 1) (by decide)
      attachedGrundySeq_pair_one_three
  have hp12 : leastEventualPeriod ({1, 2} : Multiset ℕ) = 2 :=
    leastEventualPeriod_eq_two_of_parity (a := 1) (b := 0) (by decide)
      attachedGrundySeq_pair_one_two
  have hp22 : leastEventualPeriod ({2, 2} : Multiset ℕ) = 4 := by
    have hper : IsEventualPeriod (attachedGrundySeq ({2, 2} : Multiset ℕ)) 4 := by
      refine isEventualPeriod_iff.mpr ⟨by decide, 1, fun t ↦ ?_⟩
      rw [attachedGrundySeq_pair_two_two (1 + t) (by omega),
        attachedGrundySeq_pair_two_two (1 + 4 + t) (by omega)]
      omega
    obtain ⟨h1, h2⟩ := leastEventualPeriod_spec ⟨4, hper⟩
    have hdvd : leastEventualPeriod ({2, 2} : Multiset ℕ) ∣ 4 := h2 4 hper
    have hpos := (isEventualPeriod_iff.mp h1).1
    have hle := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : leastEventualPeriod ({2, 2} : Multiset ℕ) = 1 ∨
        leastEventualPeriod ({2, 2} : Multiset ℕ) = 2 ∨
        leastEventualPeriod ({2, 2} : Multiset ℕ) = 3 ∨
        leastEventualPeriod ({2, 2} : Multiset ℕ) = 4) with h_1 | h_2 | h_3 | h_4
    · rw [h_1] at h1
      rcases isEventualPeriod_iff.mp h1 with ⟨_, n₀, htail⟩
      have hneq := htail 1
      rw [attachedGrundySeq_pair_two_two (n₀ + 1) (by omega),
        attachedGrundySeq_pair_two_two (n₀ + 1 + 1) (by omega)] at hneq
      omega
    · rw [h_2] at h1
      rcases isEventualPeriod_iff.mp h1 with ⟨_, n₀, htail⟩
      have hneq := htail 1
      rw [attachedGrundySeq_pair_two_two (n₀ + 1) (by omega),
        attachedGrundySeq_pair_two_two (n₀ + 2 + 1) (by omega)] at hneq
      omega
    · exfalso; rw [h_3] at hdvd; exact absurd hdvd (by decide)
    · exact h_4
  have hsuccs : nonemptyDirectSuccs ({2, 3} : Multiset ℕ) =
      ({({1, 3} : Multiset ℕ), {2, 2}, {1, 2}} : Finset (Multiset ℕ)) := by
    ext Q
    rw [mem_nonemptyDirectSuccs_iff, adj_pair_iff (a := 2) (b := 3) (by decide) (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩), hQne⟩
      · have hd1' : d = 1 := by
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> [rfl; exact absurd hdb (by decide)]
        subst hd1'
        simp [(by decide : (1 : ℕ) ≠ 2)]
      · have hd12 : d = 1 ∨ d = 2 := by
          have := Nat.le_of_dvd (by decide) hda; omega
        rcases hd12 with rfl | rfl
        · simp [(by decide : (1 : ℕ) ≠ 3)]
        · right; right
          simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
          have : ({2, 3 - 2} : Multiset ℕ) = {1, 2} := Multiset.pair_comm 2 1
          exact this
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp [(by decide : (1 : ℕ) ≠ 2)]⟩,
          by simp⟩
      · refine ⟨Or.inr ⟨1, le_rfl, by decide, one_dvd _, by simp [(by decide : (1 : ℕ) ≠ 3)]⟩,
          by simp⟩
      · refine ⟨Or.inr ⟨2, by decide, by decide, dvd_rfl, ?_⟩, by simp⟩
        simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
        exact Multiset.pair_comm 1 2
  have hW : comparisonSpacing ({2, 3} : Multiset ℕ) leastEventualPeriod = 4 := by
    rw [comparisonSpacing_def, hJ, hsuccs]
    simp only [Finset.lcm_insert, Finset.lcm_singleton, hp13, hp22, hp12]
    decide
  refine ⟨hmin, hgcd, hceil, hM, hJ, h4mem, hp13, hp22, hp12, hW, ?_, ?_⟩
  · rw [hW, hmin, hceil, hgcd]; decide
  · rw [hmin, hM]; decide

end Papers.arxiv_2610_06925
