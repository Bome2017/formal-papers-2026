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

public import Papers.arxiv_2610_06925.ExplicitPeriods

/-!
# Composition Laws, Open Conjectures, and Joint Non-Vacuity

This module formalizes Section 4 and Section 5 (plus Conjecture `eq:maxconjecture` of Section 3.6)
of the paper: exact Sprague--Grundy composition when at least two odd heaps are present, exact
winning/losing outcome composition for arbitrary joins via `(minDepth, minDepthCount)`,
composition of closed SG bounds and explicit eventual-period bounds, the two principal open
conjectures, and concrete non-vacuity verifications on intended-domain boards.

## Main declarations

- `Papers.«arxiv-2610.06925».grundy_add_ne_xor_example`: counterexample showing
  `g({1} + {2}) = 1 ≠ 3 = g({1}) ⊕ g({2})`.
- `Papers.«arxiv-2610.06925».grundy_add_of_two_le_oddHeapCount`,
  `Papers.«arxiv-2610.06925».grundy_add_eq_replacement_of_two_le_oddHeapCount`: odd-heap join
  composition and replacement rule (`\label{prop:oddjoin}`).
- `Papers.«arxiv-2610.06925».joinedMinDepth`, `Papers.«arxiv-2610.06925».joinedMinDepthCount`,
  `Papers.«arxiv-2610.06925».depthCountJoin`,
  `Papers.«arxiv-2610.06925».grundy_add_eq_zero_iff`,
  `Papers.«arxiv-2610.06925».grundy_list_sum_eq_zero_iff`,
  `Papers.«arxiv-2610.06925».grundy_add_eq_zero_iff_of_minDepth_eq`: exact outcome composition,
  commutativity/associativity, multi-board join rule, and parity replacement
  (`\label{eq:outcomejoin}`).
- `Papers.«arxiv-2610.06925».grundy_add_le_closedBound`,
  `Papers.«arxiv-2610.06925».join_example_table`,
  `Papers.«arxiv-2610.06925».grundy_add_list_sum_le_closedBound`: preservation and tightening of
  closed SG ceilings under board joins (`\label{prop:boundjoin,eq:boundjoin,tab:joinexample}` and
  `\label{eq:forever}`).
- `Papers.«arxiv-2610.06925».stoneLayerBound_add`,
  `Papers.«arxiv-2610.06925».explicit_eventualPeriod_add`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_add_dvd_explicit`: period bounds for joined
  boards (`\label{cor:periodjoin,eq:periodjoin}`).
- `Papers.«arxiv-2610.06925».SharperSGBoundConjecture`,
  `Papers.«arxiv-2610.06925».PeriodConjecture`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_add_dvd_of_periodConjecture`: the two open
  conjectures (`\label{eq:maxconjecture,sec:questions}`) and conditional join consequences.
- `Papers.«arxiv-2610.06925».grundy_two_pair`, `Papers.«arxiv-2610.06925».grundy_three_pair`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_two`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_three`: exact two-pile evaluations and single
  fixed-heap periods (`\label{tab:singleperiods}`).
- `Papers.«arxiv-2610.06925».nonvacuity_two_three`,
  `Papers.«arxiv-2610.06925».nonvacuity_join_four_sixteen_six_sixteen`: concrete intended-domain
  joint satisfiability witnesses.

## Source correspondence

- `Removing_m_from_m_Pile_Divisor_Nim.tex` (`arXiv:2610.06925v1`):
  - `\label{eq:maxconjecture}`, `\label{tab:singleperiods}`: `PeriodConjecture`,
    `periodConjecture_iff_isEventualPeriod`, `prime_le_maxHeap_of_dvd_of_periodConjecture`,
    `leastEventualPeriod_two`, `leastEventualPeriod_three`.
  - `\label{sec:composition}`, `\label{prop:oddjoin}`, `\label{eq:outcomejoin}`:
    `grundy_add_of_two_le_oddHeapCount`, `grundy_add_eq_replacement_of_two_le_oddHeapCount`,
    `grundy_add_eq_zero_iff`, `grundy_list_sum_eq_zero_iff`,
    `grundy_add_eq_zero_iff_of_minDepth_eq`.
  - `\label{prop:boundjoin}`, `\label{eq:boundjoin}`, `\label{tab:joinexample}`,
    `\label{eq:forever}`: `grundy_add_le_closedBound`, `join_example_table`,
    `grundy_add_list_sum_le_closedBound`.
  - `\label{cor:periodjoin}`, `\label{eq:periodjoin}`: `explicit_eventualPeriod_add`,
    `leastEventualPeriod_add_dvd_explicit`, `leastEventualPeriod_list_sum_dvd_explicit`.
  - `\label{sec:questions}`: `SharperSGBoundConjecture`, `PeriodConjecture`.
-/

public section

namespace Papers.arxiv_2610_06925

open Finset

private lemma mem_le_sum {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : h ≤ P.sum := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  simp

private lemma isValidBoard_pair (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsValidBoard ({a, b} : Multiset ℕ) := by
  simp only [isValidBoard_iff, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  rintro x (rfl | rfl) <;> omega

private lemma isValidBoard_triple (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsValidBoard ({a, b, c} : Multiset ℕ) := by
  simp only [isValidBoard_iff, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  rintro x (rfl | rfl | rfl) <;> omega

private lemma heapDepth_two_pow_mul {k u : ℕ} (hu : Odd u) : heapDepth (2 ^ k * u) = k := by
  have hu0 : 0 < u := by obtain ⟨m, hm⟩ := hu; omega
  have hpos : 0 < 2 ^ k * u := by positivity
  refine le_antisymm ?_ ((pow_dvd_iff_le_heapDepth hpos).mp ⟨u, rfl⟩)
  by_contra! hlt
  have hdvd : 2 ^ (k + 1) ∣ 2 ^ k * u := (pow_dvd_iff_le_heapDepth hpos).mpr hlt
  rw [pow_succ] at hdvd
  have h2u : 2 ∣ u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ k)).mp hdvd
  exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2u)

private lemma filter_heapDepth_singleton_pos {h k : ℕ} (hk : heapDepth h = k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {h} := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = h ::ₘ 0
  rw [Multiset.filter_cons_of_pos (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

private lemma filter_heapDepth_singleton_neg {h k : ℕ} (hk : heapDepth h ≠ k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = 0 := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = 0
  rw [Multiset.filter_cons_of_neg (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

/-! ### 1. Exact SG composition in the odd-heap case -/

/-- Disjunctive-sum failure example from Section 4: `g({1} + {2}) = 1 ≠ 3 = g({1}) ⊕ g({2})`. -/
theorem grundy_add_ne_xor_example :
    grundy (({1} : Multiset ℕ) + {2}) = 1 ∧
      grundy ({1} : Multiset ℕ) ^^^ grundy ({2} : Multiset ℕ) = 3 ∧
      grundy (({1} : Multiset ℕ) + {2}) ≠
        grundy ({1} : Multiset ℕ) ^^^ grundy ({2} : Multiset ℕ) := by
  have h12 : (({1} : Multiset ℕ) + {2}) = {1, 2} := rfl
  have hlhs : grundy (({1} : Multiset ℕ) + {2}) = 1 := by
    rw [h12, grundy_one_pair 2 (by decide)]
    decide
  have hxor : grundy ({1} : Multiset ℕ) ^^^ grundy ({2} : Multiset ℕ) = 3 := by
    rw [grundy_singleton (by decide : 0 < 1), grundy_singleton (by decide : 0 < 2)]
    decide
  exact ⟨hlhs, hxor, by omega⟩

/-- **Exact SG composition in the odd-heap case** (`\label{prop:oddjoin}`): if `A` and `B` are
valid boards with `2 ≤ oddHeapCount A + oddHeapCount B`, then `g(A + B)` is `0` when
`oddHeapCount A + oddHeapCount B` is even and `1` when it is odd. -/
theorem grundy_add_of_two_le_oddHeapCount {A B : Multiset ℕ} (hA : IsValidBoard A)
    (hB : IsValidBoard B) (h2 : 2 ≤ oddHeapCount A + oddHeapCount B) :
    grundy (A + B) = if Even (oddHeapCount A + oddHeapCount B) then 0 else 1 := by
  have hAB : IsValidBoard (A + B) := isValidBoard_add.mpr ⟨hA, hB⟩
  have hcnt : oddHeapCount (A + B) = oddHeapCount A + oddHeapCount B := oddHeapCount_add A B
  by_cases hev : Even (oddHeapCount A + oddHeapCount B)
  · simp only [eq_true hev, ↓reduceIte]
    exact grundy_eq_zero_of_two_le_even_oddHeapCount hAB (hcnt ▸ h2) (hcnt ▸ hev)
  · simp only [eq_false hev, ↓reduceIte]
    have hodd := Nat.not_even_iff_odd.mp hev
    exact grundy_eq_one_of_two_le_odd_oddHeapCount hAB (hcnt ▸ h2) (hcnt ▸ hodd)

/-- **Odd-heap replacement rule** (`\label{prop:oddjoin}`): any valid board `A` with at least
two odd heaps can be replaced by `{1, 1}` (when `oddHeapCount A` is even) or `{1, 1, 1}` (when
`oddHeapCount A` is odd) in every join `A + B` with a valid board `B` without changing the exact
SG value. -/
theorem grundy_add_eq_replacement_of_two_le_oddHeapCount {A B : Multiset ℕ} (hA : IsValidBoard A)
    (hB : IsValidBoard B) (h2 : 2 ≤ oddHeapCount A) :
    grundy (A + B) =
      grundy ((if Even (oddHeapCount A) then ({1, 1} : Multiset ℕ) else {1, 1, 1}) + B) := by
  have hodd1 : Odd (1 : ℕ) := by decide
  have hcnt11 : oddHeapCount ({1, 1} : Multiset ℕ) = 2 := by
    simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hodd1]
  have hcnt111 : oddHeapCount ({1, 1, 1} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hodd1]
  have hval11 := isValidBoard_pair 1 1 (by decide) (by decide)
  have hval111 := isValidBoard_triple 1 1 1 (by decide) (by decide) (by decide)
  rw [grundy_add_of_two_le_oddHeapCount hA hB (by omega)]
  by_cases hevA : Even (oddHeapCount A)
  · simp only [eq_true hevA, ↓reduceIte]
    rw [grundy_add_of_two_le_oddHeapCount hval11 hB (by omega), hcnt11]
    have hev_iff : Even (oddHeapCount A + oddHeapCount B) ↔ Even (2 + oddHeapCount B) := by
      rw [Nat.even_add, Nat.even_add]
      simp only [hevA, (by decide : Even 2)]
    by_cases hevB : Even (2 + oddHeapCount B)
    · simp [hev_iff.mpr hevB, hevB]
    · simp [hev_iff.not.mpr hevB, hevB]
  · simp only [eq_false hevA, ↓reduceIte]
    rw [grundy_add_of_two_le_oddHeapCount hval111 hB (by omega), hcnt111]
    have hoddA : Odd (oddHeapCount A) := Nat.not_even_iff_odd.mp hevA
    have hodd3 : Odd (3 : ℕ) := by decide
    have hev_iff : Even (oddHeapCount A + oddHeapCount B) ↔ Even (3 + oddHeapCount B) := by
      rw [Nat.even_add, Nat.even_add]
      have hnot3 : ¬ Even 3 := Nat.not_even_iff_odd.mpr hodd3
      simp only [hevA, hnot3]
    by_cases hevB : Even (3 + oddHeapCount B)
    · simp [hev_iff.mpr hevB, hevB]
    · simp [hev_iff.not.mpr hevB, hevB]

/-! ### 2. Exact outcome composition for arbitrary joins -/

/-- Minimum 2-adic depth `k = min k_A k_B` of a join of nonempty boards (`\label{sec:composition}`).
-/
def joinedMinDepth (kA kB : ℕ) : ℕ :=
  min kA kB

/-- Definitional unfolding of `joinedMinDepth`. -/
lemma joinedMinDepth_def (kA kB : ℕ) : joinedMinDepth kA kB = min kA kB := (rfl)

/-- Joined minimum-depth heap count `r` (`\label{sec:composition}`): equals `r_A` if `k_A < k_B`,
`r_B` if `k_B < k_A`, and `r_A + r_B` if `k_A = k_B`. -/
def joinedMinDepthCount (kA rA kB rB : ℕ) : ℕ :=
  if kA < kB then rA else if kB < kA then rB else rA + rB

/-- Definitional unfolding of `joinedMinDepthCount`. -/
lemma joinedMinDepthCount_def (kA rA kB rB : ℕ) :
    joinedMinDepthCount kA rA kB rB =
      if kA < kB then rA else if kB < kA then rB else rA + rB := (rfl)

/-- Binary monoid operation on `(minDepth, minDepthCount)` summaries of nonempty boards. -/
def depthCountJoin (x y : ℕ × ℕ) : ℕ × ℕ :=
  (joinedMinDepth x.1 y.1, joinedMinDepthCount x.1 x.2 y.1 y.2)

/-- Definitional unfolding of `depthCountJoin`. -/
lemma depthCountJoin_def (x y : ℕ × ℕ) :
    depthCountJoin x y = (joinedMinDepth x.1 y.1, joinedMinDepthCount x.1 x.2 y.1 y.2) := (rfl)

/-- `depthCountJoin` is commutative. -/
theorem depthCountJoin_comm (x y : ℕ × ℕ) : depthCountJoin x y = depthCountJoin y x := by
  simp only [depthCountJoin_def, joinedMinDepth_def, joinedMinDepthCount_def]
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · have hnot : ¬ y.1 < x.1 := not_lt_of_gt hlt
    simp [hlt, hnot, min_comm]
  · simp [heq, add_comm]
  · have hnot : ¬ x.1 < y.1 := not_lt_of_gt hgt
    simp [hgt, hnot, min_comm]

/-- `depthCountJoin` is associative. -/
theorem depthCountJoin_assoc (x y z : ℕ × ℕ) :
    depthCountJoin (depthCountJoin x y) z = depthCountJoin x (depthCountJoin y z) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases z with ⟨z1, z2⟩
  ext <;> dsimp only [depthCountJoin, joinedMinDepth, joinedMinDepthCount]
  · exact min_assoc x1 y1 z1
  · split_ifs <;> omega

/-- Joining two nonempty boards combines their `(minDepth, minDepthCount)` summaries via
`depthCountJoin`. -/
theorem depthCountJoin_board_add {A B : Multiset ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (minDepth (A + B), minDepthCount (A + B)) =
      depthCountJoin (minDepth A, minDepthCount A) (minDepth B, minDepthCount B) := by
  rw [depthCountJoin_def, joinedMinDepth_def, joinedMinDepthCount_def, minDepth_add hA hB,
    minDepthCount_add hA hB]

/-- **Exact outcome composition for binary joins** (`\label{eq:outcomejoin}`): for valid nonempty
boards `A` and `B`, `g(A + B) = 0` iff `joinedMinDepthCount (minDepth A) (minDepthCount A)
(minDepth B) (minDepthCount B)` is even. -/
theorem grundy_add_eq_zero_iff {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) (hBne : B ≠ 0) :
    grundy (A + B) = 0 ↔
      Even (joinedMinDepthCount (minDepth A) (minDepthCount A) (minDepth B) (minDepthCount B)) := by
  have hAB : IsValidBoard (A + B) := isValidBoard_add.mpr ⟨hA, hB⟩
  rw [morisawa_outcome_criterion hAB, minDepthCount_add hAne hBne, joinedMinDepthCount_def]

/-- Winning outcome composition for binary joins (`\label{eq:outcomejoin}`). -/
theorem grundy_add_pos_iff {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) (hBne : B ≠ 0) :
    0 < grundy (A + B) ↔
      Odd (joinedMinDepthCount (minDepth A) (minDepthCount A) (minDepth B) (minDepthCount B)) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, grundy_add_eq_zero_iff hA hAne hB hBne, Nat.not_even_iff_odd]

/-- Omitting empty boards from a list of boards preserves its joined sum (Section 4.2). -/
theorem list_sum_filter_ne_zero (Bs : List (Multiset ℕ)) :
    (Bs.filter (· ≠ 0)).sum = Bs.sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    rw [List.filter_cons]
    by_cases hB : B = 0
    · subst hB
      simpa using ih
    · simpa [hB] using congrArg (B + ·) ih

private lemma card_filter_heapDepth_list_sum (Bs : List (Multiset ℕ)) (k : ℕ) :
    (Bs.sum.filter (fun h ↦ heapDepth h = k)).card =
      (Bs.map fun B ↦ (B.filter (fun h ↦ heapDepth h = k)).card).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.sum_cons, List.map_cons, Multiset.filter_add, Multiset.card_add, ih]

private lemma mem_list_sum {Bs : List (Multiset ℕ)} {B : Multiset ℕ} {h : ℕ}
    (hB : B ∈ Bs) (hh : h ∈ B) : h ∈ Bs.sum := by
  induction Bs with
  | nil => simp at hB
  | cons C Cs ih =>
    rcases List.mem_cons.mp hB with rfl | hmem
    · exact Multiset.mem_add.mpr (Or.inl hh)
    · exact Multiset.mem_add.mpr (Or.inr (ih hmem))

private lemma minDepth_le_of_mem_list {Bs : List (Multiset ℕ)} {B : Multiset ℕ} (hB : B ∈ Bs)
    (hBne : B ≠ 0) : minDepth Bs.sum ≤ minDepth B := by
  obtain ⟨h, hhB, hhdepth⟩ := exists_mem_heapDepth_eq_minDepth hBne
  exact hhdepth ▸ minDepth_le_of_mem (mem_list_sum hB hhB)

private lemma sum_card_filter_eq_of_le_minDepth (Bs : List (Multiset ℕ)) (k : ℕ)
    (hk : ∀ C ∈ Bs, k ≤ minDepth C) :
    (Bs.map fun C ↦ (C.filter (fun h ↦ heapDepth h = k)).card).sum =
      ((Bs.filter (fun C ↦ minDepth C = k)).map minDepthCount).sum := by
  induction Bs with
  | nil => simp
  | cons C Cs ihCs =>
    have hkC : k ≤ minDepth C := hk C List.mem_cons_self
    have hCs := ihCs (fun D hD ↦ hk D (List.mem_cons_of_mem C hD))
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hCk : minDepth C = k
    · have hdec : decide (minDepth C = k) = true := decide_eq_true hCk
      rw [hdec]
      simp only [↓reduceIte, List.map_cons, List.sum_cons, hCk, minDepthCount_def, hCs]
    · have hdec : decide (minDepth C = k) = false := decide_eq_false hCk
      have hCgt : k < minDepth C := lt_of_le_of_ne hkC (Ne.symm hCk)
      have hC0 : C.filter (fun h ↦ heapDepth h = k) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro h hhC
        have := minDepth_le_of_mem hhC
        omega
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte, hC0, Multiset.card_zero, zero_add, hCs]

/-- Multi-board minimum-depth count formula (Section 4.2): for any list `Bs` of nonempty boards,
`minDepthCount Bs.sum` equals the sum of `minDepthCount B` over those `B ∈ Bs` attaining
`minDepth B = minDepth Bs.sum`. -/
theorem minDepthCount_list_sum (Bs : List (Multiset ℕ)) (hne : ∀ B ∈ Bs, B ≠ 0) :
    minDepthCount Bs.sum =
      ((Bs.filter (fun B ↦ minDepth B = minDepth Bs.sum)).map minDepthCount).sum := by
  rw [minDepthCount_def, card_filter_heapDepth_list_sum]
  exact sum_card_filter_eq_of_le_minDepth Bs (minDepth Bs.sum) fun B hB ↦
    minDepth_le_of_mem_list hB (hne B hB)

/-- **Multi-board outcome rule** (Section 4.2): for any list `Bs` of valid boards (empty boards
may be present and are ignored), `g(Bs.sum) = 0` iff the sum of `minDepthCount B` over nonempty
boards `B ∈ Bs` attaining the minimum depth is even. -/
theorem grundy_list_sum_eq_zero_iff (Bs : List (Multiset ℕ))
    (hBs : ∀ B ∈ Bs, IsValidBoard B) :
    grundy Bs.sum = 0 ↔
      Even ((((Bs.filter (· ≠ 0)).filter
        (fun B ↦ minDepth B = minDepth Bs.sum)).map minDepthCount).sum) := by
  have hsum_val : IsValidBoard Bs.sum := by
    induction Bs with
    | nil => simp
    | cons B Bs ih =>
      exact isValidBoard_add.mpr ⟨hBs B List.mem_cons_self,
        ih fun C hC ↦ hBs C (List.mem_cons_of_mem B hC)⟩
  rw [morisawa_outcome_criterion hsum_val, ← list_sum_filter_ne_zero Bs]
  rw [minDepthCount_list_sum (Bs.filter (· ≠ 0)) fun B hB ↦ by
    simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hB).2]

/-- **Outcome replacement equivalence** (Section 4.2): two valid nonempty boards `A₁, A₂` with the
same `minDepth` and the same parity of `minDepthCount` can replace each other in every join with a
valid board `B` (empty or nonempty) without changing the winning/losing outcome. -/
theorem grundy_add_eq_zero_iff_of_minDepth_eq {A₁ A₂ B : Multiset ℕ}
    (hA₁ : IsValidBoard A₁) (hA₁ne : A₁ ≠ 0) (hA₂ : IsValidBoard A₂) (hA₂ne : A₂ ≠ 0)
    (hB : IsValidBoard B) (hk : minDepth A₁ = minDepth A₂)
    (hr : Even (minDepthCount A₁) ↔ Even (minDepthCount A₂)) :
    grundy (A₁ + B) = 0 ↔ grundy (A₂ + B) = 0 := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [add_zero, morisawa_outcome_criterion hA₁, morisawa_outcome_criterion hA₂, hr]
  · rw [grundy_add_eq_zero_iff hA₁ hA₁ne hB hB0, grundy_add_eq_zero_iff hA₂ hA₂ne hB hB0]
    simp only [joinedMinDepthCount_def, hk]
    rcases lt_trichotomy (minDepth A₂) (minDepth B) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte, hr]
    · simp only [heq, lt_self_iff_false, ↓reduceIte, Nat.even_add, hr]
    · have hnlt : ¬ minDepth A₂ < minDepth B := not_lt_of_gt hgt
      simp only [hnlt, hgt, ↓reduceIte]

/-! ### 3. Composition of closed SG bounds -/

/-- Exact increment identity for `closedBound` under floor division:
`closedBound h (k + 1) - closedBound h k = (h / 2 ^ k - h / 2 ^ (k + 1)) + 1`. -/
theorem closedBound_succ_sub (h k : ℕ) :
    closedBound h (k + 1) - closedBound h k = (h / 2 ^ k - h / 2 ^ (k + 1)) + 1 := by
  rw [closedBound_def, closedBound_def]
  have hpow : 2 ^ k ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hdiv : h / 2 ^ (k + 1) ≤ h / 2 ^ k := Nat.div_le_div_left hpow (by positivity)
  have h1 : h / 2 ^ k ≤ 2 * h := (Nat.div_le_self h _).trans (by omega)
  have h2 : h / 2 ^ (k + 1) ≤ 2 * h := (Nat.div_le_self h _).trans (by omega)
  omega

/-- Exact increment `U(h, k + 1) - U(h, k) = h / 2 ^ (k + 1) + 1` from Section 4.3 when
`0 < h` and `k + 1 ≤ heapDepth h`. -/
theorem closedBound_succ_sub_of_le_heapDepth {h k : ℕ} (hh : 0 < h) (hk : k + 1 ≤ heapDepth h) :
    closedBound h (k + 1) - closedBound h k = h / 2 ^ (k + 1) + 1 := by
  have hdvd : 2 ^ (k + 1) ∣ h := (pow_dvd_iff_le_heapDepth hh).mpr hk
  rcases hdvd with ⟨q, rfl⟩
  rw [closedBound_succ_sub, Nat.mul_div_right _ (by positivity)]
  have hdiv2 : 2 ^ (k + 1) * q / 2 ^ k = 2 * q := by
    rw [pow_succ, mul_assoc, Nat.mul_div_right _ (by positivity)]
  rw [hdiv2]
  omega

/-- **A bound preserved by joining** (`\label{prop:boundjoin,eq:boundjoin}`): for valid nonempty
boards `A, B`, let `hmin = min (minHeap A) (minHeap B)`, `k = min (minDepth A) (minDepth B)`, and
`r` be the joined minimum-depth count. Then `g(A + B) ≤ U(hmin, k) ≤ min (U(hmin A, k_A))
(U(hmin B, k_B))`, with exact value `0` if `r` is even and the tightened bound
`U(hmin, k) - hmin / 2 ^ k` if `r ≥ 3` is odd. -/
theorem grundy_add_le_closedBound {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) (hBne : B ≠ 0) :
    let hmin := min (minHeap A) (minHeap B)
    let k := joinedMinDepth (minDepth A) (minDepth B)
    let r := joinedMinDepthCount (minDepth A) (minDepthCount A) (minDepth B) (minDepthCount B)
    grundy (A + B) ≤ closedBound hmin k ∧
      closedBound hmin k ≤ min (closedBound (minHeap A) (minDepth A))
        (closedBound (minHeap B) (minDepth B)) ∧
      (Even r → grundy (A + B) = 0) ∧
      (Odd r → 3 ≤ r → grundy (A + B) ≤ closedBound hmin k - hmin / 2 ^ k) := by
  have hAB : IsValidBoard (A + B) := isValidBoard_add.mpr ⟨hA, hB⟩
  have hABne : A + B ≠ 0 := by simp [hAne]
  have hh : minHeap (A + B) = min (minHeap A) (minHeap B) := minHeap_add hAne hBne
  have hk : minDepth (A + B) = joinedMinDepth (minDepth A) (minDepth B) := by
    rw [joinedMinDepth_def, minDepth_add hAne hBne]
  have hr : minDepthCount (A + B) =
      joinedMinDepthCount (minDepth A) (minDepthCount A) (minDepth B) (minDepthCount B) := by
    rw [joinedMinDepthCount_def, minDepthCount_add hAne hBne]
  refine ⟨?_, ?_, fun hev ↦ ?_, fun hodd h3 ↦ ?_⟩
  · simpa only [hh, hk] using grundy_le_closedBound hAB hABne
  · exact le_min (closedBound_mono (min_le_left _ _) (min_le_left _ _))
      (closedBound_mono (min_le_right _ _) (min_le_right _ _))
  · exact (grundy_add_eq_zero_iff hA hAne hB hBne).mpr hev
  · simpa only [hh, hk, hr] using
      grundy_le_closedBound_refined hAB hABne (hr ▸ hodd) (hr ▸ h3)

/-- Verification of Table `tab:joinexample` (`A = {4, 16}`, `B = {6, 16}`): checks all five rows
including `U(4, 2) = 10`, `U(6, 1) = 11`, `U(4, 1) = 8`, refined `U(2, 1) - 1 = 4`, and
exact losing value `0` on `A + B + {2, 2, 2}`. -/
theorem join_example_table :
    let A : Multiset ℕ := {4, 16}
    let B : Multiset ℕ := {6, 16}
    (minHeap A = 4 ∧ minDepth A = 2 ∧ minDepthCount A = 1 ∧ closedBound 4 2 = 10 ∧
      grundy A ≤ 10) ∧
    (minHeap B = 6 ∧ minDepth B = 1 ∧ minDepthCount B = 1 ∧ closedBound 6 1 = 11 ∧
      grundy B ≤ 11) ∧
    (minHeap (A + B) = 4 ∧ minDepth (A + B) = 1 ∧ minDepthCount (A + B) = 1 ∧
      closedBound 4 1 = 8 ∧ grundy (A + B) ≤ 8) ∧
    (minHeap (A + B + {2, 2}) = 2 ∧ minDepth (A + B + {2, 2}) = 1 ∧
      minDepthCount (A + B + {2, 2}) = 3 ∧
      closedBound 2 1 - 2 / 2 ^ 1 = 4 ∧ grundy (A + B + {2, 2}) ≤ 4) ∧
    (minHeap (A + B + {2, 2, 2}) = 2 ∧ minDepth (A + B + {2, 2, 2}) = 1 ∧
      minDepthCount (A + B + {2, 2, 2}) = 4 ∧ grundy (A + B + {2, 2, 2}) = 0) := by
  have hd2 : heapDepth 2 = 1 := heapDepth_two_pow_mul (k := 1) (u := 1) (by decide)
  have hd4 : heapDepth 4 = 2 := heapDepth_two_pow_mul (k := 2) (u := 1) (by decide)
  have hd6 : heapDepth 6 = 1 := heapDepth_two_pow_mul (k := 1) (u := 3) (by decide)
  have hd16 : heapDepth 16 = 4 := heapDepth_two_pow_mul (k := 4) (u := 1) (by decide)
  have hvalA := isValidBoard_pair 4 16 (by decide) (by decide)
  have hvalB := isValidBoard_pair 6 16 (by decide) (by decide)
  have hval22 := isValidBoard_pair 2 2 (by decide) (by decide)
  have hval222 := isValidBoard_triple 2 2 2 (by decide) (by decide) (by decide)
  have hminA : minHeap ({4, 16} : Multiset ℕ) = 4 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hkA : minDepth ({4, 16} : Multiset ℕ) = 2 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq hd4)
      ((le_minDepth_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> omega
  have hrA : minDepthCount ({4, 16} : Multiset ℕ) = 1 := by
    have hp : ({4, 16} : Multiset ℕ) = {4} + {16} := rfl
    rw [minDepthCount_def, hkA, hp, Multiset.filter_add, Multiset.card_add,
      filter_heapDepth_singleton_pos hd4, filter_heapDepth_singleton_neg (by omega),
      Multiset.card_singleton, Multiset.card_zero]
  have hminB : minHeap ({6, 16} : Multiset ℕ) = 6 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hkB : minDepth ({6, 16} : Multiset ℕ) = 1 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq hd6)
      ((le_minDepth_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> omega
  have hrB : minDepthCount ({6, 16} : Multiset ℕ) = 1 := by
    have hp : ({6, 16} : Multiset ℕ) = {6} + {16} := rfl
    rw [minDepthCount_def, hkB, hp, Multiset.filter_add, Multiset.card_add,
      filter_heapDepth_singleton_pos hd6, filter_heapDepth_singleton_neg (by omega),
      Multiset.card_singleton, Multiset.card_zero]
  have hmin22 : minHeap ({2, 2} : Multiset ℕ) = 2 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hk22 : minDepth ({2, 2} : Multiset ℕ) = 1 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq hd2)
      ((le_minDepth_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> omega
  have hr22 : minDepthCount ({2, 2} : Multiset ℕ) = 2 := by
    have hp : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [minDepthCount_def, hk22, hp, Multiset.filter_add, Multiset.card_add,
      filter_heapDepth_singleton_pos hd2, Multiset.card_singleton]
  have hmin222 : minHeap ({2, 2, 2} : Multiset ℕ) = 2 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl | rfl) <;> decide
  have hk222 : minDepth ({2, 2, 2} : Multiset ℕ) = 1 := by
    refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq hd2)
      ((le_minDepth_iff (by simp)).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl | rfl) <;> omega
  have hr222 : minDepthCount ({2, 2, 2} : Multiset ℕ) = 3 := by
    have ht : ({2, 2, 2} : Multiset ℕ) = {2} + {2} + {2} := rfl
    rw [minDepthCount_def, hk222, ht, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, filter_heapDepth_singleton_pos hd2,
      Multiset.card_singleton]
  have hminAB : minHeap (({4, 16} : Multiset ℕ) + {6, 16}) = 4 := by
    rw [minHeap_add (by simp) (by simp), hminA, hminB]; decide
  have hkAB : minDepth (({4, 16} : Multiset ℕ) + {6, 16}) = 1 := by
    rw [minDepth_add (by simp) (by simp), hkA, hkB]; decide
  have hrAB : minDepthCount (({4, 16} : Multiset ℕ) + {6, 16}) = 1 := by
    rw [minDepthCount_add (by simp) (by simp), hkA, hkB, hrB]
    decide
  have hminAB22 : minHeap (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2}) = 2 := by
    rw [minHeap_add (by simp) (by simp), hminAB, hmin22]; decide
  have hkAB22 : minDepth (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2}) = 1 := by
    rw [minDepth_add (by simp) (by simp), hkAB, hk22]; decide
  have hrAB22 : minDepthCount (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2}) = 3 := by
    rw [minDepthCount_add (by simp) (by simp), hkAB, hk22, hrAB, hr22]
    decide
  have hminAB222 : minHeap (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2, 2}) = 2 := by
    rw [minHeap_add (by simp) (by simp), hminAB, hmin222]; decide
  have hkAB222 : minDepth (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2, 2}) = 1 := by
    rw [minDepth_add (by simp) (by simp), hkAB, hk222]; decide
  have hrAB222 : minDepthCount (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2, 2}) = 4 := by
    rw [minDepthCount_add (by simp) (by simp), hkAB, hk222, hrAB, hr222]
    decide
  have hbA : grundy ({4, 16} : Multiset ℕ) ≤ 10 := by
    have h := grundy_le_closedBound hvalA (by simp)
    rw [hminA, hkA] at h
    simpa [closedBound_def] using h
  have hbB : grundy ({6, 16} : Multiset ℕ) ≤ 11 := by
    have h := grundy_le_closedBound hvalB (by simp)
    rw [hminB, hkB] at h
    simpa [closedBound_def] using h
  have hbAB : grundy (({4, 16} : Multiset ℕ) + {6, 16}) ≤ 8 := by
    have h := (grundy_add_le_closedBound hvalA (by simp) hvalB (by simp)).1
    rw [hminA, hminB, hkA, hkB] at h
    simpa [joinedMinDepth_def, closedBound_def] using h
  have hbAB22 : grundy (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2}) ≤ 4 := by
    have h := (grundy_add_le_closedBound (isValidBoard_add.mpr ⟨hvalA, hvalB⟩) (by simp)
      hval22 (by simp)).2.2.2
    rw [hminAB, hmin22, hkAB, hk22, hrAB, hr22] at h
    have hbound := h (by decide) (by decide)
    simpa [joinedMinDepth_def, joinedMinDepthCount_def, closedBound_def] using hbound
  have heAB222 : grundy (({4, 16} : Multiset ℕ) + {6, 16} + {2, 2, 2}) = 0 := by
    have h := (grundy_add_le_closedBound (isValidBoard_add.mpr ⟨hvalA, hvalB⟩) (by simp)
      hval222 (by simp)).2.2.1
    rw [hkAB, hk222, hrAB, hr222] at h
    exact h (by decide)
  refine ⟨⟨hminA, hkA, hrA, by simp [closedBound_def], hbA⟩,
    ⟨hminB, hkB, hrB, by simp [closedBound_def], hbB⟩,
    ⟨hminAB, hkAB, hrAB, by simp [closedBound_def], hbAB⟩,
    ⟨hminAB22, hkAB22, hrAB22, by simp [closedBound_def], hbAB22⟩,
    ⟨hminAB222, hkAB222, hrAB222, heAB222⟩⟩

/-- Joining any valid board `B` (empty or nonempty) to valid nonempty `A` preserves the ceiling
`U(minHeap A, minDepth A)`. -/
theorem grundy_add_le_closedBound_left {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) : grundy (A + B) ≤ closedBound (minHeap A) (minDepth A) := by
  by_cases hB0 : B = 0
  · subst hB0
    rw [add_zero]
    exact grundy_le_closedBound hA hAne
  · have h := grundy_add_le_closedBound hA hAne hB hB0
    exact h.1.trans (h.2.1.trans (min_le_left _ _))

private lemma isValidBoard_list_sum (Bs : List (Multiset ℕ)) (hBs : ∀ B ∈ Bs, IsValidBoard B) :
    IsValidBoard Bs.sum := by
  induction Bs with
  | nil => simp
  | cons B Cs ih =>
    exact isValidBoard_add.mpr ⟨hBs B List.mem_cons_self,
      ih fun C hC ↦ hBs C (List.mem_cons_of_mem B hC)⟩

/-- **Indefinite join SG bound** (`\label{eq:forever}`): for valid nonempty `A` and any list of
valid boards `Bs`, `g(A + Bs.sum) ≤ U(minHeap A, minDepth A)`. -/
theorem grundy_add_list_sum_le_closedBound {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (Bs : List (Multiset ℕ)) (hBs : ∀ B ∈ Bs, IsValidBoard B) :
    grundy (A + Bs.sum) ≤ closedBound (minHeap A) (minDepth A) := by
  induction Bs with
  | nil =>
    simp only [List.sum_nil, add_zero]
    exact grundy_le_closedBound hA hAne
  | cons B Cs ih =>
    have hB := hBs B List.mem_cons_self
    have hCs_val : ∀ C ∈ Cs, IsValidBoard C := fun C hC ↦ hBs C (List.mem_cons_of_mem B hC)
    have hA' : IsValidBoard (A + Cs.sum) :=
      isValidBoard_add.mpr ⟨hA, isValidBoard_list_sum Cs hCs_val⟩
    have hsum_add : A + (B :: Cs).sum = (A + Cs.sum) + B := by
      simp only [List.sum_cons]
      abel
    rw [hsum_add]
    have hstep := grundy_add_le_closedBound_left hA' (by simp [hAne]) hB
    have hmin_le : minHeap (A + Cs.sum) ≤ minHeap A := by
      by_cases h0 : Cs.sum = 0
      · rw [h0, add_zero]
      · rw [minHeap_add hAne h0]
        exact min_le_left _ _
    have hk_le : minDepth (A + Cs.sum) ≤ minDepth A := by
      by_cases h0 : Cs.sum = 0
      · rw [h0, add_zero]
      · rw [minDepth_add hAne h0]
        exact min_le_left _ _
    exact hstep.trans (closedBound_mono hmin_le hk_le)

/-! ### 4. Composing period bounds -/

/-- Stone layer bound of a join of valid nonempty boards: `s(A + B) = s(A) + s(B) + 1`
(Section 4.4). -/
theorem stoneLayerBound_add {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) (hBne : B ≠ 0) :
    stoneLayerBound (A + B) = stoneLayerBound A + stoneLayerBound B + 1 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hAne
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hBne
  have ha1 : 1 ≤ a := (isValidBoard_iff.mp hA) a ha
  have hb1 : 1 ≤ b := (isValidBoard_iff.mp hB) b hb
  have hasum : 1 ≤ A.sum := ha1.trans (mem_le_sum ha)
  have hbsum : 1 ≤ B.sum := hb1.trans (mem_le_sum hb)
  rw [stoneLayerBound_def, stoneLayerBound_def, stoneLayerBound_def, Multiset.sum_add]
  omega

/-- Explicit eventual period for a join of two valid nonempty fixed boards
(`\label{cor:periodjoin}`). -/
theorem explicit_eventualPeriod_add {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (hB : IsValidBoard B) (hBne : B ≠ 0) :
    let hmax := max (maxHeap A) (maxHeap B)
    IsEventualPeriod (attachedGrundySeq (A + B))
      (baseCommonPeriod hmax *
        layerMultiplier hmax ^ (stoneLayerBound A + stoneLayerBound B + 1)) := by
  have hAB : IsValidBoard (A + B) := isValidBoard_add.mpr ⟨hA, hB⟩
  have hABne : A + B ≠ 0 := by simp [hAne]
  have hmax_eq : maxHeap (A + B) = max (maxHeap A) (maxHeap B) := maxHeap_add A B
  rw [← stoneLayerBound_add hA hAne hB hBne]
  exact explicit_eventualPeriod hAB hABne hmax_eq.le

/-- **Period bound for joined boards** (`\label{cor:periodjoin,eq:periodjoin}`): for valid nonempty
`A, B` with `hmax = max (maxHeap A) (maxHeap B)`, `leastEventualPeriod (A + B)` divides
`T_0(hmax) * K(hmax) ^ (s(A) + s(B) + 1)`. -/
theorem leastEventualPeriod_add_dvd_explicit {A B : Multiset ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) (hB : IsValidBoard B) (hBne : B ≠ 0) :
    let hmax := max (maxHeap A) (maxHeap B)
    leastEventualPeriod (A + B) ∣
      baseCommonPeriod hmax *
        layerMultiplier hmax ^ (stoneLayerBound A + stoneLayerBound B + 1) :=
  leastEventualPeriod_dvd (explicit_eventualPeriod_add hA hAne hB hBne)

private lemma maxHeap_list_sum_le {hmax : ℕ} (Bs : List (Multiset ℕ))
    (hBs : ∀ B ∈ Bs, maxHeap B ≤ hmax) : maxHeap Bs.sum ≤ hmax := by
  induction Bs with
  | nil => simp
  | cons B Cs ih =>
    simp only [List.sum_cons, maxHeap_add]
    exact max_le (hBs B List.mem_cons_self) (ih fun C hC ↦ hBs C (List.mem_cons_of_mem B hC))

/-- Multi-board join period bound (Section 4.4): joining any nonempty list `Bs` of valid nonempty
boards with all heaps `≤ hmax` satisfies `maxHeap Bs.sum ≤ hmax` and the uniform explicit period
divisibility bound. -/
theorem leastEventualPeriod_list_sum_dvd_explicit {hmax : ℕ} (Bs : List (Multiset ℕ))
    (hne : Bs ≠ []) (hBs : ∀ B ∈ Bs, IsValidBoard B ∧ B ≠ 0 ∧ maxHeap B ≤ hmax) :
    maxHeap Bs.sum ≤ hmax ∧
      leastEventualPeriod Bs.sum ∣
        baseCommonPeriod hmax * layerMultiplier hmax ^ stoneLayerBound Bs.sum := by
  have hvalid : IsValidBoard Bs.sum :=
    isValidBoard_list_sum Bs fun B hB ↦ (hBs B hB).1
  have hmax_le : maxHeap Bs.sum ≤ hmax :=
    maxHeap_list_sum_le Bs fun B hB ↦ (hBs B hB).2.2
  have hsum_ne : Bs.sum ≠ 0 := by
    cases Bs with
    | nil => exact absurd rfl hne
    | cons B Cs =>
      have hBne := (hBs B List.mem_cons_self).2.1
      simp [List.sum_cons, hBne]
  exact ⟨hmax_le, leastEventualPeriod_dvd_explicit hvalid hsum_ne hmax_le⟩

/-! ### 5. Principal open conjectures and joint non-vacuity checks -/

/-- **Sharper SG bound conjecture** (`\label{sec:questions}`): for every valid nonempty Divisor Nim
position `P`, `g(P) ≤ 2 * minHeap P`, removing the additive `Nat.log 2 (minHeap P)` term. -/
def SharperSGBoundConjecture : Prop :=
  ∀ P : Multiset ℕ, IsValidBoard P → P ≠ 0 → grundy P ≤ 2 * minHeap P

/-- Definitional unfolding of `SharperSGBoundConjecture`. -/
lemma sharperSGBoundConjecture_def :
    SharperSGBoundConjecture =
      (∀ P : Multiset ℕ, IsValidBoard P → P ≠ 0 → grundy P ≤ 2 * minHeap P) := (rfl)

/-- Characterization of `SharperSGBoundConjecture`. -/
lemma sharperSGBoundConjecture_iff :
    SharperSGBoundConjecture ↔
      ∀ P : Multiset ℕ, IsValidBoard P → P ≠ 0 → grundy P ≤ 2 * minHeap P := (Iff.rfl)

/-- **Common-period conjecture independent of heap count**
(`\label{eq:maxconjecture,sec:questions}`): for every valid nonempty fixed board `A`,
`leastEventualPeriod A` divides `2 * Nat.lcmUpto (maxHeap A)`. -/
def PeriodConjecture : Prop :=
  ∀ A : Multiset ℕ, IsValidBoard A → A ≠ 0 → leastEventualPeriod A ∣ 2 * Nat.lcmUpto (maxHeap A)

/-- Definitional unfolding of `PeriodConjecture`. -/
lemma periodConjecture_def :
    PeriodConjecture =
      (∀ A : Multiset ℕ, IsValidBoard A → A ≠ 0 →
        leastEventualPeriod A ∣ 2 * Nat.lcmUpto (maxHeap A)) := (rfl)

/-- Characterization of `PeriodConjecture`. -/
lemma periodConjecture_iff :
    PeriodConjecture ↔
      ∀ A : Multiset ℕ, IsValidBoard A → A ≠ 0 →
        leastEventualPeriod A ∣ 2 * Nat.lcmUpto (maxHeap A) := (Iff.rfl)

/-- Equivalence stated below `\label{eq:maxconjecture}`: `PeriodConjecture` holds if and only if
`2 * lcmUpto (maxHeap A)` is an eventual period of `n ↦ g(A, n)` for every valid nonempty `A`. -/
theorem periodConjecture_iff_isEventualPeriod :
    PeriodConjecture ↔
      ∀ A : Multiset ℕ, IsValidBoard A → A ≠ 0 →
        IsEventualPeriod (attachedGrundySeq A) (2 * Nat.lcmUpto (maxHeap A)) := by
  constructor
  · intro hconj A hA hAne
    have hpos : 0 < 2 * Nat.lcmUpto (maxHeap A) := Nat.mul_pos (by decide) (Nat.lcmUpto_pos _)
    exact (leastEventualPeriod_isEventualPeriod hA hAne).of_dvd hpos (hconj A hA hAne)
  · intro hper A hA hAne
    exact leastEventualPeriod_dvd (hper A hA hAne)

/-- Conditional join period under `PeriodConjecture` (Section 4.4): joining valid nonempty boards
`A` and `B` (or adding any valid board `B` to valid nonempty `A`) has common eventual period
`2 * lcmUpto (max (maxHeap A) (maxHeap B))`, independent of total stone count. -/
theorem leastEventualPeriod_add_dvd_of_periodConjecture (hconj : PeriodConjecture)
    {A B : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0) (hB : IsValidBoard B) :
    let hmax := max (maxHeap A) (maxHeap B)
    IsEventualPeriod (attachedGrundySeq (A + B)) (2 * Nat.lcmUpto hmax) ∧
      leastEventualPeriod (A + B) ∣ 2 * Nat.lcmUpto hmax := by
  have hAB : IsValidBoard (A + B) := isValidBoard_add.mpr ⟨hA, hB⟩
  have hABne : A + B ≠ 0 := by simp [hAne]
  have hmax_eq : maxHeap (A + B) = max (maxHeap A) (maxHeap B) := maxHeap_add A B
  have hdiv := hmax_eq ▸ hconj (A + B) hAB hABne
  have hper := (periodConjecture_iff_isEventualPeriod.mp hconj) (A + B) hAB hABne
  rw [hmax_eq] at hper
  exact ⟨hper, hdiv⟩

/-- Prime-divisor consequence of `PeriodConjecture` (Table `tab:periodconjecturecomparison`):
every prime divisor `p` of `leastEventualPeriod A` is at most `max 2 (maxHeap A)` (and at most
`maxHeap A` whenever `2 ≤ maxHeap A`). -/
theorem prime_le_maxHeap_of_dvd_of_periodConjecture (hconj : PeriodConjecture)
    {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ leastEventualPeriod A) : p ≤ max 2 (maxHeap A) := by
  have hdvd2 := hdvd.trans (hconj A hA hAne)
  rcases hp.dvd_mul.mp hdvd2 with hp2 | hplcm
  · have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  · exact le_trans (hp.dvd_lcmUpto_iff.mp hplcm) (le_max_right _ _)

private lemma add_singleton_erase (B : Multiset ℕ) (h : ℕ) : (B + {h}).erase h = B := by
  rw [add_comm]
  exact Multiset.erase_cons_head h B

private lemma adj_pair_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Q : Multiset ℕ} :
    divisorNimDigraph.Adj ({a, b} : Multiset ℕ) Q ↔
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ d ∣ b ∧
        Q = if d = a then ({b} : Multiset ℕ) else ({a - d, b} : Multiset ℕ)) ∨
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ b ∧ d ∣ a ∧
        Q = if d = b then ({a} : Multiset ℕ) else ({a, b - d} : Multiset ℕ)) := by
  have hp1 : ({a, b} : Multiset ℕ) = {b} + {a} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hp2 : ({a, b} : Multiset ℕ) = {a} + {b} := rfl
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
        rw [hp1, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inl ⟨d, hd1, hdh, hdvd b (Multiset.mem_singleton_self b), ?_⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · have hB : B = {a} := by
        have h1 := congrArg (·.erase h) heq
        rw [hp2, add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inr ⟨d, hd1, hdh, hdvd a (Multiset.mem_singleton_self a), ?_⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  · rintro (⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩)
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨a, {b}, hp1, ha, hd1, hda,
        fun y hy ↦ (Multiset.mem_singleton.mp hy) ▸ hdb, ?_⟩⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    · refine divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨b, {a}, hp2, hb, hd1, hdb,
        fun y hy ↦ (Multiset.mem_singleton.mp hy) ▸ hda, ?_⟩⟩
      split_ifs with hdeq
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

/-- Exact evaluation of `g(2, n)` for `n ≥ 1`: `[1, 0, 2, 3]` modulo `4` (specifically `1` if
`n % 4 = 1`, `0` if `n % 4 = 2`, `2` if `n % 4 = 3`, and `3` if `n % 4 = 0`). -/
theorem grundy_two_pair :
    ∀ n : ℕ, 1 ≤ n →
      grundy ({2, n} : Multiset ℕ) =
        if n % 4 = 1 then 1 else if n % 4 = 2 then 0 else if n % 4 = 3 then 2 else 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hval := isValidBoard_pair 2 n (by decide) hn
    have hd2 : heapDepth 2 = 1 := heapDepth_two_pow_mul (k := 1) (u := 1) (by decide)
    have hmod : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 ∨ n % 4 = 0 := by omega
    rcases hmod with h1 | h2 | h3 | h0
    · simp only [h1, ↓reduceIte]
      have hoddn : Odd n := ⟨n / 2, by omega⟩
      have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_pair_iff (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdb
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, n} : Multiset ℕ) = {1, n}), grundy_one_pair n hn]
          simp [hnot_ev]
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · by_cases hn1 : 1 = n
            · subst hn1; simp only [↓reduceIte, grundy_singleton (by decide : 0 < 2)]; decide
            · simp only [hn1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
              have hm1 : (n - 1) % 4 = 0 := by omega
              simp [hm1]
          · have hne2 : 2 ≠ n := by omega
            simp only [hne2, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
            have hm2 : (n - 2) % 4 = 3 := by omega
            simp [hm2]
      · have hb0 : b = 0 := by omega
        subst hb0
        refine ⟨{1, n}, (adj_pair_iff (by decide) hn).mpr
          (Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), ?_⟩
        rw [grundy_one_pair n hn]
        simp [hnot_ev]
    · rw [h2]
      simp only [(by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
      have hd_n : heapDepth n = 1 := by
        refine le_antisymm ?_ ((pow_dvd_iff_le_heapDepth hn).mp ⟨n / 2, by omega⟩)
        by_contra! hlt
        have h4 : 2 ^ 2 ∣ n := (pow_dvd_iff_le_heapDepth hn).mpr hlt
        omega
      have hm : minDepth ({2, n} : Multiset ℕ) = 1 := by
        refine le_antisymm ((minDepth_le_of_mem (by simp)).trans_eq hd2)
          ((le_minDepth_iff (by simp)).mpr fun x hx ↦ ?_)
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      have hcnt : minDepthCount ({2, n} : Multiset ℕ) = 2 := by
        have hp : ({2, n} : Multiset ℕ) = {2} + {n} := rfl
        rw [minDepthCount_def, hm, hp, Multiset.filter_add, Multiset.card_add,
          filter_heapDepth_singleton_pos hd2, filter_heapDepth_singleton_pos hd_n,
          Multiset.card_singleton, Multiset.card_singleton]
      exact (morisawa_outcome_criterion hval).mpr (by rw [hcnt]; decide)
    · rw [h3]
      simp only [(by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2), ↓reduceIte]
      have hoddn : Odd n := ⟨n / 2, by omega⟩
      have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_pair_iff (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
        · have hd_odd : Odd d := Odd.of_dvd_nat hoddn hdb
          have hd_eq : d = 1 := by
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;>
              [rfl; exact absurd hd_odd (by decide)]
          simp only [hd_eq, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
          rw [(by rfl : ({2 - 1, n} : Multiset ℕ) = {1, n}), grundy_one_pair n hn]
          simp [hnot_ev]
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · have hne1 : 1 ≠ n := by omega
            simp only [hne1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
            have hm1 : (n - 1) % 4 = 2 := by omega
            simp [hm1]
          · have hne2 : 2 ≠ n := by omega
            simp only [hne2, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
            have hm2 : (n - 2) % 4 = 1 := by omega
            simp [hm2]
      · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · refine ⟨{1, n}, (adj_pair_iff (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_pair n hn]
          simp [hnot_ev]
        · have hne2 : (2 : ℕ) ≠ n := by omega
          refine ⟨{2, n - 2}, (adj_pair_iff (by decide) hn).mpr
            (Or.inr ⟨2, by decide, by omega, dvd_rfl, by simp [hne2]⟩), ?_⟩
          rw [ih (n - 2) (by omega) (by omega)]
          have hm2 : (n - 2) % 4 = 1 := by omega
          simp [hm2]
    · rw [h0]
      simp only [(by decide : (0 : ℕ) ≠ 1), (by decide : (0 : ℕ) ≠ 2), (by decide : (0 : ℕ) ≠ 3),
        ↓reduceIte]
      have hevn : Even n := ⟨n / 2, by omega⟩
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_pair_iff (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, _, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
        · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte]
            rw [(by rfl : ({2 - 1, n} : Multiset ℕ) = {1, n}), grundy_one_pair n hn]
            simp [hevn]
          · simp only [↓reduceIte, grundy_singleton hn]
            omega
        · have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hda
          rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
          · have hne1 : 1 ≠ n := by omega
            simp only [hne1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
            have hm1 : (n - 1) % 4 = 3 := by omega
            simp [hm1]
          · have hne2 : 2 ≠ n := by omega
            simp only [hne2, ↓reduceIte, ih (n - 2) (by omega) (by omega)]
            have hm2 : (n - 2) % 4 = 2 := by omega
            simp [hm2]
      · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        · have hne2 : (2 : ℕ) ≠ n := by omega
          refine ⟨{2, n - 2}, (adj_pair_iff (by decide) hn).mpr
            (Or.inr ⟨2, by decide, by omega, dvd_rfl, by simp [hne2]⟩), ?_⟩
          rw [ih (n - 2) (by omega) (by omega)]
          have hm2 : (n - 2) % 4 = 2 := by omega
          simp [hm2]
        · refine ⟨{1, n}, (adj_pair_iff (by decide) hn).mpr
            (Or.inl ⟨1, le_rfl, by decide, one_dvd _, by simp⟩), ?_⟩
          rw [grundy_one_pair n hn]
          simp [hevn]
        · have hne1 : (1 : ℕ) ≠ n := by omega
          refine ⟨{2, n - 1}, (adj_pair_iff (by decide) hn).mpr
            (Or.inr ⟨1, le_rfl, by omega, one_dvd _, by simp [hne1]⟩), ?_⟩
          rw [ih (n - 1) (by omega) (by omega)]
          have hm1 : (n - 1) % 4 = 3 := by omega
          simp [hm1]

/-- Exact evaluation of `g(3, n)` for `n ≥ 1`: `2` when `n` is even and `0` when `n` is odd. -/
theorem grundy_three_pair :
    ∀ n : ℕ, 1 ≤ n → grundy ({3, n} : Multiset ℕ) = if Even n then 2 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hval := isValidBoard_pair 3 n (by decide) hn
    have hodd3 : Odd (3 : ℕ) := by decide
    by_cases hevn : Even n
    · simp only [eq_true hevn, ↓reduceIte]
      have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hevn; omega
      have hsub1_odd : Odd (n - 1) := by obtain ⟨k, hk⟩ := hevn; exact ⟨k - 1, by omega⟩
      have hsub1_not : ¬ Even (n - 1) := Nat.not_even_iff_odd.mpr hsub1_odd
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rw [adj_pair_iff (by decide) hn] at hQ
        rcases hQ with ⟨d, hd1, hda, hdb, rfl⟩ | ⟨d, hd1, hdb, hda, rfl⟩
        · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
          · simp only [(by decide : (1 : ℕ) ≠ 3), ↓reduceIte]
            rw [(by rfl : ({3 - 1, n} : Multiset ℕ) = {2, n}), grundy_two_pair n hn]
            obtain ⟨k, hk⟩ := hevn
            have hnot1 : n % 4 ≠ 1 := by omega
            have hnot3 : n % 4 ≠ 3 := by omega
            simp only [hnot1, hnot3, ↓reduceIte]
            split_ifs <;> decide
          · simp only [(by decide : (2 : ℕ) ≠ 3), ↓reduceIte]
            rw [(by rfl : ({3 - 2, n} : Multiset ℕ) = {1, n}), grundy_one_pair n hn]
            simp [hevn]
          · simp only [↓reduceIte, grundy_singleton hn]
            obtain ⟨m, rfl⟩ := hdb
            obtain ⟨k, hk⟩ := hevn
            omega
        · have hd_cases : d = 1 ∨ d = 3 := by
            have := Nat.le_of_dvd (by decide) hda
            rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hda (by decide)
            · exact Or.inr rfl
          rcases hd_cases with rfl | rfl
          · have hne1 : (1 : ℕ) ≠ n := by omega
            simp only [hne1, ↓reduceIte, ih (n - 1) (by omega) (by omega)]
            simp [hsub1_not]
          · have hne3 : (3 : ℕ) ≠ n := by obtain ⟨k, hk⟩ := hevn; omega
            have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := hevn; omega
            have hsub3_odd : Odd (n - 3) := by obtain ⟨k, hk⟩ := hevn; exact ⟨k - 2, by omega⟩
            have hsub3_not : ¬ Even (n - 3) := Nat.not_even_iff_odd.mpr hsub3_odd
            simp only [hne3, ↓reduceIte, ih (n - 3) (by omega) (by omega)]
            simp [hsub3_not]
      · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · have hne1 : (1 : ℕ) ≠ n := by omega
          refine ⟨{3, n - 1}, (adj_pair_iff (by decide) hn).mpr
            (Or.inr ⟨1, le_rfl, by omega, one_dvd _, by simp [hne1]⟩), ?_⟩
          rw [ih (n - 1) (by omega) (by omega)]
          simp [hsub1_not]
        · refine ⟨{1, n}, (adj_pair_iff (by decide) hn).mpr
            (Or.inl ⟨2, by decide, by decide, even_iff_two_dvd.mp hevn, by simp⟩), ?_⟩
          rw [grundy_one_pair n hn]
          simp [hevn]
    · simp only [eq_false hevn, ↓reduceIte]
      have hoddn : Odd n := Nat.not_even_iff_odd.mp hevn
      have hcnt : oddHeapCount ({3, n} : Multiset ℕ) = 2 := by
        simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, hodd3, hoddn]
      exact grundy_eq_zero_of_two_le_even_oddHeapCount hval (by omega) (by rw [hcnt]; decide)

/-- Exact least eventual period of single fixed heap `{2}` is `4` (Table `tab:singleperiods`). -/
theorem leastEventualPeriod_two : leastEventualPeriod ({2} : Multiset ℕ) = 4 := by
  have hval : ∀ n : ℕ, 1 ≤ n →
      attachedGrundySeq ({2} : Multiset ℕ) n =
        if n % 4 = 1 then 1 else if n % 4 = 2 then 0 else if n % 4 = 3 then 2 else 3 := by
    intro n hn
    have hne : n ≠ 0 := by omega
    rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
    exact grundy_two_pair n hn
  have hper4 : IsEventualPeriod (attachedGrundySeq ({2} : Multiset ℕ)) 4 := by
    refine isEventualPeriod_iff.mpr ⟨by decide, 5, fun t ↦ ?_⟩
    rw [hval (5 + t) (by omega), hval (5 + 4 + t) (by omega)]
    have hm1 : (5 + 4 + t) % 4 = (5 + t) % 4 := by omega
    rw [hm1]
  obtain ⟨hleast_per, hleast_dvd⟩ := leastEventualPeriod_spec ⟨4, hper4⟩
  have hdvd4 : leastEventualPeriod ({2} : Multiset ℕ) ∣ 4 := hleast_dvd 4 hper4
  have hpos := (isEventualPeriod_iff.mp hleast_per).1
  have hle := Nat.le_of_dvd (by decide) hdvd4
  rcases (by omega : leastEventualPeriod ({2} : Multiset ℕ) = 1 ∨
      leastEventualPeriod ({2} : Multiset ℕ) = 2 ∨
      leastEventualPeriod ({2} : Multiset ℕ) = 3 ∨
      leastEventualPeriod ({2} : Multiset ℕ) = 4) with h1 | h2 | h3 | h4
  · rw [h1] at hleast_per
    rcases isEventualPeriod_iff.mp hleast_per with ⟨_, n₀, htail⟩
    have hneq := htail 4
    rw [hval (n₀ + 4) (by omega), hval (n₀ + 1 + 4) (by omega)] at hneq
    split_ifs at hneq <;> omega
  · rw [h2] at hleast_per
    rcases isEventualPeriod_iff.mp hleast_per with ⟨_, n₀, htail⟩
    have hneq := htail 4
    rw [hval (n₀ + 4) (by omega), hval (n₀ + 2 + 4) (by omega)] at hneq
    split_ifs at hneq <;> omega
  · exfalso; rw [h3] at hdvd4; exact absurd hdvd4 (by decide)
  · exact h4

/-- Exact least eventual period of single fixed heap `{3}` is `2` (Table `tab:singleperiods` and
Section 3.6 comparison against `leastEventualPeriod {2, 3} = 4`). -/
theorem leastEventualPeriod_three : leastEventualPeriod ({3} : Multiset ℕ) = 2 := by
  have hval : ∀ n : ℕ, 1 ≤ n →
      attachedGrundySeq ({3} : Multiset ℕ) n = if Even n then 2 else 0 := by
    intro n hn
    have hne : n ≠ 0 := by omega
    rw [attachedGrundySeq_def, attachHeap_of_ne_zero _ hne]
    exact grundy_three_pair n hn
  have hper2 : IsEventualPeriod (attachedGrundySeq ({3} : Multiset ℕ)) 2 := by
    refine isEventualPeriod_iff.mpr ⟨by decide, 4, fun t ↦ ?_⟩
    rw [hval (4 + t) (by omega), hval (4 + 2 + t) (by omega)]
    have hev : Even (4 + 2 + t) ↔ Even (4 + t) := by
      constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m - 1, by omega⟩; exact ⟨m + 1, by omega⟩]
    simp only [hev]
  obtain ⟨hleast_per, hleast_dvd⟩ := leastEventualPeriod_spec ⟨2, hper2⟩
  have hdvd2 : leastEventualPeriod ({3} : Multiset ℕ) ∣ 2 := hleast_dvd 2 hper2
  have hpos := (isEventualPeriod_iff.mp hleast_per).1
  have hle := Nat.le_of_dvd (by decide) hdvd2
  rcases (by omega : leastEventualPeriod ({3} : Multiset ℕ) = 1 ∨
      leastEventualPeriod ({3} : Multiset ℕ) = 2) with h1 | h2
  · rw [h1] at hleast_per
    rcases isEventualPeriod_iff.mp hleast_per with ⟨_, n₀, htail⟩
    have hneq := htail 1
    rw [hval (n₀ + 1) (by omega), hval (n₀ + 1 + 1) (by omega)] at hneq
    by_cases hev : Even (n₀ + 1)
    · have hnot : ¬ Even (n₀ + 1 + 1) := by obtain ⟨m, hm⟩ := hev; intro ⟨c, hc⟩; omega
      simp [hev, hnot] at hneq
    · have hev' : Even (n₀ + 1 + 1) := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨m + 1, by omega⟩
      simp [hev, hev'] at hneq
  · exact h2

/-- Concrete non-vacuity check on `A = {2, 3}` verifying validity, nonemptiness, exact SG value
`2 ≤ 2 * 2`, exact period `4` (showing `leastEventualPeriod {3} = 2` does not divide
`leastEventualPeriod {2, 3} = 4`, while both divide `2 * J(3) = 12`). -/
theorem nonvacuity_two_three :
    let A : Multiset ℕ := {2, 3}
    IsValidBoard A ∧ A ≠ 0 ∧
      grundy A = 2 ∧
      grundy A ≤ 2 * minHeap A ∧
      maxHeap A = 3 ∧
      2 * Nat.lcmUpto (maxHeap A) = 12 ∧
      leastEventualPeriod ({3} : Multiset ℕ) = 2 ∧
      leastEventualPeriod A = 4 ∧
      leastEventualPeriod A ∣ 2 * Nat.lcmUpto (maxHeap A) := by
  have hA := isValidBoard_pair 2 3 (by decide) (by decide)
  have hAne : ({2, 3} : Multiset ℕ) ≠ 0 := by simp
  have hmin : minHeap ({2, 3} : Multiset ℕ) = 2 := by
    refine le_antisymm (minHeap_le_of_mem (by simp)) ((le_minHeap_iff hAne).mpr ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hmax : maxHeap ({2, 3} : Multiset ℕ) = 3 := by
    refine le_antisymm (maxHeap_le_iff.mpr ?_) (le_maxHeap_of_mem (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hlcm3 : Nat.lcmUpto 3 = 6 := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact Nat.lcmUpto_dvd_factorial 3
    · exact Nat.lcm_dvd
        (Nat.dvd_lcmUpto (m := 2) (n := 3) (by decide) (by decide))
        (Nat.dvd_lcmUpto (m := 3) (n := 3) (by decide) (by decide))
  have h2J : 2 * Nat.lcmUpto (maxHeap ({2, 3} : Multiset ℕ)) = 12 := by
    rw [hmax, hlcm3]
  refine ⟨hA, hAne, grundy_two_three, by rw [grundy_two_three, hmin]; decide, hmax, h2J,
    leastEventualPeriod_three, leastEventualPeriod_two_three, ?_⟩
  rw [leastEventualPeriod_two_three, h2J]
  decide

/-- Concrete non-vacuity check on joining `A = {4, 16}` and `B = {6, 16}`: verifies joint
satisfiability of `prop:boundjoin`, `eq:outcomejoin`, and `cor:periodjoin`. -/
theorem nonvacuity_join_four_sixteen_six_sixteen :
    let A : Multiset ℕ := {4, 16}
    let B : Multiset ℕ := {6, 16}
    IsValidBoard A ∧ A ≠ 0 ∧ IsValidBoard B ∧ B ≠ 0 ∧
      grundy (A + B) ≤ 8 ∧
      0 < grundy (A + B) ∧
      maxHeap (A + B) = 16 ∧
      stoneLayerBound (A + B) = 41 ∧
      leastEventualPeriod (A + B) ∣
        baseCommonPeriod 16 * layerMultiplier 16 ^ 41 := by
  have hA := isValidBoard_pair 4 16 (by decide) (by decide)
  have hB := isValidBoard_pair 6 16 (by decide) (by decide)
  have hAne : ({4, 16} : Multiset ℕ) ≠ 0 := by simp
  have hBne : ({6, 16} : Multiset ℕ) ≠ 0 := by simp
  have htab := join_example_table
  have hkAB : minDepth (({4, 16} : Multiset ℕ) + {6, 16}) = 1 := htab.2.2.1.2.1
  have hrAB : minDepthCount (({4, 16} : Multiset ℕ) + {6, 16}) = 1 := htab.2.2.1.2.2.1
  have hpos : 0 < grundy (({4, 16} : Multiset ℕ) + {6, 16}) := by
    rw [grundy_pos_iff_odd_minDepthCount (isValidBoard_add.mpr ⟨hA, hB⟩), hrAB]
    decide
  have hmaxA : maxHeap ({4, 16} : Multiset ℕ) = 16 := by
    refine le_antisymm (maxHeap_le_iff.mpr ?_) (le_maxHeap_of_mem (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hmaxB : maxHeap ({6, 16} : Multiset ℕ) = 16 := by
    refine le_antisymm (maxHeap_le_iff.mpr ?_) (le_maxHeap_of_mem (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  have hmaxAB : maxHeap (({4, 16} : Multiset ℕ) + {6, 16}) = 16 := by
    rw [maxHeap_add, hmaxA, hmaxB]; decide
  have hsAB : stoneLayerBound (({4, 16} : Multiset ℕ) + {6, 16}) = 41 := by
    rw [stoneLayerBound_def]
    decide
  have hper := leastEventualPeriod_add_dvd_explicit hA hAne hB hBne
  have hsA : stoneLayerBound ({4, 16} : Multiset ℕ) = 19 := by rw [stoneLayerBound_def]; decide
  have hsB : stoneLayerBound ({6, 16} : Multiset ℕ) = 21 := by rw [stoneLayerBound_def]; decide
  rw [hmaxA, hmaxB, hsA, hsB] at hper
  exact ⟨hA, hAne, hB, hBne, htab.2.2.1.2.2.2.2, hpos, hmaxAB, hsAB, by simpa using hper⟩

end Papers.arxiv_2610_06925
