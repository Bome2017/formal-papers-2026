module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05067.Basic

import Mathlib.Tactic.FinCases

/-!
# Odd-Length Finite Stick-Breaking BET Sequences

This module formalizes the optimal finite stick-breaking constants, finite BET sequence
predicates, the explicit `3`-BET family with non-uniqueness witnesses, and the intermediate
stick-length uniqueness and general existence theory for odd-length `(2n - 1)`-BET sequences on
`UnitAddCircle` from Brethouwer, Buijsrogge, and Fokkink, "Finite Stick Breaking Sequences"
(`arXiv:2610.05067`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_05067.oddBETConst`, `Papers.arxiv_2610_05067.evenBETConst`: optimal
  harmonic prefix constants `Λ_{2n-1} = 1 / H_{n-1}^{2n-1}` and `λ_{2n} = 1 / (2 H_n^{2n})`.
* `Papers.arxiv_2610_05067.IsOddBETSeq`, `Papers.arxiv_2610_05067.IsEvenBETSeq`: odd-length
  `(2n - 1)`-BET and even-length `2n`-BET finite sequence predicates.
* `Papers.arxiv_2610_05067.example3BET`, `Papers.arxiv_2610_05067.isOddBETSeq_example3BET`,
  `Papers.arxiv_2610_05067.not_finStickLengthEquiv_example3BET`: explicit one-parameter `3`-BET
  family and non-uniqueness witness up to stick-length equivalence.
* `Papers.arxiv_2610_05067.oddBETMidSticks`,
  `Papers.arxiv_2610_05067.finStickLengths_mid_of_prefixScaledMax_eq`,
  `Papers.arxiv_2610_05067.finStickLengths_mid_of_isOddBETSeq`,
  `Papers.arxiv_2610_05067.exists_isOddBETSeq`: uniqueness of the intermediate step-`n` stick
  lengths and existence of `(2n - 1)`-BET sequences for all `n ≥ 1`.

## Source correspondence

* Section 4: `oddBETConst`, `evenBETConst`, `IsOddBETSeq`,
  `IsEvenBETSeq`.
* Section 4 (`finiteBETs.tex:317-325`, `L370`): `example3BET`, `injective_example3BET`,
  `two_mul_finStickMax_example3BET`, `three_mul_finStickMax_example3BET`,
  `prefixScaledMax_example3BET`, `isOddBETSeq_example3BET`,
  `not_finStickLengthEquiv_example3BET`, `exists_pair_isOddBETSeq_not_finStickLengthEquiv`.
* Section 4 (`\label{nsticks}` and `\label{thm:fin1}`): `oddBETMidSticks`,
  `finStickLengths_mid_of_prefixScaledMax_eq`, `finStickLengths_mid_of_isOddBETSeq`,
  `exists_isOddBETSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Optimal finite constants and finite BET sequence predicates -/

/-- The optimal rescaled maximum stick-length constant `1 / H_{n-1}^{2n-1}` for odd horizon
`2 * n - 1`. -/
noncomputable def oddBETConst (n : ℕ) : ℝ :=
  1 / harmonicDiff (2 * n - 1) (n - 1)

/-- Unfolding identity for `oddBETConst`. -/
theorem oddBETConst_def (n : ℕ) :
    oddBETConst n = 1 / harmonicDiff (2 * n - 1) (n - 1) := by rfl

/-- For `1 ≤ n`, `oddBETConst n` is strictly positive. -/
theorem oddBETConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < oddBETConst n :=
  div_pos zero_lt_one (harmonicDiff_pos (by omega))

/-- At `n = 1`, `oddBETConst 1 = 1`. -/
@[simp]
theorem oddBETConst_one : oddBETConst 1 = 1 := by
  rw [oddBETConst_def, harmonicDiff_odd_eq_sum le_rfl]; norm_num

/-- At `n = 2`, `oddBETConst 2 = 6 / 5`. -/
theorem oddBETConst_two : oddBETConst 2 = 6 / 5 := by
  rw [oddBETConst_def, harmonicDiff_odd_eq_sum (by decide)]; norm_num [Finset.sum_range_succ]

/-- The optimal rescaled minimum stick-length constant `1 / (2 * H_n^{2n})` for even horizon
`2 * n`. -/
noncomputable def evenBETConst (n : ℕ) : ℝ :=
  1 / (2 * harmonicDiff (2 * n) n)

/-- Unfolding identity for `evenBETConst`. -/
theorem evenBETConst_def (n : ℕ) :
    evenBETConst n = 1 / (2 * harmonicDiff (2 * n) n) := by rfl

/-- For `1 ≤ n`, `evenBETConst n` is strictly positive. -/
theorem evenBETConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < evenBETConst n :=
  div_pos zero_lt_one (mul_pos zero_lt_two (harmonicDiff_pos (by omega)))

/-- At `n = 1`, `evenBETConst 1 = 1`. -/
@[simp]
theorem evenBETConst_one : evenBETConst 1 = 1 := by
  rw [evenBETConst_def, harmonicDiff_even_eq_sum 1]; norm_num

/-- At `n = 2`, `evenBETConst 2 = 6 / 7`. -/
theorem evenBETConst_two : evenBETConst 2 = 6 / 7 := by
  rw [evenBETConst_def, harmonicDiff_even_eq_sum 2]; norm_num [Finset.sum_range_succ]

/-- An odd-length sequence `a : Fin (2 * n - 1) → UnitAddCircle` is a `(2n - 1)`-BET sequence if
it is injective, attains the optimal rescaled maximum `prefixScaledMax a = oddBETConst n`, and
maintains stick ratio strictly below `2` at every prefix `1 ≤ k ≤ 2 * n - 1`. -/
def IsOddBETSeq (n : ℕ) (a : Fin (2 * n - 1) → UnitAddCircle) : Prop :=
  Function.Injective a ∧
    prefixScaledMax a = oddBETConst n ∧
    ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ 2 * n - 1) → finStickRatio a k hk < 2

/-- Unfolding characterization of `IsOddBETSeq`. -/
theorem isOddBETSeq_def (n : ℕ) (a : Fin (2 * n - 1) → UnitAddCircle) :
    IsOddBETSeq n a ↔
      Function.Injective a ∧
        prefixScaledMax a = oddBETConst n ∧
        ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ 2 * n - 1) → finStickRatio a k hk < 2 := by rfl

/-- Characterization of `IsOddBETSeq` via `prefixMaxRatio a < 2` for `1 ≤ n`. -/
@[simp]
theorem isOddBETSeq_iff_prefixMaxRatio {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n - 1) → UnitAddCircle} :
    IsOddBETSeq n a ↔
      Function.Injective a ∧ prefixScaledMax a = oddBETConst n ∧ prefixMaxRatio a < 2 := by
  rw [isOddBETSeq_def, prefixMaxRatio_lt_iff (by omega : 1 ≤ 2 * n - 1)]

/-- An even-length sequence `a : Fin (2 * n) → UnitAddCircle` is a `2n`-BET sequence if it is
injective, attains the optimal rescaled minimum `prefixScaledMin a = evenBETConst n`, and
maintains stick ratio strictly below `2` at every prefix `1 ≤ k ≤ 2 * n`. -/
def IsEvenBETSeq (n : ℕ) (a : Fin (2 * n) → UnitAddCircle) : Prop :=
  Function.Injective a ∧
    prefixScaledMin a = evenBETConst n ∧
    ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ 2 * n) → finStickRatio a k hk < 2

/-- Unfolding characterization of `IsEvenBETSeq`. -/
theorem isEvenBETSeq_def (n : ℕ) (a : Fin (2 * n) → UnitAddCircle) :
    IsEvenBETSeq n a ↔
      Function.Injective a ∧
        prefixScaledMin a = evenBETConst n ∧
        ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ 2 * n) → finStickRatio a k hk < 2 := by rfl

/-- Characterization of `IsEvenBETSeq` via `prefixMaxRatio a < 2` for `1 ≤ n`. -/
@[simp]
theorem isEvenBETSeq_iff_prefixMaxRatio {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n) → UnitAddCircle} :
    IsEvenBETSeq n a ↔
      Function.Injective a ∧ prefixScaledMin a = evenBETConst n ∧ prefixMaxRatio a < 2 := by
  rw [isEvenBETSeq_def, prefixMaxRatio_lt_iff (by omega : 1 ≤ 2 * n)]

/-! ### Private sorted-list, gluing-iteration, and coordinate helpers -/

private theorem finStickLengths_congr {N k₁ k₂ : ℕ} (a : Fin N → UnitAddCircle)
    (hk : k₁ = k₂) (h₁ : k₁ ≤ N) (h₂ : k₂ ≤ N) :
    finStickLengths a k₁ h₁ = finStickLengths a k₂ h₂ := by
  subst hk; rfl

private theorem sum_oddBETConst_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, oddBETConst n / ((n + k : ℕ) : ℝ) = 1 := by
  have hpos : harmonicDiff (2 * n - 1) (n - 1) ≠ 0 := (harmonicDiff_pos (by omega)).ne'
  calc ∑ k ∈ Finset.range n, oddBETConst n / ((n + k : ℕ) : ℝ)
      = oddBETConst n * ∑ k ∈ Finset.range n, 1 / ((n + k : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ (mul_one_div _ _).symm)
    _ = oddBETConst n * harmonicDiff (2 * n - 1) (n - 1) := by rw [harmonicDiff_odd_eq_sum hn]
    _ = 1 := by rw [oddBETConst_def, one_div_mul_cancel hpos]

private theorem list_head_le_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (hne : l ≠ []) {x : ℝ} (hx : x ∈ l) : l.head hne ≤ x := by
  cases l with
  | nil => contradiction
  | cons a as =>
    exact (List.mem_cons.mp hx).elim (fun h ↦ h.ge) ((List.pairwise_cons.mp hl).1 x)

private theorem list_le_getLast_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (hne : l ≠ []) {x : ℝ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  induction l generalizing x with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => rw [List.mem_singleton.mp hx]; simp
    | cons b bs =>
      rw [List.pairwise_cons] at hl
      rw [List.getLast_cons (List.cons_ne_nil b bs)]
      exact (List.mem_cons.mp hx).elim
        (fun h ↦ h ▸ (hl.1 b List.mem_cons_self).trans
          (ih hl.2 (List.cons_ne_nil _ _) List.mem_cons_self))
        (ih hl.2 (List.cons_ne_nil _ _))

private theorem finStickMin_and_Max_of_sorted_list {N m : ℕ} {a : Fin N → UnitAddCircle}
    (hm1 : 1 ≤ m) (hm : m ≤ N) {l : List ℝ} (hl_sort : l.Pairwise (· ≤ ·))
    (hlen : finStickLengths a m hm = ↑l) :
    ∃ hne : l ≠ [],
      finStickMin a m hm = l.head hne ∧ finStickMax a m hm = l.getLast hne := by
  have hcard : l.length = m := by simpa using (congrArg Multiset.card hlen).symm
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hne, ?_, ?_⟩
  · rw [finStickMin_def]
    refine le_antisymm
      (tupleStickMin_le_of_mem (by rw [← finStickLengths_def, hlen]; exact List.head_mem hne)) ?_
    rw [le_tupleStickMin_iff hm1]
    intro x hx; rw [← finStickLengths_def, hlen, Multiset.mem_coe] at hx
    exact list_head_le_of_pairwise hl_sort hne hx
  · rw [finStickMax_def]
    refine le_antisymm ?_
      (le_tupleStickMax_of_mem (by rw [← finStickLengths_def, hlen]; exact List.getLast_mem hne))
    rw [tupleStickMax_le_iff hm1]
    intro x hx; rw [← finStickLengths_def, hlen, Multiset.mem_coe] at hx
    exact list_le_getLast_of_pairwise hl_sort hne hx

private theorem sum_attach_get_eq_getD {n : ℕ} (l : List ℝ) (f : ℕ → ℕ)
    (hf : ∀ k, k ∈ Finset.range n → f k < l.length) :
    ∑ x ∈ (Finset.range n).attach, l.get ⟨f x.1, hf x.1 x.2⟩ =
      ∑ k ∈ Finset.range n, l.getD (f k) 0 := by
  rw [← Finset.sum_attach (Finset.range n) (fun k ↦ l.getD (f k) 0)]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have hk := hf x.1 x.2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem sum_range_getD_eq_sum {n : ℕ} (l : List ℝ) (hlen : l.length = n) :
    ∑ k ∈ Finset.range n, l.getD k 0 = l.sum := by
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp hlen]
  | succ m ih =>
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      rw [Finset.sum_range_succ', List.getD_cons_zero, add_comm, List.sum_cons]
      simpa using ih xs (by simpa using hlen)

private theorem exists_finSeq_of_finStickChain {N : ℕ} (hN : 1 ≤ N) (S : ℕ → Multiset ℝ)
    (h1 : S 1 = {1})
    (hstep : ∀ m : ℕ, 1 ≤ m → m < N →
      ∃ L ∈ S m, ∃ p₁ > 0, ∃ p₂ > 0, p₁ + p₂ = L ∧ S (m + 1) = (S m).erase L + {p₁, p₂}) :
    ∃ a : Fin N → UnitAddCircle, Function.Injective a ∧
      ∀ (m : ℕ), 1 ≤ m → (hm : m ≤ N) → finStickLengths a m hm = S m := by
  obtain ⟨a, ha_inj, ha_len⟩ := exists_finSeq_of_stickChain hN (fun k : Fin N ↦ S (k.1 + 1)) h1
    (fun k hk ↦ hstep (k + 1) (by omega) (by omega))
  refine ⟨a, ha_inj, fun m hm1 hm ↦ ?_⟩
  have hk := ha_len ⟨m - 1, by omega⟩
  have hsub : m - 1 + 1 = m := by omega
  have hpref : tupleStickLengths (fun i : Fin (m - 1 + 1) ↦ a ⟨i.1, by omega⟩) =
      finStickLengths a (m - 1 + 1) (by omega) := by
    rw [finStickLengths_def, finPrefix_def]
  dsimp only at hk
  rw [hpref, finStickLengths_congr a hsub (by omega) hm, hsub] at hk
  exact hk

private def dupList : List ℝ → List ℝ
  | [] => []
  | x :: xs => x :: x :: dupList xs

private theorem dupList_props (l : List ℝ) :
    (dupList l).length = 2 * l.length ∧
      (∀ y, y ∈ dupList l ↔ y ∈ l) ∧
      (l.Pairwise (· ≤ ·) → (dupList l).Pairwise (· ≤ ·)) := by
  induction l with
  | nil => simp [dupList]
  | cons x xs ih =>
    obtain ⟨hlen, hmem, hsort⟩ := ih
    refine ⟨by simp [dupList, hlen]; ring, ?_, fun hp ↦ ?_⟩
    · intro y; simp [dupList, hmem y]
    · rw [List.pairwise_cons] at hp
      have hm : ∀ y ∈ dupList xs, x ≤ y := fun y hy ↦ hp.1 y ((hmem y).mp hy)
      simp only [dupList, List.pairwise_cons]
      exact ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e.ge) (hm y), hm, hsort hp.2⟩

private noncomputable def glueTwoShortest : List ℝ → List ℝ
  | x :: y :: rest => rest ++ [x + y]
  | l => l

private noncomputable def iterGlue (l₀ : List ℝ) : ℕ → List ℝ
  | 0 => l₀
  | d + 1 => glueTwoShortest (iterGlue l₀ d)

private theorem glueTwoShortest_split {x y : ℝ} (rest : List ℝ) :
    x + y ∈ (↑(rest ++ [x + y]) : Multiset ℝ) ∧
      ((↑(rest ++ [x + y]) : Multiset ℝ).erase (x + y)) + {x, y} =
        (↑(x :: y :: rest) : Multiset ℝ) := by
  have hcoe : (↑(rest ++ [x + y]) : Multiset ℝ) = (x + y) ::ₘ ↑rest := by
    rw [← Multiset.coe_add, add_comm]; rfl
  exact ⟨by simp, by rw [hcoe, Multiset.erase_cons_head, add_comm]; simp [Multiset.cons_add]⟩

private theorem tupleStickLengths_pair_Ico {x₀ x₁ : ℝ}
    (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h1 : x₁ < 1) :
    tupleStickLengths ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle)] =
      {x₁ - x₀, x₀ + 1 - x₁} := by
  have hfun : ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle)] =
      fun i : Fin 2 ↦ (![x₀, x₁] i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have hmono : Monotone ![x₀, x₁] := Fin.monotone_iff_le_succ.mpr (fun i ↦ by
    fin_cases i; exact h01)
  have hIco : ∀ i : Fin 2, ![x₀, x₁] i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩
  rw [hfun, tupleStickLengths_of_monotone_Ico (by decide) ![x₀, x₁] hmono hIco,
    show (Finset.range 2).val = 0 ::ₘ 1 ::ₘ 0 by decide]
  simp

private theorem tupleStickLengths_triple_Ico {x₀ x₁ x₂ : ℝ}
    (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ < 1) :
    tupleStickLengths ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle), (x₂ : UnitAddCircle)] =
      {x₁ - x₀, x₂ - x₁, x₀ + 1 - x₂} := by
  have hfun : ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle), (x₂ : UnitAddCircle)] =
      fun i : Fin 3 ↦ (![x₀, x₁, x₂] i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have hmono : Monotone ![x₀, x₁, x₂] := Fin.monotone_iff_le_succ.mpr (fun i ↦ by
    fin_cases i
    · exact h01
    · exact h12)
  have hIco : ∀ i : Fin 3, ![x₀, x₁, x₂] i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩
  rw [hfun, tupleStickLengths_of_monotone_Ico (by decide) ![x₀, x₁, x₂] hmono hIco,
    show (Finset.range 3).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 by decide]
  simp

/-! ### Concrete horizon-`3` family and non-uniqueness witness -/

/-- One-parameter family `![0, 3/5, x]` of length-`3` breakpoint sequences attaining the optimal
rescaled maximum `oddBETConst 2 = 6 / 5` for `x ∈ [1/5, 2/5]`. -/
noncomputable def example3BET (x : ℝ) : Fin 3 → UnitAddCircle :=
  ![0, ((3 / 5 : ℝ) : UnitAddCircle), (x : UnitAddCircle)]

/-- Unfolding identity for `example3BET`. -/
theorem example3BET_def (x : ℝ) :
    example3BET x = ![0, ((3 / 5 : ℝ) : UnitAddCircle), (x : UnitAddCircle)] := by rfl

private theorem finStickLengths_two_example3BET (x : ℝ) :
    finStickLengths (example3BET x) 2 (by decide) = ↑[(2 / 5 : ℝ), 3 / 5] := by
  have hp : finPrefix (example3BET x) 2 (by decide) =
      ![((0 : ℝ) : UnitAddCircle), ((3 / 5 : ℝ) : UnitAddCircle)] := by
    ext i; fin_cases i <;> simp [example3BET]
  rw [finStickLengths_def, hp, tupleStickLengths_pair_Ico le_rfl (by norm_num) (by norm_num)]
  norm_num
  exact Multiset.cons_swap (3 / 5 : ℝ) (2 / 5) 0

private theorem finStickLengths_three_example3BET {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    finStickLengths (example3BET x) 3 le_rfl = {x, 3 / 5 - x, 2 / 5} := by
  have hperm :
      (![((0 : ℝ) : UnitAddCircle), (x : UnitAddCircle), ((3 / 5 : ℝ) : UnitAddCircle)] ∘
        Equiv.swap (1 : Fin 3) 2) = example3BET x := by
    ext i; fin_cases i <;> simp [example3BET, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
  rw [finStickLengths_def, finPrefix_self, ← hperm, tupleStickLengths_perm,
    tupleStickLengths_triple_Ico le_rfl (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)]
  ring_nf

/-- For `x ∈ [1/5, 2/5]`, `example3BET x` is injective on `Fin 3`. -/
theorem injective_example3BET {x : ℝ} (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    Function.Injective (example3BET x) := by
  rw [← forall_pos_tupleStickLengths_iff_injective]
  have hlen := finStickLengths_three_example3BET hx
  rw [finStickLengths_def, finPrefix_self] at hlen
  rw [hlen]
  intro y hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> linarith [hx.1, hx.2]

/-- At step `2`, `2 * finStickMax (example3BET x) 2 _ = 6 / 5`. -/
theorem two_mul_finStickMax_example3BET (x : ℝ) :
    2 * finStickMax (example3BET x) 2 (by decide) = 6 / 5 := by
  obtain ⟨_, _, hMax⟩ := finStickMin_and_Max_of_sorted_list (by decide) (by decide)
    (by simp; norm_num) (finStickLengths_two_example3BET x)
  rw [hMax]; norm_num

/-- For `x ∈ [1/5, 2/5]`, `3 * finStickMax (example3BET x) 3 le_rfl = 6 / 5`. -/
theorem three_mul_finStickMax_example3BET {x : ℝ} (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    3 * finStickMax (example3BET x) 3 le_rfl = 6 / 5 := by
  have hmax : finStickMax (example3BET x) 3 le_rfl = 2 / 5 := by
    rw [finStickMax_def]
    refine le_antisymm ?_ (le_tupleStickMax_of_mem ?_)
    · rw [tupleStickMax_le_iff (by decide)]
      intro y hy
      rw [← finStickLengths_def, finStickLengths_three_example3BET hx] at hy
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> linarith [hx.1, hx.2]
    · rw [← finStickLengths_def, finStickLengths_three_example3BET hx]; simp
  rw [hmax]; norm_num

/-- For `x ∈ [1/5, 2/5]`, `prefixScaledMax (example3BET x) = oddBETConst 2`. -/
theorem prefixScaledMax_example3BET {x : ℝ} (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    prefixScaledMax (example3BET x) = oddBETConst 2 := by
  rw [oddBETConst_two]
  refine le_antisymm ?_ ?_
  · rw [prefixScaledMax_le_iff (by decide)]
    intro k hk1 hk3
    rcases k with _ | _ | _ | _ | k <;> try omega
    · have hl1 : finStickLengths (example3BET x) 1 hk3 = ↑[(1 : ℝ)] := by
        simp [finStickLengths_def]
      obtain ⟨_, _, hMax⟩ := finStickMin_and_Max_of_sorted_list le_rfl hk3 (by simp) hl1
      rw [hMax]; norm_num
    · push_cast; exact (two_mul_finStickMax_example3BET x).le
    · push_cast; exact (three_mul_finStickMax_example3BET hx).le
  · have hle := le_prefixScaledMax (example3BET x) (i := 2) (by decide) (by decide)
    push_cast at hle
    linarith [hle, two_mul_finStickMax_example3BET x]

/-- For `x ∈ (1/5, 2/5)`, `example3BET x` is a `3`-BET sequence (`IsOddBETSeq 2`). -/
theorem isOddBETSeq_example3BET {x : ℝ} (hx : x ∈ Set.Ioo (1 / 5 : ℝ) (2 / 5)) :
    IsOddBETSeq 2 (example3BET x) := by
  have hxIcc : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := ⟨hx.1.le, hx.2.le⟩
  refine ⟨injective_example3BET hxIcc, prefixScaledMax_example3BET hxIcc, ?_⟩
  intro k hk1 hk3
  rw [finStickRatio_def]
  rcases k with _ | _ | _ | _ | k <;> try omega
  · have hl1 : finStickLengths (example3BET x) 1 hk3 = ↑[(1 : ℝ)] := by
      simp [finStickLengths_def]
    obtain ⟨_, hMin, hMax⟩ := finStickMin_and_Max_of_sorted_list le_rfl hk3 (by simp) hl1
    rw [hMax, hMin]; norm_num
  · obtain ⟨_, hMin, hMax⟩ := finStickMin_and_Max_of_sorted_list (by decide) hk3
      (by simp; norm_num) (finStickLengths_two_example3BET x)
    rw [hMax, hMin]; norm_num
  · have hmax : finStickMax (example3BET x) 3 hk3 = 2 / 5 := by
      linarith [three_mul_finStickMax_example3BET hxIcc]
    have hmem : finStickMin (example3BET x) 3 hk3 ∈ ({x, 3 / 5 - x, 2 / 5} : Multiset ℝ) := by
      rw [← finStickLengths_three_example3BET hxIcc, finStickMin_def, finStickLengths_def]
      exact tupleStickMin_mem (by decide) _
    have hmin_gt : 1 / 5 < finStickMin (example3BET x) 3 hk3 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> linarith [hx.1, hx.2]
    rw [hmax, div_lt_iff₀ (by linarith)]; linarith

/-- Distinct parameters `1 / 4` and `3 / 10` in `(1 / 5, 2 / 5)` yield `3`-BET sequences that are
not equivalent up to stick lengths, witnessing non-uniqueness of `(2n - 1)`-BET sequences after
step `n`. -/
theorem not_finStickLengthEquiv_example3BET :
    ¬ FinStickLengthEquiv (example3BET (1 / 4)) (example3BET (3 / 10)) := by
  intro hequiv
  rw [finStickLengthEquiv_def] at hequiv
  have h3 := hequiv 3 (by decide) le_rfl
  rw [finStickLengths_three_example3BET ⟨by norm_num, by norm_num⟩,
    finStickLengths_three_example3BET ⟨by norm_num, by norm_num⟩] at h3
  have hmem : (1 / 4 : ℝ) ∈ ({(3 / 10 : ℝ), 3 / 5 - 3 / 10, 2 / 5} : Multiset ℝ) := by
    rw [← h3]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h | h <;> norm_num at h

/-- There exist two `3`-BET sequences (`IsOddBETSeq 2`) that are not stick-length equivalent. -/
theorem exists_pair_isOddBETSeq_not_finStickLengthEquiv :
    ∃ a b : Fin 3 → UnitAddCircle,
      IsOddBETSeq 2 a ∧ IsOddBETSeq 2 b ∧ ¬ FinStickLengthEquiv a b :=
  ⟨example3BET (1 / 4), example3BET (3 / 10),
    isOddBETSeq_example3BET ⟨by norm_num, by norm_num⟩,
    isOddBETSeq_example3BET ⟨by norm_num, by norm_num⟩,
    not_finStickLengthEquiv_example3BET⟩

/-! ### Odd-length `(2n - 1)`-BET sequences: step-`n` uniqueness and existence -/

/-- The canonical multiset of `n` intermediate stick lengths
`{oddBETConst n / j | n ≤ j < 2 * n}` attained after `n` breaks by every `(2n - 1)`-BET
sequence. -/
noncomputable def oddBETMidSticks (n : ℕ) : Multiset ℝ :=
  (Finset.Ico n (2 * n)).val.map (fun j : ℕ ↦ oddBETConst n / (j : ℝ))

/-- Unfolding identity for `oddBETMidSticks`. -/
theorem oddBETMidSticks_def (n : ℕ) :
    oddBETMidSticks n =
      (Finset.Ico n (2 * n)).val.map (fun j : ℕ ↦ oddBETConst n / (j : ℝ)) := by rfl

/-- Cardinality of `oddBETMidSticks n` is `n`. -/
@[simp]
theorem card_oddBETMidSticks (n : ℕ) : (oddBETMidSticks n).card = n := by
  simp [oddBETMidSticks]; omega

private noncomputable def oddMidRem (n r : ℕ) : List ℝ :=
  (List.range (n - r)).map (fun i : ℕ ↦ oddBETConst n / ((2 * n - 1 - i : ℕ) : ℝ))

private theorem coe_oddMidRem_zero (n : ℕ) :
    (↑(oddMidRem n 0) : Multiset ℝ) = oddBETMidSticks n := by
  have hbij : (Finset.range n).val.map (fun i : ℕ ↦ 2 * n - 1 - i) =
      (Finset.Ico n (2 * n)).val := by
    refine (Multiset.Nodup.ext ?_ (Finset.nodup _)).mpr (fun j ↦ ?_)
    · exact (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mpr
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp at hi₁ hi₂; omega)
    · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hj1, hj2⟩ ↦ ⟨2 * n - 1 - j, by omega, by omega⟩⟩
  rw [oddBETMidSticks, ← hbij, Multiset.map_map]
  simp only [oddMidRem, Nat.sub_zero, Finset.range_val]
  rfl

/-- Every sequence `a : Fin (2 * n - 1) → UnitAddCircle` (`1 ≤ n`) attaining
`prefixScaledMax a = oddBETConst n` has step-`n` stick lengths `oddBETMidSticks n` and satisfies
`finStickMax a (n + k) _ = oddBETConst n / (n + k)` for all `k < n`. -/
theorem finStickLengths_mid_of_prefixScaledMax_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n - 1) → UnitAddCircle} (hmax : prefixScaledMax a = oddBETConst n) :
    finStickLengths a n (by omega) = oddBETMidSticks n ∧
      ∀ (k : ℕ) (hk : k < n),
        finStickMax a (n + k) (by omega) = oddBETConst n / ((n + k : ℕ) : ℝ) := by
  let l := (finStickLengths a n (by omega)).sort (· ≤ ·)
  have hl_len : l.length = n := by simp [l]
  have hl_sum : l.sum = 1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, sum_finStickLengths a hn (by omega)]
  have hterm_le : ∀ x ∈ (Finset.range n).attach,
      l.get ⟨n - 1 - x.1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ ≤
        oddBETConst n / ((n + x.1 : ℕ) : ℝ) := by
    intro x _
    have hx_lt : x.1 < n := Finset.mem_range.mp x.2
    refine (sort_finStickLengths_get_le_finStickMax a (by omega) hx_lt (by omega)).trans ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_prefixScaledMax a (by omega) (by omega)).trans hmax.le
  have hsum_lhs : ∑ x ∈ (Finset.range n).attach,
      l.get ⟨n - 1 - x.1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ = 1 := by
    have hgetD := sum_attach_get_eq_getD (n := n) l (fun k ↦ n - 1 - k)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
    rw [hgetD, Finset.sum_range_reflect (fun k ↦ l.getD k 0) n,
      sum_range_getD_eq_sum l hl_len, hl_sum]
  have hsum_rhs : ∑ x ∈ (Finset.range n).attach, oddBETConst n / ((n + x.1 : ℕ) : ℝ) = 1 := by
    rw [Finset.sum_attach (Finset.range n) (fun k ↦ oddBETConst n / ((n + k : ℕ) : ℝ))]
    exact sum_oddBETConst_div hn
  have hall_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp (hsum_lhs.trans hsum_rhs.symm)
  have hpoint : ∀ (k : ℕ) (hk : k < n),
      l.get ⟨n - 1 - k, by simp [l]; omega⟩ = oddBETConst n / ((n + k : ℕ) : ℝ) ∧
        finStickMax a (n + k) (by omega) = oddBETConst n / ((n + k : ℕ) : ℝ) := by
    intro k hk
    have heq := hall_eq ⟨k, Finset.mem_range.mpr hk⟩ (Finset.mem_attach _ _)
    have h1 := sort_finStickLengths_get_le_finStickMax a (by omega) hk (by omega)
    have h2 : finStickMax a (n + k) (by omega) ≤ oddBETConst n / ((n + k : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_prefixScaledMax a (by omega) (by omega)).trans hmax.le
    exact ⟨heq, le_antisymm h2 (heq ▸ h1)⟩
  refine ⟨?_, fun k hk ↦ (hpoint k hk).2⟩
  have hl_eq : l = oddMidRem n 0 := by
    refine List.ext_get (by simp [hl_len, oddMidRem]) (fun i hi1 _ ↦ ?_)
    have hi : i < n := by simpa [hl_len] using hi1
    have hget := (hpoint (n - 1 - i) (by omega)).1
    simp only [oddMidRem, Nat.sub_zero, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    simpa [List.get_eq_getElem, show n - 1 - (n - 1 - i) = i by omega,
      show n + (n - 1 - i) = 2 * n - 1 - i by omega] using hget
  rw [← Multiset.sort_eq (finStickLengths a n (by omega)) (· ≤ ·),
    show (finStickLengths a n (by omega)).sort (· ≤ ·) = l from rfl, hl_eq, coe_oddMidRem_zero n]

/-- Every `(2n - 1)`-BET sequence has intermediate stick lengths `oddBETMidSticks n` after `n`
breaks and satisfies `finStickMax a (n + k) _ = oddBETConst n / (n + k)` for all `k < n`. -/
theorem finStickLengths_mid_of_isOddBETSeq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n - 1) → UnitAddCircle} (ha : IsOddBETSeq n a) :
    finStickLengths a n (by omega) = oddBETMidSticks n ∧
      ∀ (k : ℕ) (hk : k < n),
        finStickMax a (n + k) (by omega) = oddBETConst n / ((n + k : ℕ) : ℝ) :=
  finStickLengths_mid_of_prefixScaledMax_eq hn ha.2.1

private noncomputable def oddBackSteps (n d : ℕ) : List ℝ :=
  iterGlue (oddMidRem n 0) d

private noncomputable def oddBisectedHalf (n : ℕ) : ℕ → List ℝ
  | 0 => []
  | r + 1 => oddBETConst n / ((2 * (n + r) : ℕ) : ℝ) :: oddBisectedHalf n r

private noncomputable def oddForwardList (n r : ℕ) : List ℝ :=
  dupList (oddBisectedHalf n r) ++ oddMidRem n r

private theorem oddBackSteps_props {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (oddBackSteps n d).length = n - d ∧
      (oddBackSteps n d).Pairwise (· ≤ ·) ∧
      (oddBackSteps n d).sum = 1 ∧
      ∀ (i : ℕ) (hi : i < (oddBackSteps n d).length),
        oddBETConst n / ((2 * (n - d) - i : ℕ) : ℝ) < (oddBackSteps n d)[i] ∧
          (oddBackSteps n d)[i] ≤ oddBETConst n / ((2 * (n - d) - 1 - i : ℕ) : ℝ) := by
  have hLam : 0 < oddBETConst n := oddBETConst_pos hn
  induction d with
  | zero =>
    have hsort₀ : (oddMidRem n 0).Pairwise (· ≤ ·) := by
      simp only [oddMidRem, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := n - 0))
      intro a b ha hb hab; rw [List.mem_range] at ha hb
      exact div_le_div_of_nonneg_left hLam.le (by exact_mod_cast (by omega : 0 < 2 * n - 1 - b))
        (by exact_mod_cast (by omega : 2 * n - 1 - b ≤ 2 * n - 1 - a))
    have hsum₀ : (oddMidRem n 0).sum = 1 := by
      rw [← Multiset.sum_coe, coe_oddMidRem_zero n, oddBETMidSticks, ← Finset.sum_eq_multiset_sum]
      have hmap : Finset.Ico n (2 * n) =
          (Finset.range n).map ⟨fun k ↦ n + k, add_right_injective n⟩ := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - n, by omega, by omega⟩,
          fun ⟨k, hk, hkj⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hmap, Finset.sum_map]; exact sum_oddBETConst_div hn
    simp only [oddBackSteps, iterGlue, Nat.sub_zero]
    refine ⟨by simp [oddMidRem], hsort₀, hsum₀, fun i hi ↦ ?_⟩
    have hi_lt : i < n := by simp [oddMidRem] at hi; omega
    simp only [oddMidRem, Nat.sub_zero, List.getElem_map, List.getElem_range]
    exact ⟨div_lt_div_of_pos_left hLam (by exact_mod_cast (by omega : 0 < 2 * n - 1 - i))
        (by exact_mod_cast (by omega : 2 * n - 1 - i < 2 * n - i)), le_rfl⟩
  | succ d ih =>
    obtain ⟨hlen, hsort, hsum, hbounds⟩ := ih (by omega)
    let m := n - (d + 1)
    have hm1 : 1 ≤ m := by omega
    have hlen' : (oddBackSteps n d).length = m + 1 := by omega
    rcases hlist : oddBackSteps n d with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rw [hlist] at hlen'; simp at hlen'
    · rw [hlist] at hlen'; simp at hlen'; omega
    · have hrest_len : rest.length = m - 1 := by rw [hlist] at hlen'; simp at hlen'; omega
      have hnm : n - d = m + 1 := by omega
      have hx_b := hbounds 0 (by omega)
      have hy_b := hbounds 1 (by omega)
      simp only [hlist, List.getElem_cons_zero, List.getElem_cons_succ, hnm] at hx_b hy_b
      have hcmp1 : oddBETConst n / ((2 * m + 2 : ℕ) : ℝ) <
          oddBETConst n / ((2 * m + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hLam (by positivity)
          (by exact_mod_cast (by omega : 2 * m + 1 < 2 * m + 2))
      have htwice1 : oddBETConst n / ((2 * m + 2 : ℕ) : ℝ) +
          oddBETConst n / ((2 * m + 2 : ℕ) : ℝ) = oddBETConst n / ((m + 1 : ℕ) : ℝ) := by
        have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
        rw [show ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) by push_cast; ring,
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        field_simp [hm_ne]; ring
      have hxy_gt : oddBETConst n / ((m + 1 : ℕ) : ℝ) < x + y := by
        have hx0 : oddBETConst n / ((2 * m + 2 : ℕ) : ℝ) < x := by
          simpa [show 2 * (m + 1) - 0 = 2 * m + 2 by omega] using hx_b.1
        have hy0 : oddBETConst n / ((2 * m + 1 : ℕ) : ℝ) < y := by
          simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hy_b.1
        linarith
      have hcmp2 : oddBETConst n / ((2 * m + 1 : ℕ) : ℝ) <
          oddBETConst n / ((2 * m : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hLam (by exact_mod_cast (by omega : 0 < 2 * m))
          (by exact_mod_cast (by omega : 2 * m < 2 * m + 1))
      have htwice2 : oddBETConst n / ((2 * m : ℕ) : ℝ) +
          oddBETConst n / ((2 * m : ℕ) : ℝ) = oddBETConst n / (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm0]; ring
      have hxy_lt : x + y < oddBETConst n / (m : ℝ) := by
        have hx1 : x ≤ oddBETConst n / ((2 * m + 1 : ℕ) : ℝ) := by
          simpa [show 2 * (m + 1) - 1 - 0 = 2 * m + 1 by omega] using hx_b.2
        have hy1 : y ≤ oddBETConst n / ((2 * m : ℕ) : ℝ) := by
          simpa [show 2 * (m + 1) - 1 - 1 = 2 * m by omega] using hy_b.2
        linarith
      have hrest : ∀ (j : ℕ) (hj : j < rest.length),
          oddBETConst n / ((2 * m - j : ℕ) : ℝ) < rest[j] ∧
            rest[j] ≤ oddBETConst n / ((2 * m - 1 - j : ℕ) : ℝ) := by
        intro j hj
        have hb := hbounds (j + 2) (by omega)
        simp only [hlist, List.getElem_cons_succ, hnm] at hb
        rwa [show 2 * (m + 1) - (j + 2) = 2 * m - j by omega,
          show 2 * (m + 1) - 1 - (j + 2) = 2 * m - 1 - j by omega] at hb
      have hstep_eq : oddBackSteps n (d + 1) = rest ++ [x + y] := by
        rw [oddBackSteps, iterGlue, ← oddBackSteps, hlist, glueTwoShortest]
      rw [hstep_eq]
      refine ⟨by simp [hrest_len]; omega, ?_, ?_, ?_⟩
      · rw [hlist, List.pairwise_cons, List.pairwise_cons] at hsort
        rw [List.pairwise_append]
        refine ⟨hsort.2.2, List.pairwise_singleton _ _, fun z hz w hw ↦ ?_⟩
        rw [List.mem_singleton.mp hw]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have hle_m1 : oddBETConst n / ((2 * m - 1 - j : ℕ) : ℝ) ≤
            oddBETConst n / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hLam.le (by positivity)
            (by exact_mod_cast (by omega : m + 1 ≤ 2 * m - 1 - j))
        linarith [(hrest j hj).2.trans hle_m1, hxy_gt]
      · rw [hlist, List.sum_cons, List.sum_cons] at hsum
        rw [List.sum_append, List.sum_singleton]; linarith
      · intro i hi
        have hi_m : i < m := by simp [hrest_len] at hi; omega
        rcases lt_or_eq_of_le (by omega : i ≤ m - 1) with hlt | rfl
        · have hi_rest : i < rest.length := by omega
          simpa [List.getElem_append_left hi_rest] using hrest i hi_rest
        · have hi_eq : m - 1 = rest.length := hrest_len.symm
          simp only [hi_eq, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton]
          rw [show 2 * m - rest.length = m + 1 by omega,
            show 2 * m - 1 - rest.length = m by omega]
          exact ⟨hxy_gt, hxy_lt.le⟩

private theorem oddForwardList_props {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    (oddForwardList n r).length = n + r ∧
      (oddForwardList n r).Pairwise (· ≤ ·) ∧
      (∀ hne : oddForwardList n r ≠ [],
        (oddForwardList n r).getLast hne = oddBETConst n / ((n + r : ℕ) : ℝ)) ∧
      (∀ hne : oddForwardList n r ≠ [],
        oddBETConst n / ((2 * (n + r) : ℕ) : ℝ) < (oddForwardList n r).head hne) := by
  have hLam : 0 < oddBETConst n := oddBETConst_pos hn
  have hhalf : ∀ t : ℕ, (oddBisectedHalf n t).length = t ∧
      (oddBisectedHalf n t).Pairwise (· ≤ ·) ∧
      ∀ x ∈ oddBisectedHalf n t, oddBETConst n / ((2 * (n + t) : ℕ) : ℝ) < x ∧
        x ≤ oddBETConst n / ((2 * n : ℕ) : ℝ) := by
    intro t; induction t with
    | zero => simp [oddBisectedHalf]
    | succ t ih =>
      obtain ⟨hl, hs, hm⟩ := ih
      have hlt_step : ∀ x ∈ oddBisectedHalf n t,
          oddBETConst n / ((2 * (n + t) : ℕ) : ℝ) ≤ x := fun x hx ↦ (hm x hx).1.le
      refine ⟨by simp [oddBisectedHalf, hl],
        List.pairwise_cons.mpr ⟨hlt_step, hs⟩, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨div_lt_div_of_pos_left hLam (by positivity)
            (by exact_mod_cast (by omega : 2 * (n + t) < 2 * (n + (t + 1)))),
          div_le_div_of_nonneg_left hLam.le (by positivity)
            (by exact_mod_cast (by omega : 2 * n ≤ 2 * (n + t)))⟩
      · exact ⟨(div_lt_div_of_pos_left hLam (by positivity)
          (by exact_mod_cast (by omega : 2 * (n + t) < 2 * (n + (t + 1))))).trans (hm x hx').1,
          (hm x hx').2⟩
  obtain ⟨hhl, hhs, hhm⟩ := hhalf r
  obtain ⟨hdl, hdm, hds⟩ := dupList_props (oddBisectedHalf n r)
  have hrem_decomp : oddMidRem n r =
      oddMidRem n (r + 1) ++ [oddBETConst n / ((n + r : ℕ) : ℝ)] := by
    simp [oddMidRem, show n - r = (n - (r + 1)) + 1 by omega, List.range_succ,
      show 2 * n - 1 - (n - (r + 1)) = n + r by omega]
  have hrem_sort : (oddMidRem n r).Pairwise (· ≤ ·) := by
    simp only [oddMidRem, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := n - r))
    intro a b ha hb hab; rw [List.mem_range] at ha hb
    exact div_le_div_of_nonneg_left hLam.le (by exact_mod_cast (by omega : 0 < 2 * n - 1 - b))
      (by exact_mod_cast (by omega : 2 * n - 1 - b ≤ 2 * n - 1 - a))
  refine ⟨by simp [oddForwardList, hdl, hhl, oddMidRem]; omega, ?_, fun _ ↦ ?_, fun hne ↦ ?_⟩
  · rw [oddForwardList, List.pairwise_append]
    refine ⟨hds hhs, hrem_sort, fun x hx y hy ↦ ?_⟩
    simp only [oddMidRem, List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    calc x ≤ oddBETConst n / ((2 * n : ℕ) : ℝ) := (hhm x ((hdm x).mp hx)).2
      _ ≤ oddBETConst n / ((2 * n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hLam.le (by exact_mod_cast (by omega : 0 < 2 * n - 1))
            (by exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * n))
      _ ≤ oddBETConst n / ((2 * n - 1 - i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hLam.le (by exact_mod_cast (by omega : 0 < 2 * n - 1 - i))
            (by exact_mod_cast (by omega : 2 * n - 1 - i ≤ 2 * n - 1))
  · have heq : oddForwardList n r =
        (dupList (oddBisectedHalf n r) ++ oddMidRem n (r + 1)) ++
          [oddBETConst n / ((n + r : ℕ) : ℝ)] := by
      rw [oddForwardList, hrem_decomp, List.append_assoc]
    simp [heq]
  · rcases r with _ | t
    · have hhead : (oddForwardList n 0).head hne =
          oddBETConst n / ((2 * n - 1 : ℕ) : ℝ) := by
        have hpos_n : 0 < (oddMidRem n 0).length := by simp [oddMidRem]; omega
        have heq0 : oddForwardList n 0 = oddMidRem n 0 := by
          simp [oddForwardList, oddBisectedHalf, dupList]
        have hget0 : (oddMidRem n 0)[0]'hpos_n =
            oddBETConst n / ((2 * n - 1 : ℕ) : ℝ) := by
          simp [oddMidRem]
        simpa [heq0, List.head_eq_getElem] using hget0
      rw [hhead, Nat.add_zero]
      exact div_lt_div_of_pos_left hLam (by exact_mod_cast (by omega : 0 < 2 * n - 1))
        (by exact_mod_cast (by omega : 2 * n - 1 < 2 * n))
    · have hm : (oddForwardList n (t + 1)).head hne ∈ oddBisectedHalf n (t + 1) := by
        simp [oddForwardList, oddBisectedHalf, dupList]
      exact ((hhalf (t + 1)).2.2 _ hm).1

/-- For every `n ≥ 1`, there exists an odd-length `(2n - 1)`-BET sequence
`a : Fin (2 * n - 1) → UnitAddCircle`. -/
theorem exists_isOddBETSeq {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : Fin (2 * n - 1) → UnitAddCircle, IsOddBETSeq n a := by
  have hLam : 0 < oddBETConst n := oddBETConst_pos hn
  let chainList : ℕ → List ℝ := fun m ↦
    if m ≤ n then oddBackSteps n (n - m) else oddForwardList n (m - n)
  let S : ℕ → Multiset ℝ := fun m ↦ ↑(chainList m)
  have hS1 : S 1 = {1} := by
    obtain ⟨hlen, _, hsum, _⟩ := oddBackSteps_props hn (d := n - 1) (by omega)
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : (oddBackSteps n (n - 1)).length = 1)
    rw [hx, List.sum_singleton] at hsum; simp [S, chainList, hn, hx, hsum]
  have hstep : ∀ m : ℕ, 1 ≤ m → m < 2 * n - 1 →
      ∃ L ∈ S m, ∃ p₁ > 0, ∃ p₂ > 0, p₁ + p₂ = L ∧ S (m + 1) = (S m).erase L + {p₁, p₂} := by
    intro m hm1 hm_lt
    rcases lt_or_ge m n with hmn | hnm
    · obtain ⟨hlen, _, _, hbounds⟩ := oddBackSteps_props hn (d := n - (m + 1)) (by omega)
      have hlen2 : (oddBackSteps n (n - (m + 1))).length = m + 1 := by omega
      rcases hlist : oddBackSteps n (n - (m + 1)) with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · rw [hlist] at hlen2; simp at hlen2
      · rw [hlist] at hlen2; simp at hlen2; omega
      · have hd0 : 0 < 2 * (n - (n - (m + 1))) - 0 := by omega
        have hd1 : 0 < 2 * (n - (n - (m + 1))) - 1 := by omega
        have hx_pos : 0 < x := by
          have hb := (hbounds 0 (by omega)).1; simp only [hlist, List.getElem_cons_zero] at hb
          exact lt_trans (div_pos hLam (by exact_mod_cast hd0)) hb
        have hy_pos : 0 < y := by
          have hb := (hbounds 1 (by omega)).1
          simp only [hlist, List.getElem_cons_succ, List.getElem_cons_zero] at hb
          exact lt_trans (div_pos hLam (by exact_mod_cast hd1)) hb
        have hcl_m : chainList m = rest ++ [x + y] := by
          simp only [chainList, hmn.le, ↓reduceIte]
          rw [show n - m = (n - (m + 1)) + 1 by omega,
            oddBackSteps, iterGlue, ← oddBackSteps, hlist, glueTwoShortest]
        have hcl_s : chainList (m + 1) = x :: y :: rest := by
          simp [chainList, show m + 1 ≤ n by omega, hlist]
        obtain ⟨hmem, herase⟩ := glueTwoShortest_split rest
        exact ⟨x + y, by simp [S, hcl_m], x, hx_pos, y, hy_pos, rfl,
          by simpa [S, hcl_m, hcl_s] using herase.symm⟩
    · let r := m - n
      have hcl_m : chainList m = oddForwardList n r := by
        rcases eq_or_lt_of_le hnm with rfl | hgt
        · simp [chainList, r, oddBackSteps, iterGlue, oddForwardList, oddBisectedHalf, dupList]
        · simp [chainList, show ¬ m ≤ n by omega, r]
      have hcl_s : chainList (m + 1) = oddForwardList n (r + 1) := by
        simp [chainList, show ¬ m + 1 ≤ n by omega, show m + 1 - n = r + 1 by omega]
      have hrem_decomp : oddMidRem n r =
          oddMidRem n (r + 1) ++ [oddBETConst n / ((n + r : ℕ) : ℝ)] := by
        simp [oddMidRem, show n - r = (n - (r + 1)) + 1 by omega, List.range_succ,
          show 2 * n - 1 - (n - (r + 1)) = n + r by omega]
      let L := oddBETConst n / ((n + r : ℕ) : ℝ)
      let p := oddBETConst n / ((2 * (n + r) : ℕ) : ℝ)
      have hp_pos : 0 < p := div_pos hLam (by positivity)
      have hpp : p + p = L := by
        dsimp [p, L]; have hnr : ((n + r : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show ((2 * (n + r) : ℕ) : ℝ) = 2 * ((n + r : ℕ) : ℝ) by push_cast; ring]
        field_simp [hnr]; ring
      have hfm : oddForwardList n r =
          (dupList (oddBisectedHalf n r) ++ oddMidRem n (r + 1)) ++ [L] := by
        rw [oddForwardList, hrem_decomp, List.append_assoc]
      have hfs : oddForwardList n (r + 1) =
          p :: p :: (dupList (oddBisectedHalf n r) ++ oddMidRem n (r + 1)) := by
        simp [oddForwardList, oddBisectedHalf, dupList, p]
      obtain ⟨hmem, herase⟩ := glueTwoShortest_split (x := p) (y := p)
        (dupList (oddBisectedHalf n r) ++ oddMidRem n (r + 1))
      rw [hpp] at hmem herase
      exact ⟨L, by simp [S, hcl_m, hfm], p, hp_pos, p, hp_pos, hpp,
        by simpa [S, hcl_m, hcl_s, hfm, hfs] using herase.symm⟩
  obtain ⟨a, ha_inj, ha_len⟩ := exists_finSeq_of_finStickChain (by omega) S hS1 hstep
  have hobs : ∀ (m : ℕ), 1 ≤ m → (hm : m ≤ 2 * n - 1) →
      finStickMax a m hm ≤ oddBETConst n / (m : ℝ) ∧
        oddBETConst n / ((2 * m : ℕ) : ℝ) < finStickMin a m hm := by
    intro m hm1 hm
    rcases le_or_gt m n with hmn | hgt
    · obtain ⟨hlen, hsort, _, hbounds⟩ := oddBackSteps_props hn (d := n - m) (by omega)
      have hcl : finStickLengths a m hm = ↑(oddBackSteps n (n - m)) := by
        simpa [S, chainList, hmn] using ha_len m hm1 hm
      obtain ⟨hne, hMin, hMax⟩ := finStickMin_and_Max_of_sorted_list hm1 hm hsort hcl
      have hnm : n - (n - m) = m := by omega
      have hlen_m : (oddBackSteps n (n - m)).length = m := by omega
      have hb0 := (hbounds 0 (by omega)).1; rw [hnm, Nat.sub_zero] at hb0
      have hb1 := (hbounds (m - 1) (by omega)).2
      rw [hnm, show 2 * m - 1 - (m - 1) = m by omega] at hb1
      exact ⟨by simpa [hMax, List.getLast_eq_getElem, hlen_m] using hb1,
        by simpa [hMin, List.head_eq_getElem] using hb0⟩
    · let r := m - n
      obtain ⟨_, hsort, hlast, hhead⟩ := oddForwardList_props hn (r := r) (by omega)
      have hcl : finStickLengths a m hm = ↑(oddForwardList n r) := by
        simpa [S, chainList, show ¬ m ≤ n by omega, r] using ha_len m hm1 hm
      obtain ⟨hne, hMin, hMax⟩ := finStickMin_and_Max_of_sorted_list hm1 hm hsort hcl
      have hnr : n + r = m := by omega
      exact ⟨by rw [hMax, hlast hne, hnr], by simpa [hMin, hnr] using hhead hne⟩
  refine ⟨a, ha_inj, ?_, fun m hm1 hm ↦ ?_⟩
  · refine le_antisymm ?_ (one_div_harmonicDiff_le_prefixScaledMax hn a)
    rw [prefixScaledMax_le_iff (by omega : 1 ≤ 2 * n - 1)]
    intro m hm1 hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ hm_pos).mp (hobs m hm1 hm).1
  · obtain ⟨hmax_le, hmin_gt⟩ := hobs m hm1 hm
    rw [finStickRatio_def, div_lt_iff₀ (lt_trans (div_pos hLam (by positivity)) hmin_gt)]
    have htwo : 2 * (oddBETConst n / ((2 * m : ℕ) : ℝ)) = oddBETConst n / (m : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm0]
    linarith

end Papers.arxiv_2610_05067
