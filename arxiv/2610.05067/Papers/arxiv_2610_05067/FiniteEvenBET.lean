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

public import Papers.arxiv_2610_05067.FiniteOddBET

import Mathlib.Tactic.FinCases

/-!
# Even-Length Finite Stick-Breaking BET Sequences

This module formalizes the canonical `4`-BET sequence, the impossibility of simultaneous even
prefix optimality across horizons, and the complete existence, stick-length uniqueness, and
greediness theory for even-length `2n`-BET sequences on `UnitAddCircle` from Brethouwer,
Buijsrogge, and Fokkink, "Finite Stick Breaking Sequences" (`arXiv:2610.05067`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_05067.example4BET`, `Papers.arxiv_2610_05067.isEvenBETSeq_example4BET`,
  `Papers.arxiv_2610_05067.finStickLengthEquiv_example4BET_of_prefixScaledMin_eq`,
  `Papers.arxiv_2610_05067.not_exists_forall_prefixScaledMin_eq_evenBETConst`: canonical `4`-BET
  sequence, its stick-length uniqueness at `λ_4(a) = 6 / 7`, suboptimal prefix bounds, and
  impossibility of simultaneous even optimality for infinite sequences.
* `Papers.arxiv_2610_05067.evenBETFinalSticks`,
  `Papers.arxiv_2610_05067.finStickLengths_last_of_prefixScaledMin_eq`,
  `Papers.arxiv_2610_05067.finStickLengths_last_of_isEvenBETSeq`: uniqueness of the `2n` final
  stick lengths.
* `Papers.arxiv_2610_05067.finStickLengthEquiv_of_prefixScaledMin_eq`,
  `Papers.arxiv_2610_05067.exists_isEvenBETSeq`,
  `Papers.arxiv_2610_05067.finStickLengthEquiv_of_isEvenBETSeq`,
  `Papers.arxiv_2610_05067.isGreedyFinStickBreaking_of_isEvenBETSeq`,
  `Papers.arxiv_2610_05067.exists_unique_and_greedy_isEvenBETSeq`: existence, stick-length
  uniqueness, and greediness of `2n`-BET sequences for all `n ≥ 1`.

## Source correspondence

* Section 4 (`finiteBETs.tex:326-340`): `example4BET`, `prefixScaledMin_example4BET`,
  `isEvenBETSeq_example4BET`, `finStickLengthEquiv_example4BET_of_prefixScaledMin_eq`,
  `prefixScaledMax_finPrefix_three_example4BET`,
  `oddBETConst_two_lt_prefixScaledMax_example4BET`,
  `prefixScaledMin_finPrefix_two_example4BET`,
  `prefixScaledMin_finPrefix_two_example4BET_lt_evenBETConst_one`,
  `not_exists_forall_prefixScaledMin_eq_evenBETConst`.
* Section 4 (`\label{2nsticks}`, and `\label{eq:bounds}`):
  `evenBETFinalSticks`, `finStickLengths_last_of_prefixScaledMin_eq`,
  `finStickLengths_last_of_isEvenBETSeq`, `finStickLengthEquiv_of_prefixScaledMin_eq`,
  `exists_isEvenBETSeq`, `finStickLengthEquiv_of_isEvenBETSeq`,
  `isGreedyFinStickBreaking_of_isEvenBETSeq`, `exists_unique_and_greedy_isEvenBETSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Private sorted-list, gluing-iteration, and coordinate helpers -/

private theorem finStickLengths_congr {N k₁ k₂ : ℕ} (a : Fin N → UnitAddCircle)
    (hk : k₁ = k₂) (h₁ : k₁ ≤ N) (h₂ : k₂ ≤ N) :
    finStickLengths a k₁ h₁ = finStickLengths a k₂ h₂ := by
  subst hk; rfl

private theorem sum_two_mul_evenBETConst_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, 2 * evenBETConst n / ((n + 1 + k : ℕ) : ℝ) = 1 := by
  have hpos : harmonicDiff (2 * n) n ≠ 0 := (harmonicDiff_pos (by omega)).ne'
  calc ∑ k ∈ Finset.range n, 2 * evenBETConst n / ((n + 1 + k : ℕ) : ℝ)
      = 2 * evenBETConst n * ∑ k ∈ Finset.range n, 1 / ((n + 1 + k : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ (mul_one_div _ _).symm)
    _ = 2 * evenBETConst n * harmonicDiff (2 * n) n := by rw [harmonicDiff_even_eq_sum]
    _ = 1 := by rw [evenBETConst_def]; field_simp [hpos]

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

private theorem list_sum_pairs {n : ℕ} (l : List ℝ) (hlen : l.length = 2 * n) :
    ∑ k ∈ (Finset.range n).attach,
      (l.get ⟨2 * k.1, by have := Finset.mem_range.mp k.2; omega⟩ +
        l.get ⟨2 * k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩) = l.sum := by
  have hev := sum_attach_get_eq_getD (n := n) l (fun k ↦ 2 * k)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
  have hod := sum_attach_get_eq_getD (n := n) l (fun k ↦ 2 * k + 1)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
  rw [Finset.sum_add_distrib, hev, hod, ← Finset.sum_add_distrib]
  clear hev hod
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp hlen]
  | succ m ih =>
    rcases l with _ | ⟨x, _ | ⟨y, ls⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · rw [Finset.sum_range_succ', add_comm]
      have hshift : ∑ k ∈ Finset.range m,
          ((x :: y :: ls).getD (2 * (k + 1)) 0 + (x :: y :: ls).getD (2 * (k + 1) + 1) 0) =
          ∑ k ∈ Finset.range m, (ls.getD (2 * k) 0 + ls.getD (2 * k + 1) 0) := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        simp [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
      rw [hshift, ih ls (by simp at hlen; omega)]; simp [add_assoc]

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

private theorem tupleStickLengths_quad_Ico {x₀ x₁ x₂ x₃ : ℝ}
    (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h3 : x₃ < 1) :
    tupleStickLengths
        ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle), (x₂ : UnitAddCircle),
          (x₃ : UnitAddCircle)] =
      {x₁ - x₀, x₂ - x₁, x₃ - x₂, x₀ + 1 - x₃} := by
  have hfun :
      ![(x₀ : UnitAddCircle), (x₁ : UnitAddCircle), (x₂ : UnitAddCircle), (x₃ : UnitAddCircle)] =
        fun i : Fin 4 ↦ (![x₀, x₁, x₂, x₃] i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have hmono : Monotone ![x₀, x₁, x₂, x₃] := Fin.monotone_iff_le_succ.mpr (fun i ↦ by
    fin_cases i
    · exact h01
    · exact h12
    · exact h23)
  have hIco : ∀ i : Fin 4, ![x₀, x₁, x₂, x₃] i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩
  rw [hfun, tupleStickLengths_of_monotone_Ico (by decide) ![x₀, x₁, x₂, x₃] hmono hIco,
    show (Finset.range 4).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 by decide]
  simp

/-! ### Concrete horizon-`4` sequence and prefix suboptimality -/

/-- The canonical `4`-BET sequence `![0, 4/7, 2/7, 11/14]` attaining the optimal even rescaled
minimum `evenBETConst 2 = 6 / 7`. -/
noncomputable def example4BET : Fin 4 → UnitAddCircle :=
  ![0, ((4 / 7 : ℝ) : UnitAddCircle), ((2 / 7 : ℝ) : UnitAddCircle),
    ((11 / 14 : ℝ) : UnitAddCircle)]

/-- Unfolding identity for `example4BET`. -/
theorem example4BET_def :
    example4BET =
      ![0, ((4 / 7 : ℝ) : UnitAddCircle), ((2 / 7 : ℝ) : UnitAddCircle),
        ((11 / 14 : ℝ) : UnitAddCircle)] := by rfl

private theorem example4BET_sorted_sticks :
    finStickLengths example4BET 1 (by decide) = ↑[(1 : ℝ)] ∧
      finStickLengths example4BET 2 (by decide) = ↑[(3 / 7 : ℝ), 4 / 7] ∧
      finStickLengths example4BET 3 (by decide) = ↑[(2 / 7 : ℝ), 2 / 7, 3 / 7] ∧
      finStickLengths example4BET 4 le_rfl = ↑[(3 / 14 : ℝ), 3 / 14, 2 / 7, 2 / 7] := by
  refine ⟨by simp [finStickLengths_def], ?_, ?_, ?_⟩
  · have hp : finPrefix example4BET 2 (by decide) =
        ![((0 : ℝ) : UnitAddCircle), ((4 / 7 : ℝ) : UnitAddCircle)] := by
      ext i; fin_cases i <;> simp [example4BET]
    rw [finStickLengths_def, hp, tupleStickLengths_pair_Ico le_rfl (by norm_num) (by norm_num)]
    norm_num; exact Multiset.cons_swap (4 / 7 : ℝ) (3 / 7) 0
  · have hperm :
        (![((0 : ℝ) : UnitAddCircle), ((2 / 7 : ℝ) : UnitAddCircle),
            ((4 / 7 : ℝ) : UnitAddCircle)] ∘ Equiv.swap (1 : Fin 3) 2) =
          finPrefix example4BET 3 (by decide) := by
      ext i; fin_cases i <;>
        simp [example4BET, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
    rw [finStickLengths_def, ← hperm, tupleStickLengths_perm,
      tupleStickLengths_triple_Ico le_rfl (by norm_num) (by norm_num) (by norm_num)]
    norm_num; rfl
  · have hperm :
        (![((0 : ℝ) : UnitAddCircle), ((2 / 7 : ℝ) : UnitAddCircle),
            ((4 / 7 : ℝ) : UnitAddCircle), ((11 / 14 : ℝ) : UnitAddCircle)] ∘
          Equiv.swap (1 : Fin 4) 2) = example4BET := by
      ext i; fin_cases i <;>
        simp [example4BET, show (Equiv.swap (1 : Fin 4) 2) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) 2) 3 = 3 by decide]
    rw [finStickLengths_def, finPrefix_self, ← hperm, tupleStickLengths_perm,
      tupleStickLengths_quad_Ico le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
    exact add_comm (↑[(2 / 7 : ℝ), 2 / 7] : Multiset ℝ) ↑[(3 / 14 : ℝ), 3 / 14]

private theorem example4BET_min_max :
    (finStickMin example4BET 1 (by decide) = 1 ∧ finStickMax example4BET 1 (by decide) = 1) ∧
    (finStickMin example4BET 2 (by decide) = 3 / 7 ∧
      finStickMax example4BET 2 (by decide) = 4 / 7) ∧
    (finStickMin example4BET 3 (by decide) = 2 / 7 ∧
      finStickMax example4BET 3 (by decide) = 3 / 7) ∧
    (finStickMin example4BET 4 le_rfl = 3 / 14 ∧
      finStickMax example4BET 4 le_rfl = 2 / 7) := by
  obtain ⟨h1, h2, h3, h4⟩ := example4BET_sorted_sticks
  obtain ⟨_, hm1, hM1⟩ := finStickMin_and_Max_of_sorted_list le_rfl (by decide) (by simp) h1
  obtain ⟨_, hm2, hM2⟩ := finStickMin_and_Max_of_sorted_list (by decide) (by decide)
    (by simp; norm_num) h2
  obtain ⟨_, hm3, hM3⟩ := finStickMin_and_Max_of_sorted_list (by decide) (by decide)
    (by simp; norm_num) h3
  obtain ⟨_, hm4, hM4⟩ := finStickMin_and_Max_of_sorted_list (by decide) le_rfl
    (by simp; norm_num) h4
  exact ⟨⟨by simpa using hm1, by simpa using hM1⟩, ⟨by simpa using hm2, by simpa using hM2⟩,
    ⟨by simpa using hm3, by simpa using hM3⟩, ⟨by simpa using hm4, by simpa using hM4⟩⟩

/-- The rescaled minimum of `example4BET` across all four prefixes is `6 / 7`. -/
theorem prefixScaledMin_example4BET : prefixScaledMin example4BET = 6 / 7 := by
  obtain ⟨⟨hm1, _⟩, ⟨hm2, _⟩, ⟨hm3, _⟩, ⟨hm4, _⟩⟩ := example4BET_min_max
  refine le_antisymm ?_ ?_
  · have h4 := prefixScaledMin_le example4BET (i := 4) (by decide) le_rfl
    push_cast at h4; linarith
  · rw [le_prefixScaledMin_iff (by decide)]
    intro k hk1 hk4
    rcases k with _ | _ | _ | _ | _ | k <;> try omega
    · push_cast; rw [hm1]; norm_num
    · push_cast; rw [hm2]; norm_num
    · push_cast; rw [hm3]; norm_num
    · push_cast; rw [hm4]; norm_num

/-- `example4BET` is a `4`-BET sequence (`IsEvenBETSeq 2 example4BET`). -/
theorem isEvenBETSeq_example4BET : IsEvenBETSeq 2 example4BET := by
  rw [isEvenBETSeq_def]
  obtain ⟨⟨hm1, hM1⟩, ⟨hm2, hM2⟩, ⟨hm3, hM3⟩, ⟨hm4, hM4⟩⟩ := example4BET_min_max
  have hinj : Function.Injective example4BET := by
    rw [← forall_pos_tupleStickLengths_iff_injective]
    have h4 := example4BET_sorted_sticks.2.2.2
    rw [finStickLengths_def, finPrefix_self] at h4
    rw [h4]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, Multiset.mem_coe, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hinj, prefixScaledMin_example4BET.trans evenBETConst_two.symm, fun k hk1 hk4 ↦ ?_⟩
  rw [finStickRatio_def]
  rcases k with _ | _ | _ | _ | _ | k <;> try omega
  · rw [hM1, hm1]; norm_num
  · rw [hM2, hm2]; norm_num
  · rw [hM3, hm3]; norm_num
  · rw [hM4, hm4]; norm_num

/-- The length-`3` prefix of `example4BET` has suboptimal rescaled maximum `9 / 7`. -/
theorem prefixScaledMax_finPrefix_three_example4BET :
    prefixScaledMax (finPrefix example4BET 3 (by decide)) = 9 / 7 := by
  obtain ⟨⟨_, hM1⟩, ⟨_, hM2⟩, ⟨_, hM3⟩, _⟩ := example4BET_min_max
  have hsub : ∀ (k : ℕ) (hk : k ≤ 3),
      finStickMax (finPrefix example4BET 3 (by decide)) k hk =
        finStickMax example4BET k (by omega) := fun k hk ↦ by
    have hp : finPrefix (finPrefix example4BET 3 (by decide)) k hk =
        finPrefix example4BET k (by omega) := by ext i; simp
    rw [finStickMax_def, finStickMax_def, hp]
  refine le_antisymm ?_ ?_
  · rw [prefixScaledMax_le_iff (by decide)]
    intro k hk1 hk3; rw [hsub k hk3]
    rcases k with _ | _ | _ | _ | k <;> try omega
    · push_cast; rw [hM1]; norm_num
    · push_cast; rw [hM2]; norm_num
    · push_cast; rw [hM3]; norm_num
  · have h3 := le_prefixScaledMax (finPrefix example4BET 3 (by decide)) (i := 3) (by decide) le_rfl
    push_cast at h3
    rw [hsub 3 le_rfl, hM3] at h3; linarith

/-- The length-`3` prefix of `example4BET` strictly exceeds `oddBETConst 2`. -/
theorem oddBETConst_two_lt_prefixScaledMax_example4BET :
    oddBETConst 2 < prefixScaledMax (finPrefix example4BET 3 (by decide)) := by
  rw [oddBETConst_two, prefixScaledMax_finPrefix_three_example4BET]; norm_num

/-- The length-`2` prefix of `example4BET` has suboptimal rescaled minimum `6 / 7`. -/
theorem prefixScaledMin_finPrefix_two_example4BET :
    prefixScaledMin (finPrefix example4BET 2 (by decide)) = 6 / 7 := by
  obtain ⟨⟨hm1, _⟩, ⟨hm2, _⟩, _, _⟩ := example4BET_min_max
  have hsub : ∀ (k : ℕ) (hk : k ≤ 2),
      finStickMin (finPrefix example4BET 2 (by decide)) k hk =
        finStickMin example4BET k (by omega) := fun k hk ↦ by
    have hp : finPrefix (finPrefix example4BET 2 (by decide)) k hk =
        finPrefix example4BET k (by omega) := by ext i; simp
    rw [finStickMin_def, finStickMin_def, hp]
  refine le_antisymm ?_ ?_
  · have h2 := prefixScaledMin_le (finPrefix example4BET 2 (by decide)) (i := 2) (by decide) le_rfl
    push_cast at h2
    rw [hsub 2 le_rfl, hm2] at h2; linarith
  · rw [le_prefixScaledMin_iff (by decide)]
    intro k hk1 hk2; rw [hsub k hk2]
    rcases k with _ | _ | _ | k <;> try omega
    · push_cast; rw [hm1]; norm_num
    · push_cast; rw [hm2]; norm_num

/-- The length-`2` prefix of `example4BET` falls strictly below `evenBETConst 1`. -/
theorem prefixScaledMin_finPrefix_two_example4BET_lt_evenBETConst_one :
    prefixScaledMin (finPrefix example4BET 2 (by decide)) < evenBETConst 1 := by
  rw [prefixScaledMin_finPrefix_two_example4BET, evenBETConst_one]; norm_num

/-! ### Even-length `2n`-BET sequences: existence, uniqueness, greediness, and impossibility -/

/-- The canonical multiset of `2 * n` final stick lengths attained after `2 * n` breaks by every
`2n`-BET sequence, consisting of two copies of `evenBETConst n / j` for each
`n + 1 ≤ j ≤ 2 * n`. -/
noncomputable def evenBETFinalSticks (n : ℕ) : Multiset ℝ :=
  (Finset.Icc (n + 1) (2 * n)).val.bind
    (fun j : ℕ ↦ {evenBETConst n / (j : ℝ), evenBETConst n / (j : ℝ)})

/-- Unfolding identity for `evenBETFinalSticks`. -/
theorem evenBETFinalSticks_def (n : ℕ) :
    evenBETFinalSticks n =
      (Finset.Icc (n + 1) (2 * n)).val.bind
        (fun j : ℕ ↦ {evenBETConst n / (j : ℝ), evenBETConst n / (j : ℝ)}) := by rfl

/-- Cardinality of `evenBETFinalSticks n` is `2 * n`. -/
@[simp]
theorem card_evenBETFinalSticks (n : ℕ) : (evenBETFinalSticks n).card = 2 * n := by
  simp [evenBETFinalSticks]; omega

private noncomputable def evenPairsHalf (n : ℕ) : ℕ → List ℝ
  | 0 => []
  | t + 1 => evenBETConst n / ((n + 1 + t : ℕ) : ℝ) :: evenPairsHalf n t

private noncomputable def evenPairsAsc (n t : ℕ) : List ℝ :=
  dupList (evenPairsHalf n t)

private noncomputable def evenGluedAsc (n r : ℕ) : List ℝ :=
  (List.range r).map (fun j : ℕ ↦ 2 * evenBETConst n / ((2 * n - j : ℕ) : ℝ))

private noncomputable def evenPhase1Asc (n r : ℕ) : List ℝ :=
  evenPairsAsc n (n - r) ++ evenGluedAsc n r

private noncomputable def evenPhase2Asc (n d : ℕ) : List ℝ :=
  iterGlue (evenGluedAsc n n) d

private theorem evenPairsAsc_length (n t : ℕ) : (evenPairsAsc n t).length = 2 * t := by
  have hhalf : (evenPairsHalf n t).length = t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [evenPairsHalf, ih]
  rw [evenPairsAsc, (dupList_props _).1, hhalf]

private theorem coe_evenPairsAsc_full (n : ℕ) :
    (↑(evenPairsAsc n n) : Multiset ℝ) = evenBETFinalSticks n := by
  have hgen : ∀ t : ℕ, (↑(evenPairsAsc n t) : Multiset ℝ) =
      (Finset.range t).val.bind (fun k ↦
        {evenBETConst n / ((n + 1 + k : ℕ) : ℝ), evenBETConst n / ((n + 1 + k : ℕ) : ℝ)}) := by
    intro t; induction t with
    | zero => simp [evenPairsAsc, evenPairsHalf, dupList]
    | succ t ih =>
      rw [Finset.range_add_one, Finset.insert_val_of_notMem (by simp), Multiset.cons_bind, ← ih]
      rw [evenPairsAsc, evenPairsHalf, dupList, ← evenPairsAsc]
      simp [← Multiset.cons_coe, Multiset.cons_add]
  have hmap : (Finset.range n).val.map (fun k : ℕ ↦ n + 1 + k) =
      (Finset.Icc (n + 1) (2 * n)).val := by
    refine (Multiset.Nodup.ext ?_ (Finset.nodup _)).mpr (fun j ↦ ?_)
    · exact (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mpr (fun _ _ _ _ h ↦ by omega)
    · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨k, hk, hkj⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hj1, hj2⟩ ↦ ⟨j - (n + 1), by omega, by omega⟩⟩
  rw [evenBETFinalSticks, ← hmap, Multiset.bind_map, hgen n]

private theorem evenPairsAsc_get {n t : ℕ} (i : ℕ) (hi : i < 2 * t) :
    (evenPairsAsc n t)[i]'(by rw [evenPairsAsc_length]; exact hi) =
      evenBETConst n / ((n + t - i / 2 : ℕ) : ℝ) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have hcons : evenPairsAsc n (t + 1) =
        evenBETConst n / ((n + 1 + t : ℕ) : ℝ) ::
          evenBETConst n / ((n + 1 + t : ℕ) : ℝ) :: evenPairsAsc n t := rfl
    rcases i with _ | _ | j
    · simp only [hcons, List.getElem_cons_zero]
      congr 1; exact_mod_cast (by omega : n + 1 + t = n + (t + 1) - 0 / 2)
    · simp only [hcons, List.getElem_cons_succ, List.getElem_cons_zero]
      congr 1; exact_mod_cast (by omega : n + 1 + t = n + (t + 1) - 1 / 2)
    · simp only [hcons, List.getElem_cons_succ]
      rw [ih j (by omega)]
      congr 1; exact_mod_cast (by omega : n + t - j / 2 = n + (t + 1) - (j + 2) / 2)

/-- Every sequence `a : Fin (2 * n) → UnitAddCircle` (`1 ≤ n`) attaining
`prefixScaledMin a = evenBETConst n` is injective and has final stick lengths
`evenBETFinalSticks n`. -/
theorem finStickLengths_last_of_prefixScaledMin_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n) → UnitAddCircle} (hmin : prefixScaledMin a = evenBETConst n) :
    Function.Injective a ∧ finStickLengths a (2 * n) le_rfl = evenBETFinalSticks n := by
  let l := (finStickLengths a (2 * n) le_rfl).sort (· ≤ ·)
  have hl_len : l.length = 2 * n := by simp [l]
  have hl_sort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hl_sum : l.sum = 1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, sum_finStickLengths a (by omega) le_rfl]
  have hlow : ∀ x ∈ (Finset.range n).attach,
      evenBETConst n / ((2 * n - x.1 : ℕ) : ℝ) ≤
        l.get ⟨2 * x.1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ := by
    intro x _
    have hx_lt : x.1 < n := Finset.mem_range.mp x.2
    refine le_trans ?_ (finStickMin_le_sort_finStickLengths_get a le_rfl hx_lt)
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * n - x.1)), mul_comm]
    exact hmin.symm.le.trans (prefixScaledMin_le a (by omega) (by omega))
  have hsum_low : ∑ x ∈ (Finset.range n).attach,
      evenBETConst n / ((2 * n - x.1 : ℕ) : ℝ) = 1 / 2 := by
    rw [Finset.sum_attach (Finset.range n) (fun k ↦ evenBETConst n / ((2 * n - k : ℕ) : ℝ))]
    have hrefl : ∑ k ∈ Finset.range n, evenBETConst n / ((2 * n - k : ℕ) : ℝ) =
        ∑ k ∈ Finset.range n, evenBETConst n / ((n + 1 + k : ℕ) : ℝ) := by
      rw [← Finset.sum_range_reflect (fun k ↦ evenBETConst n / ((2 * n - k : ℕ) : ℝ)) n]
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      have := Finset.mem_range.mp hk
      congr 1; exact_mod_cast (by omega : 2 * n - (n - 1 - k) = n + 1 + k)
    rw [hrefl]
    have htwice := sum_two_mul_evenBETConst_div hn
    have hsplit : ∑ k ∈ Finset.range n, 2 * evenBETConst n / ((n + 1 + k : ℕ) : ℝ) =
        2 * ∑ k ∈ Finset.range n, evenBETConst n / ((n + 1 + k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    linarith
  have hsum_even_eq : ∑ x ∈ (Finset.range n).attach,
      l.get ⟨2 * x.1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ = 1 / 2 :=
    le_antisymm (sum_even_sort_finStickLengths_le_one_half a hn le_rfl)
      (hsum_low ▸ Finset.sum_le_sum hlow)
  have heven_eq := (Finset.sum_eq_sum_iff_of_le hlow).mp (hsum_low.trans hsum_even_eq.symm)
  have hpair_le : ∀ x ∈ (Finset.range n).attach,
      l.get ⟨2 * x.1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ ≤
        l.get ⟨2 * x.1 + 1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ :=
    fun _ _ ↦ hl_sort.rel_get_of_le (by simp)
  have hsum_odd_eq : ∑ x ∈ (Finset.range n).attach,
      l.get ⟨2 * x.1 + 1, by have := Finset.mem_range.mp x.2; simp [l]; omega⟩ = 1 / 2 := by
    have hpairs := list_sum_pairs l hl_len
    rw [Finset.sum_add_distrib, hl_sum] at hpairs; linarith
  have hodd_eq := (Finset.sum_eq_sum_iff_of_le hpair_le).mp
    (hsum_even_eq.trans hsum_odd_eq.symm)
  have hl_eq : l = evenPairsAsc n n := by
    refine List.ext_get (by rw [hl_len, evenPairsAsc_length]) (fun i hi1 _ ↦ ?_)
    have hi : i < 2 * n := by simpa [hl_len] using hi1
    have hrhs := evenPairsAsc_get (n := n) (t := n) i hi
    rw [show n + n - i / 2 = 2 * n - i / 2 by omega] at hrhs
    simp only [List.get_eq_getElem]
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · have hev := (heven_eq ⟨q, Finset.mem_range.mpr (by omega)⟩ (Finset.mem_attach _ _)).symm
      simp only [List.get_eq_getElem] at hev
      rw [show (2 * q) / 2 = q by omega] at hrhs
      exact hev.trans hrhs.symm
    · have hev := (heven_eq ⟨q, Finset.mem_range.mpr (by omega)⟩ (Finset.mem_attach _ _)).symm
      have hod := (hodd_eq ⟨q, Finset.mem_range.mpr (by omega)⟩ (Finset.mem_attach _ _)).symm
      simp only [List.get_eq_getElem] at hev hod
      rw [show (2 * q + 1) / 2 = q by omega] at hrhs
      exact hod.trans (hev.trans hrhs.symm)
  have hfinal : finStickLengths a (2 * n) le_rfl = evenBETFinalSticks n := by
    rw [← Multiset.sort_eq (finStickLengths a (2 * n) le_rfl) (· ≤ ·),
      show (finStickLengths a (2 * n) le_rfl).sort (· ≤ ·) = l from rfl,
      hl_eq, coe_evenPairsAsc_full n]
  refine ⟨?_, hfinal⟩
  rw [← forall_pos_tupleStickLengths_iff_injective,
    show tupleStickLengths a = evenBETFinalSticks n by simpa [finStickLengths_def] using hfinal]
  intro x hx
  simp only [evenBETFinalSticks, Multiset.mem_bind, Finset.mem_val, Finset.mem_Icc] at hx
  obtain ⟨j, ⟨hj1, _⟩, hxj⟩ := hx
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hxj
  rcases hxj with rfl | rfl <;> exact div_pos (evenBETConst_pos hn) hj_pos

/-- Every `2n`-BET sequence (`1 ≤ n`) has final stick lengths `evenBETFinalSticks n` after
`2 * n` breaks. -/
theorem finStickLengths_last_of_isEvenBETSeq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n) → UnitAddCircle} (ha : IsEvenBETSeq n a) :
    finStickLengths a (2 * n) le_rfl = evenBETFinalSticks n :=
  (finStickLengths_last_of_prefixScaledMin_eq hn ((isEvenBETSeq_def n a).mp ha).2.1).2

private theorem forced_glue_step {N k : ℕ} {a : Fin N → UnitAddCircle} (ha : Function.Injective a)
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) {c x y : ℝ} {rest : List ℝ}
    (hc : c ≤ finStickMin a k (Nat.le_of_succ_le hk))
    (hsucc : finStickLengths a (k + 1) hk = ↑(x :: y :: rest))
    (hx : x < c) (hy : y < c) :
    finStickLengths a k (Nat.le_of_succ_le hk) = ↑(rest ++ [x + y]) := by
  have hinj_snoc :
      Function.Injective (Fin.snoc (finPrefix a k (Nat.le_of_succ_le hk)) (a ⟨k, hk⟩)) := by
    rw [← finPrefix_succ]
    intro i j hij; simp only [finPrefix_apply] at hij
    exact Fin.ext (Fin.mk.inj (ha hij))
  obtain ⟨L, hL_tup, p₁, _, p₂, _, hsum, hsplit⟩ :=
    exists_split_tupleStickLengths_snoc hk1 hinj_snoc
  have hL : L ∈ finStickLengths a k (Nat.le_of_succ_le hk) := by rwa [finStickLengths_def]
  let M := (finStickLengths a k (Nat.le_of_succ_le hk)).erase L
  have hstep : finStickLengths a (k + 1) hk = p₁ ::ₘ p₂ ::ₘ M := by
    rw [finStickLengths_def, finPrefix_succ, hsplit, ← finStickLengths_def, add_comm]
    simp [M, Multiset.cons_add]
  have hx_not : x ∉ M := fun hm ↦
    not_lt_of_ge (hc.trans (finStickMin_le_of_mem (Multiset.mem_of_mem_erase hm))) hx
  have hy_not : y ∉ M := fun hm ↦
    not_lt_of_ge (hc.trans (finStickMin_le_of_mem (Multiset.mem_of_mem_erase hm))) hy
  have heq : x ::ₘ y ::ₘ (↑rest : Multiset ℝ) = p₁ ::ₘ p₂ ::ₘ M := by
    simpa using hsucc.symm.trans hstep
  have hx_in : x ∈ p₁ ::ₘ p₂ ::ₘ M := heq ▸ Multiset.mem_cons_self x _
  have hLM : L = x + y ∧ (finStickLengths a k (Nat.le_of_succ_le hk)).erase L = ↑rest := by
    change L = x + y ∧ M = ↑rest
    rcases Multiset.mem_cons.mp hx_in with rfl | hx2
    · have heq2 : y ::ₘ (↑rest : Multiset ℝ) = p₂ ::ₘ M := (Multiset.cons_inj_right x).mp heq
      rcases Multiset.mem_cons.mp (heq2 ▸ Multiset.mem_cons_self y _) with rfl | hyM
      · exact ⟨hsum.symm, ((Multiset.cons_inj_right y).mp heq2).symm⟩
      · exact absurd hyM hy_not
    · rcases Multiset.mem_cons.mp hx2 with rfl | hxM
      · rw [Multiset.cons_swap p₁ x M] at heq
        have heq2 : y ::ₘ (↑rest : Multiset ℝ) = p₁ ::ₘ M := (Multiset.cons_inj_right x).mp heq
        rcases Multiset.mem_cons.mp (heq2 ▸ Multiset.mem_cons_self y _) with rfl | hyM
        · exact ⟨by linarith, ((Multiset.cons_inj_right y).mp heq2).symm⟩
        · exact absurd hyM hy_not
      · exact absurd hxM hx_not
  have hcoe : (↑(rest ++ [x + y]) : Multiset ℝ) = (x + y) ::ₘ ↑rest := by
    rw [← Multiset.coe_add, add_comm]; rfl
  rw [← Multiset.cons_erase hL, hLM.2, hLM.1, hcoe]

private theorem evenPhase1Asc_props {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (evenPhase1Asc n r).length = 2 * n - r ∧
      (evenPhase1Asc n r).Pairwise (· ≤ ·) := by
  have hlam : 0 < evenBETConst n := evenBETConst_pos hn
  have hhalf : ∀ t : ℕ, (evenPairsHalf n t).length = t ∧
      (evenPairsHalf n t).Pairwise (· ≤ ·) ∧
      ∀ x ∈ evenPairsHalf n t, evenBETConst n / ((n + t : ℕ) : ℝ) ≤ x ∧
        x ≤ evenBETConst n / ((n + 1 : ℕ) : ℝ) := by
    intro t; induction t with
    | zero => simp [evenPairsHalf]
    | succ t ih =>
      obtain ⟨hl, hs, hm⟩ := ih
      have hle_step : ∀ x ∈ evenPairsHalf n t,
          evenBETConst n / ((n + 1 + t : ℕ) : ℝ) ≤ x := fun x hx ↦
        (div_le_div_of_nonneg_left hlam.le (by positivity)
          (by exact_mod_cast (by omega : n + t ≤ n + 1 + t))).trans (hm x hx).1
      refine ⟨by simp [evenPairsHalf, hl], List.pairwise_cons.mpr ⟨hle_step, hs⟩, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨?_, div_le_div_of_nonneg_left hlam.le (by positivity)
            (by exact_mod_cast (by omega : n + 1 ≤ n + 1 + t))⟩
        have heq_t : ((n + (t + 1) : ℕ) : ℝ) = ((n + 1 + t : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + (t + 1) = n + 1 + t)
        rw [heq_t]
      · exact ⟨(div_le_div_of_nonneg_left hlam.le (by positivity)
          (by exact_mod_cast (by omega : n + t ≤ n + (t + 1)))).trans (hm x hx').1, (hm x hx').2⟩
  obtain ⟨hhl, hhs, hhm⟩ := hhalf (n - r)
  obtain ⟨hdl, hdm, hds⟩ := dupList_props (evenPairsHalf n (n - r))
  have hg_sort : (evenGluedAsc n r).Pairwise (· ≤ ·) := by
    simp only [evenGluedAsc, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := r))
    intro a b ha hb hab; rw [List.mem_range] at ha hb
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (by omega : 0 < 2 * n - b))
      (by exact_mod_cast (by omega : 2 * n - b ≤ 2 * n - a))
  refine ⟨by simp [evenPhase1Asc, evenPairsAsc, hdl, hhl, evenGluedAsc]; omega, ?_⟩
  rw [evenPhase1Asc, List.pairwise_append]
  refine ⟨hds hhs, hg_sort, fun x hx y hy ↦ ?_⟩
  simp only [evenGluedAsc, List.mem_map, List.mem_range] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  have hmid : evenBETConst n / ((n + 1 : ℕ) : ℝ) ≤ 2 * evenBETConst n / ((2 * n : ℕ) : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [show 2 * evenBETConst n / ((2 * n : ℕ) : ℝ) = evenBETConst n / (n : ℝ) by
      push_cast; field_simp [hn0]]
    exact div_le_div_of_nonneg_left hlam.le (by positivity)
      (by exact_mod_cast (by omega : n ≤ n + 1))
  exact (hhm x ((hdm x).mp hx)).2.trans (hmid.trans
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < 2 * n - j))
      (by exact_mod_cast (by omega : 2 * n - j ≤ 2 * n))))

private theorem evenPhase1Asc_step {n r : ℕ} (hr : r < n) :
    let v := evenBETConst n / ((2 * n - r : ℕ) : ℝ)
    let rest := evenPairsAsc n (n - 1 - r) ++ evenGluedAsc n r
    evenPhase1Asc n r = v :: v :: rest ∧
      evenPhase1Asc n (r + 1) = rest ++ [v + v] := by
  intro v rest
  have hp : evenPairsAsc n (n - r) = v :: v :: evenPairsAsc n (n - 1 - r) := by
    simp [evenPairsAsc, evenPairsHalf, dupList, show n - r = (n - 1 - r) + 1 by omega,
      show n + 1 + (n - 1 - r) = 2 * n - r by omega, v]
  have hg : evenGluedAsc n (r + 1) = evenGluedAsc n r ++ [v + v] := by
    simp [evenGluedAsc, List.range_succ, show v + v = 2 * evenBETConst n / ((2 * n - r : ℕ) : ℝ)
      by dsimp [v]; ring]
  refine ⟨by simp [evenPhase1Asc, hp, rest], ?_⟩
  simp [evenPhase1Asc, show n - (r + 1) = n - 1 - r by omega, hg, rest, List.append_assoc]

private theorem evenPhase2Asc_props {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (evenPhase2Asc n d).length = n - d ∧
      (evenPhase2Asc n d).Pairwise (· ≤ ·) ∧
      (evenPhase2Asc n d).sum = 1 ∧
      ∀ (i : ℕ) (hi : i < (evenPhase2Asc n d).length),
        2 * evenBETConst n / ((2 * (n - d) - i : ℕ) : ℝ) ≤ (evenPhase2Asc n d)[i] ∧
          (evenPhase2Asc n d)[i] < 2 * evenBETConst n / ((2 * (n - d) - 1 - i : ℕ) : ℝ) := by
  have h2lam : 0 < 2 * evenBETConst n := mul_pos zero_lt_two (evenBETConst_pos hn)
  induction d with
  | zero =>
    have hsort₀ : (evenGluedAsc n n).Pairwise (· ≤ ·) := by
      simpa [evenPhase1Asc, evenPairsAsc, evenPairsHalf, dupList] using
        (evenPhase1Asc_props hn le_rfl).2
    have hsum₀ : (evenGluedAsc n n).sum = 1 := by
      simp only [evenGluedAsc]
      have hsum_eq : ∀ k : ℕ, ((List.range k).map
          (fun j : ℕ ↦ 2 * evenBETConst n / ((2 * n - j : ℕ) : ℝ))).sum =
          ∑ j ∈ Finset.range k, 2 * evenBETConst n / ((2 * n - j : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
      rw [hsum_eq n, ← Finset.sum_range_reflect
        (fun k ↦ 2 * evenBETConst n / ((2 * n - k : ℕ) : ℝ)) n]
      have hcongr : ∑ k ∈ Finset.range n,
          2 * evenBETConst n / ((2 * n - (n - 1 - k) : ℕ) : ℝ) =
          ∑ k ∈ Finset.range n, 2 * evenBETConst n / ((n + 1 + k : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have := Finset.mem_range.mp hk
        congr 1; exact_mod_cast (by omega : 2 * n - (n - 1 - k) = n + 1 + k)
      rw [hcongr]; exact sum_two_mul_evenBETConst_div hn
    simp only [evenPhase2Asc, iterGlue, Nat.sub_zero]
    refine ⟨by simp [evenGluedAsc], hsort₀, hsum₀, fun i hi ↦ ?_⟩
    have hi_lt : i < n := by simp [evenGluedAsc] at hi; omega
    simp only [evenGluedAsc, List.getElem_map, List.getElem_range]
    exact ⟨le_rfl, div_lt_div_of_pos_left h2lam (by exact_mod_cast (by omega : 0 < 2 * n - 1 - i))
      (by exact_mod_cast (by omega : 2 * n - 1 - i < 2 * n - i))⟩
  | succ d ih =>
    obtain ⟨hlen, hsort, hsum, hbounds⟩ := ih (by omega)
    let m := n - (d + 1)
    have hm1 : 1 ≤ m := by omega
    have hlen' : (evenPhase2Asc n d).length = m + 1 := by omega
    rcases hlist : evenPhase2Asc n d with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rw [hlist] at hlen'; simp at hlen'
    · rw [hlist] at hlen'; simp at hlen'; omega
    · have hrest_len : rest.length = m - 1 := by rw [hlist] at hlen'; simp at hlen'; omega
      have hnm : n - d = m + 1 := by omega
      have hx_b := hbounds 0 (by omega)
      have hy_b := hbounds 1 (by omega)
      simp only [hlist, List.getElem_cons_zero, List.getElem_cons_succ, hnm] at hx_b hy_b
      have hcmp1 : 2 * evenBETConst n / ((2 * m + 2 : ℕ) : ℝ) <
          2 * evenBETConst n / ((2 * m + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left h2lam (by positivity)
          (by exact_mod_cast (by omega : 2 * m + 1 < 2 * m + 2))
      have htwice1 : 2 * evenBETConst n / ((2 * m + 2 : ℕ) : ℝ) +
          2 * evenBETConst n / ((2 * m + 2 : ℕ) : ℝ) =
          2 * evenBETConst n / ((m + 1 : ℕ) : ℝ) := by
        have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
        rw [show ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) by push_cast; ring,
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        field_simp [hm_ne]; ring
      have hxy_gt : 2 * evenBETConst n / ((m + 1 : ℕ) : ℝ) < x + y := by
        have hx0 : 2 * evenBETConst n / ((2 * m + 2 : ℕ) : ℝ) ≤ x := by
          simpa [show 2 * (m + 1) - 0 = 2 * m + 2 by omega] using hx_b.1
        have hy0 : 2 * evenBETConst n / ((2 * m + 1 : ℕ) : ℝ) ≤ y := by
          simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hy_b.1
        linarith
      have hcmp2 : 2 * evenBETConst n / ((2 * m + 1 : ℕ) : ℝ) <
          2 * evenBETConst n / ((2 * m : ℕ) : ℝ) :=
        div_lt_div_of_pos_left h2lam (by exact_mod_cast (by omega : 0 < 2 * m))
          (by exact_mod_cast (by omega : 2 * m < 2 * m + 1))
      have htwice2 : 2 * evenBETConst n / ((2 * m : ℕ) : ℝ) +
          2 * evenBETConst n / ((2 * m : ℕ) : ℝ) = 2 * evenBETConst n / (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm0]; ring
      have hxy_lt : x + y < 2 * evenBETConst n / (m : ℝ) := by
        have hx1 : x < 2 * evenBETConst n / ((2 * m + 1 : ℕ) : ℝ) := by
          simpa [show 2 * (m + 1) - 1 - 0 = 2 * m + 1 by omega] using hx_b.2
        have hy1 : y < 2 * evenBETConst n / ((2 * m : ℕ) : ℝ) := by
          simpa [show 2 * (m + 1) - 1 - 1 = 2 * m by omega] using hy_b.2
        linarith
      have hrest : ∀ (j : ℕ) (hj : j < rest.length),
          2 * evenBETConst n / ((2 * m - j : ℕ) : ℝ) ≤ rest[j] ∧
            rest[j] < 2 * evenBETConst n / ((2 * m - 1 - j : ℕ) : ℝ) := by
        intro j hj
        have hb := hbounds (j + 2) (by omega)
        simp only [hlist, List.getElem_cons_succ, hnm] at hb
        rwa [show 2 * (m + 1) - (j + 2) = 2 * m - j by omega,
          show 2 * (m + 1) - 1 - (j + 2) = 2 * m - 1 - j by omega] at hb
      have hstep_eq : evenPhase2Asc n (d + 1) = rest ++ [x + y] := by
        rw [evenPhase2Asc, iterGlue, ← evenPhase2Asc, hlist, glueTwoShortest]
      rw [hstep_eq]
      refine ⟨by simp [hrest_len]; omega, ?_, ?_, ?_⟩
      · rw [hlist, List.pairwise_cons, List.pairwise_cons] at hsort
        rw [List.pairwise_append]
        refine ⟨hsort.2.2, List.pairwise_singleton _ _, fun z hz w hw ↦ ?_⟩
        rw [List.mem_singleton.mp hw]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have hle_m1 : 2 * evenBETConst n / ((2 * m - 1 - j : ℕ) : ℝ) ≤
            2 * evenBETConst n / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left h2lam.le (by positivity)
            (by exact_mod_cast (by omega : m + 1 ≤ 2 * m - 1 - j))
        linarith [(hrest j hj).2.le.trans hle_m1, hxy_gt]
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
          exact ⟨hxy_gt.le, by simpa using hxy_lt⟩

private noncomputable def evenChainAsc (n m : ℕ) : List ℝ :=
  if m ≤ n then evenPhase2Asc n (n - m) else evenPhase1Asc n (2 * n - m)

private theorem evenChainAsc_step_decomp {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m < 2 * n) :
    ∃ x > 0, ∃ y > 0, ∃ rest : List ℝ,
      evenChainAsc n (m + 1) = x :: y :: rest ∧
        evenChainAsc n m = rest ++ [x + y] ∧
        x < evenBETConst n / (m : ℝ) ∧
        y < evenBETConst n / (m : ℝ) ∧
        (evenChainAsc n (m + 1)).Pairwise (· ≤ ·) ∧
        (evenChainAsc n m).Pairwise (· ≤ ·) := by
  have hlam : 0 < evenBETConst n := evenBETConst_pos hn
  have h2lam : 0 < 2 * evenBETConst n := mul_pos zero_lt_two hlam
  rcases lt_or_ge m n with hmn | hnm
  · obtain ⟨hlen, hsort, _, hbounds⟩ := evenPhase2Asc_props hn (d := n - (m + 1)) (by omega)
    obtain ⟨_, hsort_m, _, _⟩ := evenPhase2Asc_props hn (d := n - m) (by omega)
    have hlen2 : (evenPhase2Asc n (n - (m + 1))).length = m + 1 := by omega
    rcases hlist : evenPhase2Asc n (n - (m + 1)) with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rw [hlist] at hlen2; simp at hlen2
    · rw [hlist] at hlen2; simp at hlen2; omega
    · have hnm' : n - (n - (m + 1)) = m + 1 := by omega
      have hx_b := hbounds 0 (by omega); have hy_b := hbounds 1 (by omega)
      simp only [hlist, List.getElem_cons_zero, List.getElem_cons_succ, hnm'] at hx_b hy_b
      have hx_pos : 0 < x := lt_of_lt_of_le
        (div_pos h2lam (by exact_mod_cast (by omega : 0 < 2 * (m + 1) - 0))) hx_b.1
      have hy_pos : 0 < y := lt_of_lt_of_le
        (div_pos h2lam (by exact_mod_cast (by omega : 0 < 2 * (m + 1) - 1))) hy_b.1
      have hy_lt : y < evenBETConst n / (m : ℝ) := by
        have hy2 := hy_b.2
        rw [show 2 * (m + 1) - 1 - 1 = 2 * m by omega] at hy2
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        rwa [show 2 * evenBETConst n / ((2 * m : ℕ) : ℝ) = evenBETConst n / (m : ℝ) by
          push_cast; field_simp [hm0]] at hy2
      have hsort' : (x :: y :: rest).Pairwise (· ≤ ·) := hlist ▸ hsort
      have hx_lt : x < evenBETConst n / (m : ℝ) :=
        lt_of_le_of_lt ((List.pairwise_cons.mp hsort').1 y List.mem_cons_self) hy_lt
      have hcl_s : evenChainAsc n (m + 1) = x :: y :: rest := by
        simp [evenChainAsc, show m + 1 ≤ n by omega, hlist]
      have hcl_m : evenChainAsc n m = rest ++ [x + y] := by
        simp only [evenChainAsc, hmn.le, ↓reduceIte]
        rw [show n - m = (n - (m + 1)) + 1 by omega,
          evenPhase2Asc, iterGlue, ← evenPhase2Asc, hlist, glueTwoShortest]
      exact ⟨x, hx_pos, y, hy_pos, rest, hcl_s, hcl_m, hx_lt, hy_lt,
        hcl_s ▸ hsort', by simpa [evenChainAsc, hmn.le] using hsort_m⟩
  · let r := 2 * n - (m + 1)
    have hr : r < n := by omega
    obtain ⟨hs1, hs2⟩ := evenPhase1Asc_step (n := n) hr
    let v := evenBETConst n / ((2 * n - r : ℕ) : ℝ)
    let rest := evenPairsAsc n (n - 1 - r) ++ evenGluedAsc n r
    have hv_pos : 0 < v := div_pos hlam (by exact_mod_cast (by omega : 0 < 2 * n - r))
    have hv_lt : v < evenBETConst n / (m : ℝ) := by
      dsimp [v]; rw [show 2 * n - r = m + 1 by omega]
      exact div_lt_div_of_pos_left hlam (by positivity) (by exact_mod_cast (by omega : m < m + 1))
    have hcl_s : evenChainAsc n (m + 1) = evenPhase1Asc n r := by
      simp [evenChainAsc, show ¬ m + 1 ≤ n by omega, r]
    have hcl_m : evenChainAsc n m = evenPhase1Asc n (r + 1) := by
      rcases eq_or_lt_of_le hnm with rfl | hgt
      · simp [evenChainAsc, show r + 1 = n by omega, evenPhase2Asc, iterGlue, evenPhase1Asc,
          evenPairsAsc, evenPairsHalf, dupList]
      · simp [evenChainAsc, show ¬ m ≤ n by omega, show 2 * n - m = r + 1 by omega]
    exact ⟨v, hv_pos, v, hv_pos, rest, hcl_s.trans hs1, hcl_m.trans hs2, hv_lt, hv_lt,
      hcl_s ▸ (evenPhase1Asc_props hn hr.le).2,
      hcl_m ▸ (evenPhase1Asc_props hn (by omega)).2⟩

private theorem evenChainAsc_observables {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ 2 * n) :
    ∃ hne : evenChainAsc n m ≠ [],
      (evenChainAsc n m).Pairwise (· ≤ ·) ∧
        evenBETConst n ≤ (m : ℝ) * (evenChainAsc n m).head hne ∧
        (evenChainAsc n m).getLast hne < 2 * (evenChainAsc n m).head hne := by
  have hlam : 0 < evenBETConst n := evenBETConst_pos hn
  have h2lam : 0 < 2 * evenBETConst n := mul_pos zero_lt_two hlam
  rcases le_or_gt m n with hmn | hgt
  · obtain ⟨hlen, hsort, _, hbounds⟩ := evenPhase2Asc_props hn (d := n - m) (by omega)
    have hcl : evenChainAsc n m = evenPhase2Asc n (n - m) := by simp [evenChainAsc, hmn]
    have hlen_p : (evenPhase2Asc n (n - m)).length = m := by omega
    have hne : evenChainAsc n m ≠ [] := List.ne_nil_of_length_pos (by rw [hcl, hlen_p]; omega)
    have hnm : n - (n - m) = m := by omega
    have hb0 := (hbounds 0 (by omega)).1; rw [hnm, Nat.sub_zero] at hb0
    have hb1 := (hbounds (m - 1) (by omega)).2
    rw [hnm, show 2 * m - 1 - (m - 1) = m by omega] at hb1
    have hhead_ge : evenBETConst n / (m : ℝ) ≤ (evenChainAsc n m).head hne := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [← show 2 * evenBETConst n / ((2 * m : ℕ) : ℝ) = evenBETConst n / (m : ℝ) by
        push_cast; field_simp [hm0]]
      simpa [hcl, List.head_eq_getElem] using hb0
    have hlast_lt : (evenChainAsc n m).getLast hne < 2 * (evenBETConst n / (m : ℝ)) := by
      rw [← mul_div_assoc]
      simpa [hcl, List.getLast_eq_getElem, hlen_p] using hb1
    refine ⟨hne, hcl ▸ hsort, ?_, ?_⟩
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      calc evenBETConst n = (m : ℝ) * (evenBETConst n / (m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ (m : ℝ) * (evenChainAsc n m).head hne := mul_le_mul_of_nonneg_left hhead_ge hm_pos.le
    · linarith [hlast_lt, mul_le_mul_of_nonneg_left hhead_ge zero_le_two]
  · let r := 2 * n - m
    have hr : r < n := by omega
    have hcl : evenChainAsc n m = evenPhase1Asc n r := by
      simp [evenChainAsc, show ¬ m ≤ n by omega, r]
    obtain ⟨hlen, hsort⟩ := evenPhase1Asc_props hn hr.le
    have hne : evenChainAsc n m ≠ [] := List.ne_nil_of_length_pos (by rw [hcl, hlen]; omega)
    obtain ⟨hs1, _⟩ := evenPhase1Asc_step (n := n) hr
    have hhead_eq : (evenChainAsc n m).head hne = evenBETConst n / (m : ℝ) := by
      simp [hcl, hs1, show 2 * n - r = m by omega]
    refine ⟨hne, hcl ▸ hsort, ?_, ?_⟩
    · rw [hhead_eq]; have hm0 : (m : ℝ) ≠ 0 := by positivity
      exact (mul_div_cancel₀ _ hm0).symm.le
    · rw [hhead_eq]
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · have hm2n : m = 2 * n := by omega
        subst hm2n
        have hlast_eq : (evenChainAsc n (2 * n)).getLast hne =
            evenBETConst n / ((n + 1 : ℕ) : ℝ) := by
          have hp_last := evenPairsAsc_get (n := n) (t := n) (2 * n - 1) (by omega)
          rw [show (2 * n - 1) / 2 = n - 1 by omega,
            show n + n - (n - 1) = n + 1 by omega] at hp_last
          have hcl2 : evenChainAsc n (2 * n) = evenPairsAsc n n := by
            simp [evenChainAsc, show ¬ 2 * n ≤ n by omega, evenPhase1Asc, evenGluedAsc]
          simpa [hcl2, List.getLast_eq_getElem, evenPairsAsc_length] using hp_last
        rw [hlast_eq, show 2 * (evenBETConst n / ((2 * n : ℕ) : ℝ)) = evenBETConst n / (n : ℝ) by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hn0]]
        exact div_lt_div_of_pos_left hlam (by positivity)
          (by exact_mod_cast (by omega : n < n + 1))
      · have hg_last : evenGluedAsc n r =
            evenGluedAsc n (r - 1) ++ [2 * evenBETConst n / ((m + 1 : ℕ) : ℝ)] := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          simp [evenGluedAsc, List.range_succ, show 2 * n - (r - 1) = m + 1 by omega]
        have hlast_eq : (evenChainAsc n m).getLast hne =
            2 * evenBETConst n / ((m + 1 : ℕ) : ℝ) := by
          have hp_eq : evenPhase1Asc n r =
              (evenPairsAsc n (n - r) ++ evenGluedAsc n (r - 1)) ++
                [2 * evenBETConst n / ((m + 1 : ℕ) : ℝ)] := by
            rw [evenPhase1Asc, hg_last, List.append_assoc]
          simp [hcl, hp_eq]
        rw [hlast_eq, show 2 * (evenBETConst n / (m : ℝ)) = 2 * evenBETConst n / (m : ℝ) by ring]
        exact div_lt_div_of_pos_left h2lam (by positivity)
          (by exact_mod_cast (by omega : m < m + 1))

private theorem finStickLengths_eq_evenChainAsc_of_prefixScaledMin_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n) → UnitAddCircle} (hmin : prefixScaledMin a = evenBETConst n) :
    Function.Injective a ∧
      ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ 2 * n) → finStickLengths a k hk = ↑(evenChainAsc n k) := by
  obtain ⟨ha_inj, hlast⟩ := finStickLengths_last_of_prefixScaledMin_eq hn hmin
  refine ⟨ha_inj, ?_⟩
  suffices hback : ∀ (d : ℕ) (hd : d < 2 * n),
      finStickLengths a (2 * n - d) (by omega) = ↑(evenChainAsc n (2 * n - d)) by
    intro k hk1 hk
    have h := hback (2 * n - k) (by omega)
    have hk_eq : 2 * n - (2 * n - k) = k := by omega
    rwa [finStickLengths_congr a hk_eq (by omega) hk, hk_eq] at h
  intro d hd
  induction d with
  | zero =>
    simpa [evenChainAsc, show ¬ 2 * n ≤ n by omega, evenPhase1Asc, evenGluedAsc,
      coe_evenPairsAsc_full] using hlast
  | succ d ih =>
    let m := 2 * n - (d + 1)
    have hm1 : 1 ≤ m := by omega
    have hsucc_eq : 2 * n - d = m + 1 := by omega
    have hih : finStickLengths a (m + 1) (by omega) = ↑(evenChainAsc n (m + 1)) := by
      have h0 := ih (by omega)
      rwa [finStickLengths_congr a hsucc_eq (by omega) (by omega), hsucc_eq] at h0
    obtain ⟨x, _, y, _, rest, hs_eq, hm_eq, hx_lt, hy_lt, _, _⟩ :=
      evenChainAsc_step_decomp hn hm1 (by omega)
    have hc : evenBETConst n / (m : ℝ) ≤ finStickMin a m (by omega) := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hmin.symm.le.trans (prefixScaledMin_le a hm1 (by omega))
    exact (forced_glue_step ha_inj hm1 (hk := (by omega : m + 1 ≤ 2 * n)) hc
      (hih.trans (congrArg _ hs_eq)) hx_lt hy_lt).trans (congrArg _ hm_eq.symm)

/-- Any two sequences `a b : Fin (2 * n) → UnitAddCircle` (`1 ≤ n`) attaining the optimal even
constant `prefixScaledMin = evenBETConst n` are equivalent up to stick lengths across all
prefixes. -/
theorem finStickLengthEquiv_of_prefixScaledMin_eq {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (2 * n) → UnitAddCircle}
    (ha : prefixScaledMin a = evenBETConst n) (hb : prefixScaledMin b = evenBETConst n) :
    FinStickLengthEquiv a b := by
  rw [finStickLengthEquiv_def]
  intro k hk1 hk
  rw [(finStickLengths_eq_evenChainAsc_of_prefixScaledMin_eq hn ha).2 k hk1 hk,
    (finStickLengths_eq_evenChainAsc_of_prefixScaledMin_eq hn hb).2 k hk1 hk]

/-- `example4BET` is the unique length-`4` sequence up to stick-length equivalence attaining
`prefixScaledMin a = 6 / 7`. -/
theorem finStickLengthEquiv_example4BET_of_prefixScaledMin_eq
    {a : Fin 4 → UnitAddCircle} (ha : prefixScaledMin a = 6 / 7) :
    FinStickLengthEquiv a example4BET :=
  finStickLengthEquiv_of_prefixScaledMin_eq (n := 2) (by decide)
    (ha.trans evenBETConst_two.symm) (prefixScaledMin_example4BET.trans evenBETConst_two.symm)

/-- There is no infinite sequence `a : ℕ → UnitAddCircle` simultaneously attaining the optimal
even constant `prefixScaledMin (seqPrefix a (2 * n)) = evenBETConst n` for all `n ≥ 1`. -/
theorem not_exists_forall_prefixScaledMin_eq_evenBETConst :
    ¬ ∃ a : ℕ → UnitAddCircle,
        ∀ n ≥ 1, prefixScaledMin (seqPrefix a (2 * n)) = evenBETConst n := by
  rintro ⟨a, ha⟩
  have h1 := (finStickLengths_last_of_prefixScaledMin_eq (n := 1) le_rfl (ha 1 le_rfl)).2
  have h2 := (finStickLengths_eq_evenChainAsc_of_prefixScaledMin_eq (n := 2) (by decide)
    (ha 2 (by decide))).2 2 (by decide) (by decide)
  have hpref_eq : finStickLengths (seqPrefix a 4) 2 (by decide) =
      finStickLengths (seqPrefix a 2) 2 le_rfl := by
    rw [finStickLengths_def, finStickLengths_def]; congr 1
    ext i; simp only [finPrefix_apply, seqPrefix_apply]
  rw [hpref_eq, h1] at h2
  have hc2 : evenChainAsc 2 2 = [3 / 7, 4 / 7] := by
    norm_num [evenChainAsc, evenPhase2Asc, iterGlue, evenGluedAsc, List.range_succ,
      evenBETConst_two]
  have hf1 : evenBETFinalSticks 1 = {1 / 2, 1 / 2} := by
    rw [evenBETFinalSticks, show (Finset.Icc 2 2).val = {2} by decide,
      Multiset.singleton_bind, evenBETConst_one]
    norm_num
  rw [hc2, hf1] at h2
  have hmem : (3 / 7 : ℝ) ∈ ({(1 / 2 : ℝ), 1 / 2} : Multiset ℝ) := by rw [h2]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h <;> norm_num at h

/-- For every `n ≥ 1`, there exists an even-length `2n`-BET sequence
`a : Fin (2 * n) → UnitAddCircle`. -/
theorem exists_isEvenBETSeq {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : Fin (2 * n) → UnitAddCircle, IsEvenBETSeq n a := by
  let S : ℕ → Multiset ℝ := fun m ↦ ↑(evenChainAsc n m)
  have hS1 : S 1 = {1} := by
    obtain ⟨hlen, _, hsum, _⟩ := evenPhase2Asc_props hn (d := n - 1) (by omega)
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : (evenPhase2Asc n (n - 1)).length = 1)
    rw [hx, List.sum_singleton] at hsum; simp [S, evenChainAsc, hn, hx, hsum]
  have hstep : ∀ m : ℕ, 1 ≤ m → m < 2 * n →
      ∃ L ∈ S m, ∃ p₁ > 0, ∃ p₂ > 0, p₁ + p₂ = L ∧ S (m + 1) = (S m).erase L + {p₁, p₂} := by
    intro m hm1 hm_lt
    obtain ⟨x, hx, y, hy, rest, hs_eq, hm_eq, _, _, _, _⟩ :=
      evenChainAsc_step_decomp hn hm1 hm_lt
    obtain ⟨hmem, herase⟩ := glueTwoShortest_split (x := x) (y := y) rest
    exact ⟨x + y, by simp [S, hm_eq], x, hx, y, hy, rfl,
      by simpa [S, hm_eq, hs_eq] using herase.symm⟩
  obtain ⟨a, ha_inj, ha_len⟩ := exists_finSeq_of_finStickChain (by omega) S hS1 hstep
  refine ⟨a, (isEvenBETSeq_def n a).mpr ⟨ha_inj, ?_, ?_⟩⟩
  · refine le_antisymm (by rw [evenBETConst_def]; exact
      prefixScaledMin_le_one_div_two_mul_harmonicDiff hn a) ?_
    rw [le_prefixScaledMin_iff (by omega : 1 ≤ 2 * n)]
    intro m hm1 hm_le
    obtain ⟨hne, hsort, hmin_ge, _⟩ := evenChainAsc_observables hn hm1 hm_le
    obtain ⟨_, hMin, _⟩ := finStickMin_and_Max_of_sorted_list hm1 hm_le hsort (ha_len m hm1 hm_le)
    rwa [hMin]
  · intro m hm1 hm_le
    obtain ⟨hne, hsort, hmin_ge, hratio_lt⟩ := evenChainAsc_observables hn hm1 hm_le
    obtain ⟨_, hMin, hMax⟩ :=
      finStickMin_and_Max_of_sorted_list hm1 hm_le hsort (ha_len m hm1 hm_le)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hhead_pos : 0 < (evenChainAsc n m).head hne :=
      pos_of_mul_pos_right (lt_of_lt_of_le (evenBETConst_pos hn) hmin_ge) hm_pos.le
    rw [finStickRatio_def, hMax, hMin, div_lt_iff₀ hhead_pos]; exact hratio_lt

/-- Stick-length uniqueness for `2n`-BET sequences: any two `2n`-BET sequences (`1 ≤ n`) produce
identical stick-length multisets at every prefix `1 ≤ k ≤ 2 * n`. -/
theorem finStickLengthEquiv_of_isEvenBETSeq {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (2 * n) → UnitAddCircle} (ha : IsEvenBETSeq n a) (hb : IsEvenBETSeq n b) :
    FinStickLengthEquiv a b :=
  finStickLengthEquiv_of_prefixScaledMin_eq hn
    ((isEvenBETSeq_def n a).mp ha).2.1 ((isEvenBETSeq_def n b).mp hb).2.1

/-- Every `2n`-BET sequence (`1 ≤ n`) is a greedy finite stick-breaking sequence. -/
theorem isGreedyFinStickBreaking_of_isEvenBETSeq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (2 * n) → UnitAddCircle} (ha : IsEvenBETSeq n a) :
    IsGreedyFinStickBreaking a := by
  rw [isGreedyFinStickBreaking_def]
  obtain ⟨_, ha_min, ha_rat⟩ := (isEvenBETSeq_def n a).mp ha
  obtain ⟨ha_inj, ha_eq⟩ := finStickLengths_eq_evenChainAsc_of_prefixScaledMin_eq hn ha_min
  refine ⟨ha_inj, fun k hk1 hk ↦ (ha_rat k hk1 hk).le, fun k hk1 hk ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rest, hs_eq, hm_eq, _, _, hsort_s, hsort_m⟩ :=
    evenChainAsc_step_decomp hn hk1 (by omega)
  have hlen_k : finStickLengths a k (Nat.le_of_succ_le hk) = ↑(rest ++ [x + y]) :=
    (ha_eq k hk1 (Nat.le_of_succ_le hk)).trans (congrArg _ hm_eq)
  have hlen_s : finStickLengths a (k + 1) hk = ↑(x :: y :: rest) :=
    (ha_eq (k + 1) (by omega) hk).trans (congrArg _ hs_eq)
  obtain ⟨_, _, hMax_k⟩ := finStickMin_and_Max_of_sorted_list hk1 (Nat.le_of_succ_le hk)
    (hm_eq ▸ hsort_m) hlen_k
  have hmax_eq : finStickMax a k (Nat.le_of_succ_le hk) = x + y := by rw [hMax_k]; simp
  have herase_rest :
      (finStickLengths a k (Nat.le_of_succ_le hk)).erase
        (finStickMax a k (Nat.le_of_succ_le hk)) = ↑rest := by
    have hcoe : (↑(rest ++ [x + y]) : Multiset ℝ) = (x + y) ::ₘ ↑rest := by
      rw [← Multiset.coe_add, add_comm]; rfl
    rw [hlen_k, hmax_eq, hcoe, Multiset.erase_cons_head]
  obtain ⟨_, _, _, hratio_s⟩ := evenChainAsc_observables hn (m := k + 1) (by omega) hk
  have hsort_xyr : (x :: y :: rest).Pairwise (· ≤ ·) := hs_eq ▸ hsort_s
  refine ⟨x, hx, y, hy, hmax_eq.symm, ?_, ?_⟩
  · rw [hlen_s, herase_rest, add_comm]; simp [Multiset.cons_add]
  · intro r hr
    rw [herase_rest, Multiset.mem_coe] at hr
    have hxy : x ≤ y := (List.pairwise_cons.mp hsort_xyr).1 y List.mem_cons_self
    have hyr : y ≤ r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort_xyr).2).1 r hr
    have hr_le_last : r ≤ (x :: y :: rest).getLast (List.cons_ne_nil _ _) :=
      list_le_getLast_of_pairwise hsort_xyr (List.cons_ne_nil _ _)
        (List.mem_cons_of_mem x (List.mem_cons_of_mem y hr))
    have hlast_lt : (x :: y :: rest).getLast (List.cons_ne_nil _ _) < 2 * x := by
      simpa [hs_eq] using hratio_s
    exact ⟨hxy.trans hyr, hyr, by linarith, by linarith⟩

/-- Combined existence, stick-length uniqueness, and greediness theorem for `2n`-BET sequences
(`1 ≤ n`). -/
theorem exists_unique_and_greedy_isEvenBETSeq {n : ℕ} (hn : 1 ≤ n) :
    (∃ a : Fin (2 * n) → UnitAddCircle, IsEvenBETSeq n a) ∧
      (∀ a b : Fin (2 * n) → UnitAddCircle,
        IsEvenBETSeq n a → IsEvenBETSeq n b → FinStickLengthEquiv a b) ∧
      (∀ a : Fin (2 * n) → UnitAddCircle, IsEvenBETSeq n a → IsGreedyFinStickBreaking a) :=
  ⟨exists_isEvenBETSeq hn,
    fun _ _ ha hb ↦ finStickLengthEquiv_of_isEvenBETSeq hn ha hb,
    fun _ ha ↦ isGreedyFinStickBreaking_of_isEvenBETSeq hn ha⟩

end Papers.arxiv_2610_05067
