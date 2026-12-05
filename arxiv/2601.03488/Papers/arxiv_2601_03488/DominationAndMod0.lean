module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03488.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Domination Number of Prism Graphs and Exact Dominion for $n \equiv 0 \pmod 4$

Formalizes the Grinstead–Slater domination number theorem for prism graphs $G_n = C_n \square P_2$
($n \ge 3$), the sharp no-$\colD$ exclusion lemma for $n \ge 4$ with $n \not\equiv 2 \pmod 4$
(together with explicit minimum-dominating counterexamples containing $\colD$ for every
$n = 4t + 2 \ge 6$), and the complete cyclic classification and count $\zeta(G_n) = 4$ for
$n \equiv 0 \pmod 4$.

## Main declarations

- **Column supply accounting**: `colSupply`, `colExcess`, `sum_colSupply`, `sum_colExcess_eq`,
  `two_le_colSupply_of_isDomWord`, `colSupply_eq_two_imp`, `colExcess_eq_zero_iff`.
- **Canonical dominating words**: `altMod0Word`, `oddMod1Word`, `mod2DWord`, `oddMod3Word` and
  their domination and weight theorems.
- **Domination number of $G_n$**: `dominationNumber_prismGraph_mod_zero`,
  `dominationNumber_prismGraph_mod_one`, `dominationNumber_prismGraph_mod_two`,
  `dominationNumber_prismGraph_mod_three`, `dominationNumber_prismGraph`.
- **No-$\colD$ exclusion and counterexamples**: `no_D_counterexample_mod2`,
  `no_D_of_isMinDomWord`.
- **Classification and dominion for $n \equiv 0 \pmod 4$**: `classification_mod_zero`,
  `minDomWordEquivModZero`, `dominion_prismGraph_mod_zero`.

## Source correspondence

- `dominationNumber_prismGraph`: Theorem `\label{thm:gamma-prism}` (Grinstead–Slater 1991).
- `no_D_of_isMinDomWord` & `no_D_counterexample_mod2`: Lemma `\label{lem:no-D}` (Section 3.1).
- `classification_mod_zero`: Lemma `\label{lem:class-mod0}` (Section 3.2).
- `dominion_prismGraph_mod_zero`: Corollary `\label{cor:count-mod0}` (Section 3.2).

## Formalization Notes

- Lemma `\label{lem:no-D}` in `0_Main.tex` (lines 329–331) states
  that no minimum dominating word of $G_n$ contains $\colD$ for any $n \ge 4$. This fails for
  every $n = 4t + 2 \ge 6$ (`no_D_counterexample_mod2`: `(ACBC)^t DC` is minimum dominating of
  weight $2t+2$ and contains $\colD$) and holds sharply for $n \ge 4$ with $n \not\equiv 2 \pmod 4$
  (`no_D_of_isMinDomWord`).
-/

@[expose] public section

namespace Papers.arxiv_2601_03488

open SimpleGraph

/-! ### 1. Column Supply Accounting -/

section SupplyAccounting

/-- Local weight supply around column `i`:
$2 \mathrm{wt}(w_i) + \mathrm{wt}(w_{i-1}) + \mathrm{wt}(w_{i+1})$. -/
def colSupply {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) : ℕ :=
  2 * (w i).weight + (w (colPred i)).weight + (w (colSucc i)).weight

lemma colSupply_def {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) :
    colSupply w i = 2 * (w i).weight + (w (colPred i)).weight + (w (colSucc i)).weight := rfl

/-- Excess local weight supply at column `i` above the minimum threshold `2`. -/
def colExcess {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) : ℕ :=
  colSupply w i - 2

lemma colExcess_def {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) :
    colExcess w i = colSupply w i - 2 := rfl

/-- Total column supply equals $4\,\mathrm{wt}(w)$. -/
theorem sum_colSupply {n : ℕ} (w : Fin n → ColLetter) :
    ∑ i : Fin n, colSupply w i = 4 * wordWeight w := by
  simp only [colSupply_def, Finset.sum_add_distrib, ← Finset.mul_sum, wordWeight_def]
  have hpred : ∑ i : Fin n, (w (colPred i)).weight = ∑ i : Fin n, (w i).weight :=
    Fintype.sum_bijective colPred ⟨colPred_injective,
      Function.RightInverse.surjective colPred_colSucc⟩ _ _ fun _ ↦ rfl
  have hsucc : ∑ i : Fin n, (w (colSucc i)).weight = ∑ i : Fin n, (w i).weight :=
    Fintype.sum_bijective colSucc ⟨colSucc_injective,
      Function.RightInverse.surjective colSucc_colPred⟩ _ _ fun _ ↦ rfl
  rw [hpred, hsucc]
  omega

/-- Every column in a dominating word has local supply at least `2`. -/
theorem two_le_colSupply_of_isDomWord {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    (i : Fin n) : 2 ≤ colSupply w i := by
  have hi := (isDomWord_iff w).mp hw i
  rw [colSupply_def]
  cases hwi : w i <;> cases hwp : w (colPred i) <;> cases hws : w (colSucc i) <;>
    simp_all

/-- Excess plus `2` recovers local supply in any dominating word. -/
theorem colExcess_add_two_of_isDomWord {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    (i : Fin n) : colExcess w i + 2 = colSupply w i := by
  rw [colExcess_def]
  have h2 := two_le_colSupply_of_isDomWord hw i
  omega

/-- A column in a dominating word has zero excess iff its local supply equals `2`. -/
theorem colExcess_eq_zero_iff {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w) (i : Fin n) :
    colExcess w i = 0 ↔ colSupply w i = 2 := by
  rw [colExcess_def]
  have h2 := two_le_colSupply_of_isDomWord hw i
  omega

/-- Total excess supply of a dominating word equals $4\,\mathrm{wt}(w) - 2n$. -/
theorem sum_colExcess_eq {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w) :
    ∑ i : Fin n, colExcess w i = 4 * wordWeight w - 2 * n := by
  have hsum : ∑ i : Fin n, (colExcess w i + 2) = ∑ i : Fin n, colSupply w i :=
    Finset.sum_congr rfl fun i _ ↦ colExcess_add_two_of_isDomWord hw i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, sum_colSupply] at hsum
  omega

/-- Characterization of tight columns (`colSupply w i = 2`) in a dominating word. -/
theorem colSupply_eq_two_imp {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    {i : Fin n} (hsup : colSupply w i = 2) :
    w i ≠ .D ∧
    (w i = .A ∨ w i = .B → w (colPred i) = .C ∧ w (colSucc i) = .C) ∧
    (w i = .C →
      (w (colPred i) = .A ∧ w (colSucc i) = .B) ∨
      (w (colPred i) = .B ∧ w (colSucc i) = .A) ∨
      (w (colPred i) = .C ∧ w (colSucc i) = .D) ∨
      (w (colPred i) = .D ∧ w (colSucc i) = .C)) := by
  have hi := (isDomWord_iff w).mp hw i
  rw [colSupply_def] at hsup
  cases hwi : w i <;> cases hwp : w (colPred i) <;> cases hws : w (colSucc i) <;>
    simp_all

end SupplyAccounting

section IndexHelpers

private lemma val_colSucc_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (colSucc i).val = i.val + 1 := by
  rw [val_colSucc, Nat.mod_eq_of_lt hi]

private lemma colSucc_of_lt {n m : ℕ} (hm : m + 1 < n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ :=
  Fin.ext (val_colSucc_of_lt (i := ⟨m, by omega⟩) hm)

private lemma colSucc_eq_zero {n m : ℕ} (hm : m + 1 = n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
  ext
  rw [val_colSucc, hm, Nat.mod_self]

private lemma val_colPred_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (colPred i).val = i.val - 1 := by
  rw [val_colPred, show i.val + n - 1 = (i.val - 1) + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma colPred_of_pos {n m : ℕ} (h0 : 0 < m) (hm : m < n) :
    colPred (⟨m, hm⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
  Fin.ext (val_colPred_of_pos (i := ⟨m, hm⟩) h0)

private lemma colPred_eq_of_add {n m : ℕ} (hm : m + 1 < n) :
    colPred (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ := by
  ext
  rw [val_colPred, show m + 1 + n - 1 = m + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma colPred_zero_eq {n m : ℕ} (hm : m + 1 = n) :
    colPred (⟨0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
  ext
  rw [val_colPred, show 0 + n - 1 = m by omega, Nat.mod_eq_of_lt (by omega)]

private lemma sum_fin_eq_sum_range {n : ℕ} (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = ∑ m ∈ Finset.range n, if h : m < n then f ⟨m, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if h : m < n then f ⟨m, h⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

end IndexHelpers

/-! ### 2. Canonical Dominating Words by Congruence Class Modulo 4 -/

section CanonicalWords

/-- The periodic period-4 alternating word `(A C B C)^k` of length `4 * k`. -/
def altMod0Word (k : ℕ) (i : Fin (4 * k)) : ColLetter :=
  match i.val % 4 with
  | 0 => .A
  | 1 => .C
  | 2 => .B
  | _ => .C

@[simp]
lemma altMod0Word_apply (k : ℕ) (i : Fin (4 * k)) :
    altMod0Word k i = match i.val % 4 with
      | 0 => .A
      | 1 => .C
      | 2 => .B
      | _ => .C := rfl

private lemma succ_mod_four {m a : ℕ} (hm : 4 ∣ m) (ha : a < m) :
    ((a + 1) % m) % 4 = (a + 1) % 4 := by
  rcases lt_or_ge (a + 1) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : a + 1 = m := by omega
    rw [heq, Nat.mod_self]
    exact (Nat.dvd_iff_mod_eq_zero.mp hm).symm

private lemma pred_mod_four {m a : ℕ} (hm : 4 ∣ m) (ha : a < m) :
    ((a + m - 1) % m) % 4 = (a + 3) % 4 := by
  obtain ⟨q, rfl⟩ := hm
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · have hq : 1 ≤ q := by omega
    have hsub : 0 + 4 * q - 1 < 4 * q := by omega
    rw [Nat.mod_eq_of_lt hsub]
    omega
  · have hsub : a + 4 * q - 1 = (a - 1) + 4 * q := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - 1 < 4 * q)]
    omega

theorem isDomWord_altMod0Word (k : ℕ) : IsDomWord (altMod0Word k) := by
  intro i
  have hdvd : 4 ∣ 4 * k := ⟨k, rfl⟩
  have hs : (colSucc i).val % 4 = (i.val + 1) % 4 := by
    rw [val_colSucc]
    exact succ_mod_four hdvd i.isLt
  have hp : (colPred i).val % 4 = (i.val + 3) % 4 := by
    rw [val_colPred]
    exact pred_mod_four hdvd i.isLt
  have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (i.val + 1) % 4 = (i.val % 4 + 1) % 4 := Nat.add_mod _ _ _
  have h3 : (i.val + 3) % 4 = (i.val % 4 + 3) % 4 := Nat.add_mod _ _ _
  simp only [altMod0Word_apply, hs, hp, h1, h3]
  interval_cases i.val % 4 <;> decide

private lemma sum_block_four {m : ℕ} (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (4 * m), f i =
      ∑ q ∈ Finset.range m, (f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem wordWeight_altMod0Word (k : ℕ) : wordWeight (altMod0Word k) = 2 * k := by
  rw [wordWeight_def, sum_fin_eq_sum_range, sum_block_four]
  have hterm : ∀ q ∈ Finset.range k,
      (if h : 4 * q < 4 * k then (altMod0Word k ⟨4 * q, h⟩).weight else 0) +
      (if h : 4 * q + 1 < 4 * k then (altMod0Word k ⟨4 * q + 1, h⟩).weight else 0) +
      (if h : 4 * q + 2 < 4 * k then (altMod0Word k ⟨4 * q + 2, h⟩).weight else 0) +
      (if h : 4 * q + 3 < 4 * k then (altMod0Word k ⟨4 * q + 3, h⟩).weight else 0) = 2 := by
    intro q hq
    have hqlt : q < k := Finset.mem_range.mp hq
    simp only [show 4 * q < 4 * k by omega, show 4 * q + 1 < 4 * k by omega,
      show 4 * q + 2 < 4 * k by omega, show 4 * q + 3 < 4 * k by omega, ↓reduceDIte,
      altMod0Word_apply]
    have hm0 : (4 * q) % 4 = 0 := by omega
    have hm1 : (4 * q + 1) % 4 = 1 := by omega
    have hm2 : (4 * q + 2) % 4 = 2 := by omega
    have hm3 : (4 * q + 3) % 4 = 3 := by omega
    rw [hm0, hm1, hm2, hm3]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Canonical minimum dominating word `A (A C B C)^k` for $n = 4k + 1$. -/
def oddMod1Word (k : ℕ) (i : Fin (4 * k + 1)) : ColLetter :=
  if i.val = 0 then .A
  else match (i.val - 1) % 4 with
    | 0 => .A
    | 1 => .C
    | 2 => .B
    | _ => .C

@[simp]
lemma oddMod1Word_apply (k : ℕ) (i : Fin (4 * k + 1)) :
    oddMod1Word k i = if i.val = 0 then .A
      else match (i.val - 1) % 4 with
        | 0 => .A
        | 1 => .C
        | 2 => .B
        | _ => .C := rfl

theorem isDomWord_oddMod1Word (k : ℕ) : IsDomWord (oddMod1Word k) := by
  rcases k with _ | k
  · decide
  · intro i
    have hi := i.isLt
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hs := colSucc_of_lt (n := 4 * (k + 1) + 1) (m := 0) (by omega)
      have hp := colPred_zero_eq (n := 4 * (k + 1) + 1) (m := 4 * (k + 1)) rfl
      rw [hi0, hs, hp]
      simp only [oddMod1Word_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        show 4 * (k + 1) ≠ 0 by omega]
      have hm2 : (4 * (k + 1) - 1) % 4 = 3 := by omega
      rw [hm2]
      decide
    · by_cases hlast : i.val = 4 * (k + 1)
      · have hil : i = ⟨4 * (k + 1), by omega⟩ := Fin.ext hlast
        have hs := colSucc_eq_zero (n := 4 * (k + 1) + 1) (m := 4 * (k + 1)) rfl
        have hp := colPred_of_pos (n := 4 * (k + 1) + 1) (m := 4 * (k + 1)) (by omega) (by omega)
        rw [hil, hs, hp]
        simp only [oddMod1Word_apply, show 4 * (k + 1) ≠ 0 by omega,
          show 4 * (k + 1) - 1 ≠ 0 by omega, ↓reduceIte]
        have hm1 : (4 * (k + 1) - 1) % 4 = 3 := by omega
        have hm2 : (4 * (k + 1) - 1 - 1) % 4 = 2 := by omega
        rw [hm1, hm2]
        decide
      · have hs := val_colSucc_of_lt (i := i) (by omega)
        have hp := val_colPred_of_pos (i := i) hpos
        by_cases hp0 : (colPred i).val = 0
        · simp only [oddMod1Word_apply, Nat.ne_of_gt hpos, ↓reduceIte, hp0, hs]
          have h1 : i.val = 1 := by omega
          simp [h1]
        · have hsub_ne : i.val - 1 ≠ 0 := by omega
          have hadd_ne : i.val + 1 ≠ 0 := by omega
          simp only [oddMod1Word_apply, Nat.ne_of_gt hpos, ↓reduceIte, hs, hp, hsub_ne, hadd_ne]
          have hm : (i.val - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
          have h1 : (i.val + 1 - 1) % 4 = ((i.val - 1) % 4 + 1) % 4 := by omega
          have h3 : (i.val - 1 - 1) % 4 = ((i.val - 1) % 4 + 3) % 4 := by omega
          rw [h1, h3]
          interval_cases (i.val - 1) % 4 <;> decide

theorem wordWeight_oddMod1Word (k : ℕ) : wordWeight (oddMod1Word k) = 2 * k + 1 := by
  rw [wordWeight_def, sum_fin_eq_sum_range, Finset.sum_range_succ', sum_block_four]
  have h0 : (if h : 0 < 4 * k + 1 then (oddMod1Word k ⟨0, h⟩).weight else 0) = 1 := by
    simp [show 0 < 4 * k + 1 by omega]
  have hterm : ∀ q ∈ Finset.range k,
      (if h : 4 * q + 1 < 4 * k + 1 then (oddMod1Word k ⟨4 * q + 1, h⟩).weight else 0) +
      (if h : 4 * q + 1 + 1 < 4 * k + 1 then
        (oddMod1Word k ⟨4 * q + 1 + 1, h⟩).weight else 0) +
      (if h : 4 * q + 2 + 1 < 4 * k + 1 then
        (oddMod1Word k ⟨4 * q + 2 + 1, h⟩).weight else 0) +
      (if h : 4 * q + 3 + 1 < 4 * k + 1 then
        (oddMod1Word k ⟨4 * q + 3 + 1, h⟩).weight else 0) = 2 := by
    intro q hq
    have hqlt : q < k := Finset.mem_range.mp hq
    simp only [show 4 * q + 1 < 4 * k + 1 by omega, show 4 * q + 1 + 1 < 4 * k + 1 by omega,
      show 4 * q + 2 + 1 < 4 * k + 1 by omega, show 4 * q + 3 + 1 < 4 * k + 1 by omega,
      ↓reduceDIte, oddMod1Word_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hm0 : (4 * q + 1 - 1) % 4 = 0 := by omega
    have hm1 : (4 * q + 1 + 1 - 1) % 4 = 1 := by omega
    have hm2 : (4 * q + 2 + 1 - 1) % 4 = 2 := by omega
    have hm3 : (4 * q + 3 + 1 - 1) % 4 = 3 := by omega
    rw [hm0, hm1, hm2, hm3]
    rfl
  rw [h0, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- Minimum dominating word `(A C B C)^t D C` of length `4 * t + 2` containing `D`. -/
def mod2DWord (t : ℕ) (i : Fin (4 * t + 2)) : ColLetter :=
  if i.val < 4 * t then
    match i.val % 4 with
    | 0 => .A
    | 1 => .C
    | 2 => .B
    | _ => .C
  else if i.val = 4 * t then .D
  else .C

@[simp]
lemma mod2DWord_apply (t : ℕ) (i : Fin (4 * t + 2)) :
    mod2DWord t i = if i.val < 4 * t then
        match i.val % 4 with
        | 0 => .A
        | 1 => .C
        | 2 => .B
        | _ => .C
      else if i.val = 4 * t then .D
      else .C := rfl

theorem isDomWord_mod2DWord {t : ℕ} (ht : 1 ≤ t) : IsDomWord (mod2DWord t) := by
  intro i
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    have hs := colSucc_of_lt (n := 4 * t + 2) (m := 0) (by omega)
    have hp := colPred_zero_eq (n := 4 * t + 2) (m := 4 * t + 1) rfl
    rw [hi0, hs, hp]
    simp only [mod2DWord_apply, show (0 : ℕ) < 4 * t by omega, show (1 : ℕ) < 4 * t by omega,
      show ¬ (4 * t + 1 < 4 * t) by omega, show 4 * t + 1 ≠ 4 * t by omega, ↓reduceIte]
    decide
  · by_cases hlast : i.val = 4 * t + 1
    · have hil : i = ⟨4 * t + 1, by omega⟩ := Fin.ext hlast
      have hs := colSucc_eq_zero (n := 4 * t + 2) (m := 4 * t + 1) rfl
      have hp := colPred_eq_of_add (n := 4 * t + 2) (m := 4 * t) (by omega)
      rw [hil, hs, hp]
      simp only [mod2DWord_apply, show (0 : ℕ) < 4 * t by omega, show ¬ (4 * t < 4 * t) by omega,
        show ¬ (4 * t + 1 < 4 * t) by omega, show 4 * t + 1 ≠ 4 * t by omega, ↓reduceIte]
      decide
    · by_cases hD : i.val = 4 * t
      · have hiD : i = ⟨4 * t, by omega⟩ := Fin.ext hD
        have hs := colSucc_of_lt (n := 4 * t + 2) (m := 4 * t) (by omega)
        have hp := colPred_of_pos (n := 4 * t + 2) (m := 4 * t) (by omega) (by omega)
        rw [hiD, hs, hp]
        simp only [mod2DWord_apply, lt_self_iff_false, ↓reduceIte]
        have hlt : 4 * t - 1 < 4 * t := by omega
        have hm : (4 * t - 1) % 4 = 3 := by omega
        simp [hlt, hm]
      · by_cases hpreD : i.val = 4 * t - 1
        · have hip : i = ⟨4 * t - 1, by omega⟩ := Fin.ext hpreD
          have hs : colSucc (⟨4 * t - 1, by omega⟩ : Fin (4 * t + 2)) = ⟨4 * t, by omega⟩ := by
            ext
            rw [val_colSucc_of_lt (by omega)]
            dsimp
            omega
          have hp := colPred_of_pos (n := 4 * t + 2) (m := 4 * t - 1) (by omega) (by omega)
          rw [hip, hs, hp]
          have hlt1 : 4 * t - 1 < 4 * t := by omega
          have hlt2 : 4 * t - 1 - 1 < 4 * t := by omega
          have hm1 : (4 * t - 1) % 4 = 3 := by omega
          have hm2 : (4 * t - 1 - 1) % 4 = 2 := by omega
          simp only [mod2DWord_apply, hlt1, hlt2, lt_self_iff_false, ↓reduceIte, hm1, hm2]
          decide
        · have hs := val_colSucc_of_lt (i := i) (by omega)
          have hp := val_colPred_of_pos (i := i) hpos
          have hlt0 : i.val < 4 * t := by omega
          have hlts : i.val + 1 < 4 * t := by omega
          have hltp : i.val - 1 < 4 * t := by omega
          simp only [mod2DWord_apply, hs, hp, hlt0, hlts, hltp, ↓reduceIte]
          have hm : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
          have h1 : (i.val + 1) % 4 = (i.val % 4 + 1) % 4 := Nat.add_mod _ _ _
          have h3 : (i.val - 1) % 4 = (i.val % 4 + 3) % 4 := by omega
          rw [h1, h3]
          interval_cases i.val % 4 <;> decide

theorem wordWeight_mod2DWord (t : ℕ) : wordWeight (mod2DWord t) = 2 * t + 2 := by
  rw [wordWeight_def, sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    sum_block_four]
  have hterm : ∀ q ∈ Finset.range t,
      (if h : 4 * q < 4 * t + 2 then (mod2DWord t ⟨4 * q, h⟩).weight else 0) +
      (if h : 4 * q + 1 < 4 * t + 2 then (mod2DWord t ⟨4 * q + 1, h⟩).weight else 0) +
      (if h : 4 * q + 2 < 4 * t + 2 then (mod2DWord t ⟨4 * q + 2, h⟩).weight else 0) +
      (if h : 4 * q + 3 < 4 * t + 2 then (mod2DWord t ⟨4 * q + 3, h⟩).weight else 0) = 2 := by
    intro q hq
    have hqlt : q < t := Finset.mem_range.mp hq
    simp only [show 4 * q < 4 * t + 2 by omega, show 4 * q + 1 < 4 * t + 2 by omega,
      show 4 * q + 2 < 4 * t + 2 by omega, show 4 * q + 3 < 4 * t + 2 by omega, ↓reduceDIte,
      mod2DWord_apply, show 4 * q < 4 * t by omega, show 4 * q + 1 < 4 * t by omega,
      show 4 * q + 2 < 4 * t by omega, show 4 * q + 3 < 4 * t by omega, ↓reduceIte]
    have hm0 : (4 * q) % 4 = 0 := by omega
    have hm1 : (4 * q + 1) % 4 = 1 := by omega
    have hm2 : (4 * q + 2) % 4 = 2 := by omega
    have hm3 : (4 * q + 3) % 4 = 3 := by omega
    rw [hm0, hm1, hm2, hm3]
    rfl
  have hD : (if h : 4 * t < 4 * t + 2 then (mod2DWord t ⟨4 * t, h⟩).weight else 0) = 2 := by
    simp [show 4 * t < 4 * t + 2 by omega]
  have hC :
      (if h : 4 * t + 1 < 4 * t + 2 then (mod2DWord t ⟨4 * t + 1, h⟩).weight else 0) = 0 := by
    simp [show 4 * t + 1 < 4 * t + 2 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, hD, hC]
  omega

/-- Canonical minimum dominating word `B (A C B C)^k` for $n = 4k + 3$. -/
def oddMod3Word (k : ℕ) (i : Fin (4 * k + 3)) : ColLetter :=
  if i.val = 0 then .B
  else match (i.val - 1) % 4 with
    | 0 => .A
    | 1 => .C
    | 2 => .B
    | _ => .C

@[simp]
lemma oddMod3Word_apply (k : ℕ) (i : Fin (4 * k + 3)) :
    oddMod3Word k i = if i.val = 0 then .B
      else match (i.val - 1) % 4 with
        | 0 => .A
        | 1 => .C
        | 2 => .B
        | _ => .C := rfl

theorem isDomWord_oddMod3Word (k : ℕ) : IsDomWord (oddMod3Word k) := by
  intro i
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    have hs := colSucc_of_lt (n := 4 * k + 3) (m := 0) (by omega)
    have hp := colPred_zero_eq (n := 4 * k + 3) (m := 4 * k + 2) rfl
    rw [hi0, hs, hp]
    simp only [oddMod3Word_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show 4 * k + 2 ≠ 0 by omega]
    have hm : (4 * k + 2 - 1) % 4 = 1 := by omega
    rw [hm]
    decide
  · by_cases hlast : i.val = 4 * k + 2
    · have hil : i = ⟨4 * k + 2, by omega⟩ := Fin.ext hlast
      have hs := colSucc_eq_zero (n := 4 * k + 3) (m := 4 * k + 2) rfl
      have hp := colPred_of_pos (n := 4 * k + 3) (m := 4 * k + 2) (by omega) (by omega)
      rw [hil, hs, hp]
      simp only [oddMod3Word_apply, show 4 * k + 2 ≠ 0 by omega,
        show 4 * k + 2 - 1 ≠ 0 by omega, ↓reduceIte]
      have hm1 : (4 * k + 2 - 1) % 4 = 1 := by omega
      have hm2 : (4 * k + 2 - 1 - 1) % 4 = 0 := by omega
      rw [hm1, hm2]
      decide
    · have hs := val_colSucc_of_lt (i := i) (by omega)
      have hp := val_colPred_of_pos (i := i) hpos
      by_cases hp0 : (colPred i).val = 0
      · simp only [oddMod3Word_apply, Nat.ne_of_gt hpos, ↓reduceIte, hp0, hs]
        have h1 : i.val = 1 := by omega
        simp [h1]
      · have hsub_ne : i.val - 1 ≠ 0 := by omega
        have hadd_ne : i.val + 1 ≠ 0 := by omega
        simp only [oddMod3Word_apply, Nat.ne_of_gt hpos, ↓reduceIte, hs, hp, hsub_ne, hadd_ne]
        have hm : (i.val - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
        have h1 : (i.val + 1 - 1) % 4 = ((i.val - 1) % 4 + 1) % 4 := by omega
        have h3 : (i.val - 1 - 1) % 4 = ((i.val - 1) % 4 + 3) % 4 := by omega
        rw [h1, h3]
        interval_cases (i.val - 1) % 4 <;> decide

theorem wordWeight_oddMod3Word (k : ℕ) : wordWeight (oddMod3Word k) = 2 * k + 2 := by
  rw [wordWeight_def, sum_fin_eq_sum_range, Finset.sum_range_succ',
    show 4 * k + 2 = 4 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    sum_block_four]
  have h0 : (if h : 0 < 4 * k + 3 then (oddMod3Word k ⟨0, h⟩).weight else 0) = 1 := by
    simp [show 0 < 4 * k + 3 by omega]
  have hterm : ∀ q ∈ Finset.range k,
      (if h : 4 * q + 1 < 4 * k + 3 then (oddMod3Word k ⟨4 * q + 1, h⟩).weight else 0) +
      (if h : 4 * q + 1 + 1 < 4 * k + 3 then
        (oddMod3Word k ⟨4 * q + 1 + 1, h⟩).weight else 0) +
      (if h : 4 * q + 2 + 1 < 4 * k + 3 then
        (oddMod3Word k ⟨4 * q + 2 + 1, h⟩).weight else 0) +
      (if h : 4 * q + 3 + 1 < 4 * k + 3 then
        (oddMod3Word k ⟨4 * q + 3 + 1, h⟩).weight else 0) = 2 := by
    intro q hq
    have hqlt : q < k := Finset.mem_range.mp hq
    simp only [show 4 * q + 1 < 4 * k + 3 by omega, show 4 * q + 1 + 1 < 4 * k + 3 by omega,
      show 4 * q + 2 + 1 < 4 * k + 3 by omega, show 4 * q + 3 + 1 < 4 * k + 3 by omega,
      ↓reduceDIte, oddMod3Word_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hm0 : (4 * q + 1 - 1) % 4 = 0 := by omega
    have hm1 : (4 * q + 1 + 1 - 1) % 4 = 1 := by omega
    have hm2 : (4 * q + 2 + 1 - 1) % 4 = 2 := by omega
    have hm3 : (4 * q + 3 + 1 - 1) % 4 = 3 := by omega
    rw [hm0, hm1, hm2, hm3]
    rfl
  have hl1 :
      (if h : 4 * k + 1 < 4 * k + 3 then (oddMod3Word k ⟨4 * k + 1, h⟩).weight else 0) = 1 := by
    simp only [show 4 * k + 1 < 4 * k + 3 by omega, ↓reduceDIte, oddMod3Word_apply,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hm : (4 * k + 1 - 1) % 4 = 0 := by omega
    rw [hm]
    rfl
  have hl2 :
      (if h : 4 * k + 1 + 1 < 4 * k + 3 then
        (oddMod3Word k ⟨4 * k + 1 + 1, h⟩).weight else 0) = 0 := by
    simp only [show 4 * k + 1 + 1 < 4 * k + 3 by omega, ↓reduceDIte, oddMod3Word_apply,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hm : (4 * k + 1 + 1 - 1) % 4 = 1 := by omega
    rw [hm]
    rfl
  rw [h0, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, hl1, hl2]
  omega

end CanonicalWords

/-! ### 3. Domination Number of the Prism Graph (Grinstead–Slater) -/

section DominationNumber

/-- In any dominating word of length `n`, $2n \le 4\,\mathrm{wt}(w)$. -/
theorem two_mul_n_le_four_mul_weight {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w) :
    2 * n ≤ 4 * wordWeight w := by
  calc
    2 * n = ∑ _ : Fin n, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, colSupply w i :=
      Finset.sum_le_sum fun i _ ↦ two_le_colSupply_of_isDomWord hw i
    _ = 4 * wordWeight w := sum_colSupply w

/-- **Grinstead–Slater domination number** for $n \equiv 0 \pmod 4$ ($k \ge 1$). -/
theorem dominationNumber_prismGraph_mod_zero {k : ℕ} (hk : 1 ≤ k) :
    (prismGraph (4 * k)).dominationNumber = 2 * k := by
  have hn : 3 ≤ 4 * k := by omega
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_prismGraph_le_of_isDomWord hn (isDomWord_altMod0Word k)).trans_eq
      (wordWeight_altMod0Word k)
  · obtain ⟨S, hS, hcard⟩ := (prismGraph (4 * k)).exists_isDominatingSet_card_eq_dominationNumber
    let w := (wordFinsetEquiv (4 * k)).symm S
    have hw : IsDomWord w := (isDomWord_iff_isDominatingSet hn w).mpr (by simpa [w] using hS)
    have hwt : wordWeight w = S.card := by
      rw [← card_wordFinsetEquiv, (wordFinsetEquiv (4 * k)).apply_symm_apply]
    have h4 := two_mul_n_le_four_mul_weight hw
    omega

/-- **Grinstead–Slater domination number** for $n \equiv 1 \pmod 4$ ($k \ge 1$). -/
theorem dominationNumber_prismGraph_mod_one {k : ℕ} (hk : 1 ≤ k) :
    (prismGraph (4 * k + 1)).dominationNumber = 2 * k + 1 := by
  have hn : 3 ≤ 4 * k + 1 := by omega
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_prismGraph_le_of_isDomWord hn (isDomWord_oddMod1Word k)).trans_eq
      (wordWeight_oddMod1Word k)
  · obtain ⟨S, hS, hcard⟩ :=
      (prismGraph (4 * k + 1)).exists_isDominatingSet_card_eq_dominationNumber
    let w := (wordFinsetEquiv (4 * k + 1)).symm S
    have hw : IsDomWord w := (isDomWord_iff_isDominatingSet hn w).mpr (by simpa [w] using hS)
    have hwt : wordWeight w = S.card := by
      rw [← card_wordFinsetEquiv, (wordFinsetEquiv (4 * k + 1)).apply_symm_apply]
    have h4 := two_mul_n_le_four_mul_weight hw
    omega

/-- **Grinstead–Slater domination number** for $n \equiv 3 \pmod 4$ ($k \ge 0$). -/
theorem dominationNumber_prismGraph_mod_three (k : ℕ) :
    (prismGraph (4 * k + 3)).dominationNumber = 2 * k + 2 := by
  have hn : 3 ≤ 4 * k + 3 := by omega
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_prismGraph_le_of_isDomWord hn (isDomWord_oddMod3Word k)).trans_eq
      (wordWeight_oddMod3Word k)
  · obtain ⟨S, hS, hcard⟩ :=
      (prismGraph (4 * k + 3)).exists_isDominatingSet_card_eq_dominationNumber
    let w := (wordFinsetEquiv (4 * k + 3)).symm S
    have hw : IsDomWord w := (isDomWord_iff_isDominatingSet hn w).mpr (by simpa [w] using hS)
    have hwt : wordWeight w = S.card := by
      rw [← card_wordFinsetEquiv, (wordFinsetEquiv (4 * k + 3)).apply_symm_apply]
    have h4 := two_mul_n_le_four_mul_weight hw
    omega

private lemma tight_supply_eq_shift_altMod0 {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ColLetter}
    (hw : IsDomWord w) (hall : ∀ i : Fin n, colSupply w i = 2) :
    4 ∣ n ∧ ∃ r : Fin 4, ∀ i : Fin n,
      w i = match (i.val + r.val) % 4 with
        | 0 => .A
        | 1 => .C
        | 2 => .B
        | _ => .C := by
  have hnoD : ∀ i : Fin n, w i ≠ .D := fun i ↦ (colSupply_eq_two_imp hw (hall i)).1
  have hsingle : ∀ i : Fin n, w i = .A ∨ w i = .B → w (colPred i) = .C ∧ w (colSucc i) = .C :=
    fun i ↦ (colSupply_eq_two_imp hw (hall i)).2.1
  have hC : ∀ i : Fin n, w i = .C →
      (w (colPred i) = .A ∧ w (colSucc i) = .B) ∨ (w (colPred i) = .B ∧ w (colSucc i) = .A) := by
    intro i hi
    rcases (colSupply_eq_two_imp hw (hall i)).2.2 hi with h | h | ⟨_, hD⟩ | ⟨hD, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hD (hnoD _)
    · exact absurd hD (hnoD _)
  have hC_succ : ∀ i : Fin n, w i = .C →
      (w (colPred i) = .A → w (colSucc i) = .B) ∧
      (w (colPred i) = .B → w (colSucc i) = .A) := by
    intro i hi
    rcases hC i hi with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · exact ⟨fun _ ↦ hs, fun h ↦ (by cases h.symm.trans hp)⟩
    · exact ⟨fun h ↦ (by cases h.symm.trans hp), fun _ ↦ hs⟩
  have h04 : ∀ (m : ℕ) (hm : m + 4 < n),
      w ⟨m + 4, hm⟩ = w ⟨m, by omega⟩ := by
    intro m hm
    have hs1 := colSucc_of_lt (n := n) (m := m) (by omega)
    have hs2 := colSucc_of_lt (n := n) (m := m + 1) (by omega)
    have hs3 := colSucc_of_lt (n := n) (m := m + 2) (by omega)
    have hs4 := colSucc_of_lt (n := n) (m := m + 3) (by omega)
    have hp1 := colPred_eq_of_add (n := n) (m := m) (by omega)
    have hp2 := colPred_eq_of_add (n := n) (m := m + 1) (by omega)
    have hp3 := colPred_eq_of_add (n := n) (m := m + 2) (by omega)
    cases hwm : w ⟨m, by omega⟩ with
    | D => exact absurd hwm (hnoD _)
    | A =>
      have h1 : w ⟨m + 1, by omega⟩ = .C := by
        simpa [hs1] using (hsingle ⟨m, by omega⟩ (Or.inl hwm)).2
      have h2 : w ⟨m + 2, by omega⟩ = .B := by
        have h := (hC_succ ⟨m + 1, by omega⟩ h1).1
        rw [hp1, hs2, hwm] at h
        exact h rfl
      have h3 : w ⟨m + 3, by omega⟩ = .C := by
        simpa [hs3] using (hsingle ⟨m + 2, by omega⟩ (Or.inr h2)).2
      have h4 : w ⟨m + 4, hm⟩ = .A := by
        have h := (hC_succ ⟨m + 3, by omega⟩ h3).2
        rw [hp3, hs4, h2] at h
        exact h rfl
      exact h4
    | B =>
      have h1 : w ⟨m + 1, by omega⟩ = .C := by
        simpa [hs1] using (hsingle ⟨m, by omega⟩ (Or.inr hwm)).2
      have h2 : w ⟨m + 2, by omega⟩ = .A := by
        have h := (hC_succ ⟨m + 1, by omega⟩ h1).2
        rw [hp1, hs2, hwm] at h
        exact h rfl
      have h3 : w ⟨m + 3, by omega⟩ = .C := by
        simpa [hs3] using (hsingle ⟨m + 2, by omega⟩ (Or.inl h2)).2
      have h4 : w ⟨m + 4, hm⟩ = .B := by
        have h := (hC_succ ⟨m + 3, by omega⟩ h3).1
        rw [hp3, hs4, h2] at h
        exact h rfl
      exact h4
    | C =>
      rcases hC ⟨m, by omega⟩ hwm with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [hs1] at h1
        have h2 : w ⟨m + 2, by omega⟩ = .C := by
          simpa [hs2] using (hsingle ⟨m + 1, by omega⟩ (Or.inr h1)).2
        have h3 : w ⟨m + 3, by omega⟩ = .A := by
          have h := (hC_succ ⟨m + 2, by omega⟩ h2).2
          rw [hp2, hs3, h1] at h
          exact h rfl
        have h4 : w ⟨m + 4, hm⟩ = .C := by
          simpa [hs4] using (hsingle ⟨m + 3, by omega⟩ (Or.inl h3)).2
        exact h4
      · rw [hs1] at h1
        have h2 : w ⟨m + 2, by omega⟩ = .C := by
          simpa [hs2] using (hsingle ⟨m + 1, by omega⟩ (Or.inl h1)).2
        have h3 : w ⟨m + 3, by omega⟩ = .B := by
          have h := (hC_succ ⟨m + 2, by omega⟩ h2).1
          rw [hp2, hs3, h1] at h
          exact h rfl
        have h4 : w ⟨m + 4, hm⟩ = .C := by
          simpa [hs4] using (hsingle ⟨m + 3, by omega⟩ (Or.inr h3)).2
        exact h4
  have hs0 := colSucc_of_lt (n := n) (m := 0) (by omega)
  have hs1 := colSucc_of_lt (n := n) (m := 1) (by omega)
  have hs2 := colSucc_of_lt (n := n) (m := 2) (by omega)
  have hp1 := colPred_eq_of_add (n := n) (m := 0) (by omega)
  have hp2 := colPred_eq_of_add (n := n) (m := 1) (by omega)
  have hp_last := colPred_zero_eq (n := n) (m := n - 1) (by omega)
  have hw_prefix : ∃ r : Fin 4,
      (w ⟨0, by omega⟩ =
        match r.val with | 0 => .A | 1 => .C | 2 => .B | _ => .C) ∧
      (w ⟨1, by omega⟩ =
        match (1 + r.val) % 4 with | 0 => .A | 1 => .C | 2 => .B | _ => .C) ∧
      (w ⟨2, by omega⟩ =
        match (2 + r.val) % 4 with | 0 => .A | 1 => .C | 2 => .B | _ => .C) ∧
      (w ⟨3, by omega⟩ =
        match (3 + r.val) % 4 with | 0 => .A | 1 => .C | 2 => .B | _ => .C) := by
    cases hw0 : w ⟨0, by omega⟩ with
    | D => exact absurd hw0 (hnoD _)
    | A =>
      have h1 : w ⟨1, by omega⟩ = .C := by
        simpa [hs0] using (hsingle ⟨0, by omega⟩ (Or.inl hw0)).2
      have h2 : w ⟨2, by omega⟩ = .B := by
        have h := (hC_succ ⟨1, by omega⟩ h1).1
        rw [hp1, hs1] at h
        exact h hw0
      have h3 : w ⟨3, by omega⟩ = .C := by
        simpa [hs2] using (hsingle ⟨2, by omega⟩ (Or.inr h2)).2
      refine ⟨(0 : Fin 4), ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3]
    | B =>
      have h1 : w ⟨1, by omega⟩ = .C := by
        simpa [hs0] using (hsingle ⟨0, by omega⟩ (Or.inr hw0)).2
      have h2 : w ⟨2, by omega⟩ = .A := by
        have h := (hC_succ ⟨1, by omega⟩ h1).2
        rw [hp1, hs1] at h
        exact h hw0
      have h3 : w ⟨3, by omega⟩ = .C := by
        simpa [hs2] using (hsingle ⟨2, by omega⟩ (Or.inl h2)).2
      refine ⟨(2 : Fin 4), ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3]
    | C =>
      rcases hC ⟨0, by omega⟩ hw0 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [hs0] at h1
        have h1' : w ⟨1, by omega⟩ = .B := by simpa using h1
        have h2 : w ⟨2, by omega⟩ = .C := by
          simpa [hs1] using (hsingle ⟨1, by omega⟩ (Or.inr h1')).2
        have h3 : w ⟨3, by omega⟩ = .A := by
          have h := (hC_succ ⟨2, by omega⟩ h2).2
          rw [hp2, hs2] at h
          exact h h1'
        refine ⟨(1 : Fin 4), ?_, ?_, ?_, ?_⟩ <;> simp [h1', h2, h3]
      · rw [hs0] at h1
        have h1' : w ⟨1, by omega⟩ = .A := by simpa using h1
        have h2 : w ⟨2, by omega⟩ = .C := by
          simpa [hs1] using (hsingle ⟨1, by omega⟩ (Or.inl h1')).2
        have h3 : w ⟨3, by omega⟩ = .B := by
          have h := (hC_succ ⟨2, by omega⟩ h2).1
          rw [hp2, hs2] at h
          exact h h1'
        refine ⟨(3 : Fin 4), ?_, ?_, ?_, ?_⟩ <;> simp [h1', h2, h3]
  have hperiod : ∀ (m : ℕ) (hm : m < n),
      w ⟨m, hm⟩ = w ⟨m % 4, lt_of_le_of_lt (Nat.mod_le m 4) hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases lt_or_ge m 4 with hlt | hge
      · congr 1
        exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
      · have hstep := h04 (m - 4) (by omega)
        have heq1 : (⟨m - 4 + 4, (by omega : m - 4 + 4 < n)⟩ : Fin n) = ⟨m, hm⟩ :=
          Fin.ext (by dsimp; omega)
        have hmod : (m - 4) % 4 = m % 4 := by omega
        rw [heq1] at hstep
        rw [hstep, ih (m - 4) (by omega) (by omega)]
        congr 1
        exact Fin.ext hmod
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := hw_prefix
  have hformula : ∀ i : Fin n,
      w i =
        match (i.val + r.val) % 4 with | 0 => .A | 1 => .C | 2 => .B | _ => .C := by
    intro i
    have hrem : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    have hrlt := r.isLt
    rcases hrem with hm | hm | hm | hm
    · have hfin : (⟨i.val % 4, lt_of_le_of_lt (Nat.mod_le i.val 4) i.isLt⟩ : Fin n) =
          ⟨0, by omega⟩ := Fin.ext hm
      rw [hperiod i.val i.isLt, hfin, hr0, show (i.val + r.val) % 4 = r.val by omega]
    · have hfin : (⟨i.val % 4, lt_of_le_of_lt (Nat.mod_le i.val 4) i.isLt⟩ : Fin n) =
          ⟨1, by omega⟩ := Fin.ext hm
      rw [hperiod i.val i.isLt, hfin, hr1, show (i.val + r.val) % 4 = (1 + r.val) % 4 by omega]
    · have hfin : (⟨i.val % 4, lt_of_le_of_lt (Nat.mod_le i.val 4) i.isLt⟩ : Fin n) =
          ⟨2, by omega⟩ := Fin.ext hm
      rw [hperiod i.val i.isLt, hfin, hr2, show (i.val + r.val) % 4 = (2 + r.val) % 4 by omega]
    · have hfin : (⟨i.val % 4, lt_of_le_of_lt (Nat.mod_le i.val 4) i.isLt⟩ : Fin n) =
          ⟨3, by omega⟩ := Fin.ext hm
      rw [hperiod i.val i.isLt, hfin, hr3, show (i.val + r.val) % 4 = (3 + r.val) % 4 by omega]
  have hdvd : 4 ∣ n := by
    by_contra hndvd
    have hrem_cases : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have hlast := hformula ⟨n - 1, by omega⟩
    have hpenult := hformula ⟨n - 2, by omega⟩
    have hs_last := colSucc_eq_zero (n := n) (m := n - 1) (by omega)
    have hp_n1 := colPred_of_pos (n := n) (m := n - 1) (by omega) (by omega)
    have hfin_n2 : (⟨n - 1 - 1, (by omega : n - 1 - 1 < n)⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin_n2] at hp_n1
    fin_cases r
    · have hw0 : w ⟨0, by omega⟩ = .A := by simpa using hr0
      have hpA : w ⟨n - 1, by omega⟩ = .C := by
        simpa [hp_last] using (hsingle ⟨0, by omega⟩ (Or.inl hw0)).1
      have hprev : w ⟨n - 2, by omega⟩ = .B := by
        rcases hC ⟨n - 1, by omega⟩ hpA with ⟨_, hs⟩ | ⟨h, _⟩
        · rw [hs_last, hw0] at hs; cases hs
        · rw [hp_n1] at h; exact h
      dsimp only at hpenult
      rw [hprev] at hpenult
      rcases hrem_cases with hrem | hrem | hrem
      · have hm : (n - 2 + 0) % 4 = 3 := by omega
        rw [hm] at hpenult; cases hpenult
      · have hm : (n - 2 + 0) % 4 = 0 := by omega
        rw [hm] at hpenult; cases hpenult
      · have hm : (n - 2 + 0) % 4 = 1 := by omega
        rw [hm] at hpenult; cases hpenult
    · have hw0 : w ⟨0, by omega⟩ = .C := by simpa using hr0
      have hw1 : w ⟨1, by omega⟩ = .B := by simpa using hr1
      have hpC : w ⟨n - 1, by omega⟩ = .A := by
        rcases hC ⟨0, by omega⟩ hw0 with ⟨h, _⟩ | ⟨_, hs⟩
        · rw [hp_last] at h; exact h
        · rw [hs0] at hs
          have hs' : w ⟨1, by omega⟩ = .A := by simpa using hs
          rw [hw1] at hs'; cases hs'
      dsimp only at hlast
      rw [hpC] at hlast
      rcases hrem_cases with hrem | hrem | hrem
      · have hm : (n - 1 + 1) % 4 = 1 := by omega
        rw [hm] at hlast; cases hlast
      · have hm : (n - 1 + 1) % 4 = 2 := by omega
        rw [hm] at hlast; cases hlast
      · have hm : (n - 1 + 1) % 4 = 3 := by omega
        rw [hm] at hlast; cases hlast
    · have hw0 : w ⟨0, by omega⟩ = .B := by simpa using hr0
      have hpB : w ⟨n - 1, by omega⟩ = .C := by
        simpa [hp_last] using (hsingle ⟨0, by omega⟩ (Or.inr hw0)).1
      have hprev : w ⟨n - 2, by omega⟩ = .A := by
        rcases hC ⟨n - 1, by omega⟩ hpB with ⟨h, _⟩ | ⟨_, hs⟩
        · rw [hp_n1] at h; exact h
        · rw [hs_last, hw0] at hs; cases hs
      dsimp only at hpenult
      rw [hprev] at hpenult
      rcases hrem_cases with hrem | hrem | hrem
      · have hm : (n - 2 + 2) % 4 = 1 := by omega
        rw [hm] at hpenult; cases hpenult
      · have hm : (n - 2 + 2) % 4 = 2 := by omega
        rw [hm] at hpenult; cases hpenult
      · have hm : (n - 2 + 2) % 4 = 3 := by omega
        rw [hm] at hpenult; cases hpenult
    · have hw0 : w ⟨0, by omega⟩ = .C := by simpa using hr0
      have hw1 : w ⟨1, by omega⟩ = .A := by simpa using hr1
      have hpC : w ⟨n - 1, by omega⟩ = .B := by
        rcases hC ⟨0, by omega⟩ hw0 with ⟨_, hs⟩ | ⟨h, _⟩
        · rw [hs0] at hs
          have hs' : w ⟨1, by omega⟩ = .B := by simpa using hs
          rw [hw1] at hs'; cases hs'
        · rw [hp_last] at h; exact h
      dsimp only at hlast
      rw [hpC] at hlast
      rcases hrem_cases with hrem | hrem | hrem
      · have hm : (n - 1 + 3) % 4 = 3 := by omega
        rw [hm] at hlast; cases hlast
      · have hm : (n - 1 + 3) % 4 = 0 := by omega
        rw [hm] at hlast; cases hlast
      · have hm : (n - 1 + 3) % 4 = 1 := by omega
        rw [hm] at hlast; cases hlast
  exact ⟨hdvd, r, hformula⟩

/-- **Grinstead–Slater domination number** for $n \equiv 2 \pmod 4$ ($t \ge 1$). -/
theorem dominationNumber_prismGraph_mod_two {t : ℕ} (ht : 1 ≤ t) :
    (prismGraph (4 * t + 2)).dominationNumber = 2 * t + 2 := by
  have hn : 3 ≤ 4 * t + 2 := by omega
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_prismGraph_le_of_isDomWord hn (isDomWord_mod2DWord ht)).trans_eq
      (wordWeight_mod2DWord t)
  · obtain ⟨S, hS, hcard⟩ :=
      (prismGraph (4 * t + 2)).exists_isDominatingSet_card_eq_dominationNumber
    let w := (wordFinsetEquiv (4 * t + 2)).symm S
    have hw : IsDomWord w := (isDomWord_iff_isDominatingSet hn w).mpr (by simpa [w] using hS)
    have hwt : wordWeight w = S.card := by
      rw [← card_wordFinsetEquiv, (wordFinsetEquiv (4 * t + 2)).apply_symm_apply]
    have h4 := two_mul_n_le_four_mul_weight hw
    by_contra hlt
    have heq : wordWeight w = 2 * t + 1 := by omega
    have hsum : ∑ i : Fin (4 * t + 2), colSupply w i = ∑ _ : Fin (4 * t + 2), 2 := by
      rw [sum_colSupply, heq]; simp; omega
    have hall : ∀ i : Fin (4 * t + 2), colSupply w i = 2 := by
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin (4 * t + 2))), 2 ≤ colSupply w i :=
        fun i _ ↦ two_le_colSupply_of_isDomWord hw i
      exact fun i ↦
        ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i (Finset.mem_univ i)).symm
    obtain ⟨hdvd, _⟩ := tight_supply_eq_shift_altMod0 (by omega : 4 ≤ 4 * t + 2) hw hall
    omega

/-- **Grinstead–Slater domination number** $\gamma(G_n)$ for all $n \ge 3$. -/
theorem dominationNumber_prismGraph {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n).dominationNumber =
      if n % 4 = 0 then n / 2 else if n % 4 = 2 then n / 2 + 1 else (n + 1) / 2 := by
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    rw [dominationNumber_prismGraph_mod_zero (by omega)]
    have hm0 : (4 * k) % 4 = 0 := by omega
    simp only [hm0, ↓reduceIte]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rw [dominationNumber_prismGraph_mod_one (by omega)]
    have hm0 : (4 * k + 1) % 4 ≠ 0 := by omega
    have hm2 : (4 * k + 1) % 4 ≠ 2 := by omega
    simp only [hm0, hm2, ↓reduceIte]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 2 := ⟨n / 4, by omega⟩
    rw [dominationNumber_prismGraph_mod_two (by omega)]
    have hm2 : (4 * t + 2) % 4 = 2 := by omega
    simp [hm2]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [dominationNumber_prismGraph_mod_three k]
    have hm0 : (4 * k + 3) % 4 ≠ 0 := by omega
    have hm2 : (4 * k + 3) % 4 ≠ 2 := by omega
    simp only [hm0, hm2, ↓reduceIte]
    omega

end DominationNumber

/-! ### 4. No-`D` Exclusion (Sharp Form) and Counterexamples for $n \equiv 2 \pmod 4$ -/

section NoDExclusion

/-- **Counterexample to Lemma `lem:no-D`**: for every $n = 4t + 2 \ge 6$ ($t \ge 1$),
`mod2DWord t` is a minimum dominating word of $G_{4t+2}$ containing the letter $\colD$. -/
theorem no_D_counterexample_mod2 {t : ℕ} (ht : 1 ≤ t) :
    IsMinDomWord (mod2DWord t) ∧ ∃ i : Fin (4 * t + 2), mod2DWord t i = .D :=
  ⟨⟨isDomWord_mod2DWord ht,
      (wordWeight_mod2DWord t).trans (dominationNumber_prismGraph_mod_two ht).symm⟩,
    ⟨4 * t, by omega⟩, by simp⟩

/-- **Repaired Lemma `lem:no-D`**: for every $n \ge 4$ with $n \not\equiv 2 \pmod 4$, no minimum
dominating word of $G_n$ contains the letter $\colD$. -/
theorem no_D_of_isMinDomWord {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 ≠ 2)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) (i : Fin n) : w i ≠ .D := by
  intro hi
  have hex_ge : 2 ≤ colExcess w i := by
    rw [colExcess_def, colSupply_def, hi, ColLetter.weight_D]
    omega
  have hsum_ex : ∑ j : Fin n, colExcess w j = 4 * wordWeight w - 2 * n :=
    sum_colExcess_eq hw.1
  have hgamma : wordWeight w = (prismGraph n).dominationNumber := hw.2
  rw [dominationNumber_prismGraph (by omega)] at hgamma
  by_cases heven : n % 2 = 0
  · have hdiv4 : n % 4 = 0 := by omega
    rw [hdiv4] at hgamma
    simp only [↓reduceIte] at hgamma
    have hsum0 : ∑ j : Fin n, colExcess w j = 0 := by omega
    have hle_sum : colExcess w i ≤ ∑ j : Fin n, colExcess w j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have hne0 : n % 4 ≠ 0 := by omega
    have hn5 : 5 ≤ n := by omega
    simp only [hne0, hmod, ↓reduceIte] at hgamma
    have hsum2 : ∑ j : Fin n, colExcess w j = 2 := by omega
    have hle_sum : colExcess w i ≤ ∑ j : Fin n, colExcess w j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hex_eq : colExcess w i = 2 := by omega
    have hsup_eq : colSupply w i = 4 := by
      have h2 := two_le_colSupply_of_isDomWord hw.1 i
      rw [colExcess_def] at hex_eq
      omega
    rw [colSupply_def, hi, ColLetter.weight_D] at hsup_eq
    have hsC : w (colSucc i) = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
    have hs_ne : colSucc i ≠ i := colSucc_ne_self (by omega) i
    have hs_ex_le : colExcess w (colSucc i) + colExcess w i ≤ ∑ j : Fin n, colExcess w j := by
      have hsub : ({colSucc i, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset (f := colExcess w) hsub
      rwa [Finset.sum_pair hs_ne] at hsum_pair
    have hs_ex0 : colExcess w (colSucc i) = 0 := by omega
    have hs_sup2 : colSupply w (colSucc i) = 2 :=
      (colExcess_eq_zero_iff hw.1 (colSucc i)).mp hs_ex0
    rw [colSupply_def, hsC, ColLetter.weight_C, colPred_colSucc, hi, ColLetter.weight_D] at hs_sup2
    have hssC : w (colSucc (colSucc i)) = .C :=
      (ColLetter.weight_eq_zero_iff _).mp (by omega)
    have hsssD : w (colSucc (colSucc (colSucc i))) = .D :=
      (cc_forces_D_of_isDomWord hw.1 hsC hssC).2
    let j := colSucc (colSucc (colSucc i))
    have hj_ne : j ≠ i := by
      intro hji
      have hv := congrArg Fin.val hji
      dsimp only [j] at hv
      rw [val_colSucc, val_colSucc, val_colSucc, Nat.mod_add_mod, add_assoc,
        Nat.mod_add_mod, show i.val + 1 + (1 + 1) = i.val + 3 by omega] at hv
      have hilt := i.isLt
      rcases lt_or_ge (i.val + 3) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsub : i.val + 3 - n < n := by omega
        have heq : (i.val + 3) % n = i.val + 3 - n := by
          conv_lhs => rw [show i.val + 3 = (i.val + 3 - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        rw [heq] at hv
        omega
    have hj_ex : 2 ≤ colExcess w j := by
      rw [colExcess_def, colSupply_def, hsssD, ColLetter.weight_D]
      omega
    have hpair_le : colExcess w j + colExcess w i ≤ ∑ k : Fin n, colExcess w k := by
      have hsub : ({j, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset (f := colExcess w) hsub
      rwa [Finset.sum_pair hj_ne] at hsum_pair
    omega

end NoDExclusion

/-! ### 5. Classification and Dominion for $n \equiv 0 \pmod 4$ -/

section ModZero

/-- **Classification for $n \equiv 0 \pmod 4$** (`lem:class-mod0`): every minimum dominating word of
$G_{4k}$ ($k \ge 1$) is a cyclic shift of `(A C B C)^k`. -/
theorem classification_mod_zero {k : ℕ} (hk : 1 ≤ k) {w : Fin (4 * k) → ColLetter}
    (hw : IsMinDomWord w) : ∃ r : Fin 4, w = wordShift r.val (altMod0Word k) := by
  have hwt : wordWeight w = 2 * k := hw.2.trans (dominationNumber_prismGraph_mod_zero hk)
  have hsum : ∑ i : Fin (4 * k), colSupply w i = ∑ _ : Fin (4 * k), 2 := by
    rw [sum_colSupply, hwt]; simp; omega
  have hall : ∀ i : Fin (4 * k), colSupply w i = 2 := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (4 * k))), 2 ≤ colSupply w i :=
      fun i _ ↦ two_le_colSupply_of_isDomWord hw.1 i
    exact fun i ↦
      ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i (Finset.mem_univ i)).symm
  obtain ⟨_, r, hr⟩ := tight_supply_eq_shift_altMod0 (by omega : 4 ≤ 4 * k) hw.1 hall
  refine ⟨r, funext fun i ↦ ?_⟩
  rw [hr i, wordShift_apply, altMod0Word_apply, val_colAddNat]
  have hdvd : 4 ∣ 4 * k := ⟨k, rfl⟩
  rw [Nat.mod_mod_of_dvd (i.val + r.val) hdvd]

/-- Recover the cyclic phase `r : Fin 4` of a minimum dominating word for $G_{4k}$. -/
def wordToModZeroIdx {k : ℕ} (hk : 1 ≤ k) (w : Fin (4 * k) → ColLetter) : Fin 4 :=
  match w ⟨0, by omega⟩, w ⟨1, by omega⟩ with
  | .A, _ => 0
  | .C, .B => 1
  | .B, _ => 2
  | _, _ => 3

/-- Explicit bijection between minimum dominating words of $G_{4k}$ ($k \ge 1$) and `Fin 4`. -/
def minDomWordEquivModZero {k : ℕ} (hk : 1 ≤ k) :
    {w : Fin (4 * k) → ColLetter // IsMinDomWord w} ≃ Fin 4 where
  toFun w := wordToModZeroIdx hk w.1
  invFun r := ⟨wordShift r.val (altMod0Word k),
    (isMinDomWord_wordShift_iff r.val _).mpr
      ⟨isDomWord_altMod0Word k,
        (wordWeight_altMod0Word k).trans (dominationNumber_prismGraph_mod_zero hk).symm⟩⟩
  left_inv w := by
    obtain ⟨r, hr⟩ := classification_mod_zero hk w.2
    apply Subtype.ext
    change wordShift (wordToModZeroIdx hk w.1).val (altMod0Word k) = w.1
    rw [hr]
    have hidx : wordToModZeroIdx hk (wordShift r.val (altMod0Word k)) = r := by
      fin_cases r <;>
        simp [wordToModZeroIdx, wordShift_apply, altMod0Word_apply, val_colAddNat]
    rw [hidx]
  right_inv r := by
    fin_cases r <;>
      simp [wordToModZeroIdx, wordShift_apply, altMod0Word_apply, val_colAddNat]

@[simp]
lemma coe_minDomWordEquivModZero_symm_apply {k : ℕ} (hk : 1 ≤ k) (r : Fin 4) :
    ((minDomWordEquivModZero hk).symm r).1 = wordShift r.val (altMod0Word k) := rfl

/-- **Exact dominion for $n \equiv 0 \pmod 4$** (`cor:count-mod0`):
$\zeta(G_{4k}) = 4$ for $k \ge 1$. -/
theorem dominion_prismGraph_mod_zero {k : ℕ} (hk : 1 ≤ k) :
    dominion (prismGraph (4 * k)) = 4 := by
  rw [dominion_prismGraph_eq_card_isMinDomWord (by omega),
    Fintype.card_congr (minDomWordEquivModZero hk), Fintype.card_fin]

end ModZero

end Papers.arxiv_2601_03488
