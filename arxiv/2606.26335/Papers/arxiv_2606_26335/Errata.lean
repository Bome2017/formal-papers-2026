module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.Claim1

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Boundary Checks and Counterexamples for `arXiv:2606.26335`

Documents and formally proves counterexamples (under standard Lean axioms) for three repairable
discrepancies in Bahmanian and Johnsen-Yu, *Embedding Equitable Rectangles* (`arXiv:2606.26335`),
corresponding to `README.md#formalization-notes`:

1. **Swapped `r = n` / `s = n` in equitable rectangle lower bounds**
   (`arXiv_Embedding_Equitable_Rectangles.tex:121-122, 225-231, 605-611, 649-651`):
   under the literal `IsEquitableRhoLatinRectLiteral` definition (`r = n` guarding row lower
   bounds and `s = n` guarding column lower bounds), Corollaries 1.4 and 3.2 admit an
   explicit `3 × 4` counterexample (`n = 4, k = 5`, `literal_main1_counterexample`), and Corollary
   3.3 becomes vacuous for every `r < n` (`literal_cor_ndivrhoi_hall_vacuous`).
   Nevertheless, Theorem 1.3 holds verbatim under `IsEquitableRhoLatinRectLiteral`
   (`main2_literal`) because necessity does not use rectangle lower bounds and sufficiency requires
   only the upper bounds (`main2_sufficiency_of_upper`).
2. **Omitted `(n - r)` and `(n - s)` divisors in Lemma 2.1**
   (`arXiv_Embedding_Equitable_Rectangles.tex:378-379, 480-482`):
   an explicit `2 × 4` instance (`n = 5, k = 4`, `literal_claim1_counterexample`) satisfies every
   hypothesis of Lemma 2.1 while admitting no `3 × 5` multi-array satisfying the unnormalized
   literal condition `Claim1LiteralCond`.
3. **Boundary and unnormalized step in Lemma 2.2**
   (`arXiv_Embedding_Equitable_Rectangles.tex:488, 586`):
   the index range `1 ≤ v ≤ n - r` is empty when `r = n` (`claim2_literal_range_empty_of_eq`),
   requiring `min 1 (n - r) ≤ v`, and line 586 asserts unnormalized
   `|Q_ℓ^{r+v+1}| ≈ q^{r+v+1} ρ_ℓ/n` whose scalar form fails while the normalized bound holds
   (`claim2_step_unnormalized_false`, `claim2_step_normalized_holds`).
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section LocalArithmetic

private lemma floor_rat_div_four (m : ℕ) : ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
  simpa using floor_rat_div_eq_nat_div (m := m) (n := 4) (by decide)

private lemma ceil_rat_div_four (m : ℕ) : ⌈(m : ℚ) / 4⌉ = (((m + 4 - 1) / 4 : ℕ) : ℤ) := by
  simpa using ceil_rat_div_eq_nat_div (m := m) (n := 4) (by decide)

private lemma floor_rat_div_five (m : ℕ) : ⌊(m : ℚ) / 5⌋ = ((m / 5 : ℕ) : ℤ) := by
  simpa using floor_rat_div_eq_nat_div (m := m) (n := 5) (by decide)

private lemma ceil_rat_div_five (m : ℕ) : ⌈(m : ℚ) / 5⌉ = (((m + 5 - 1) / 5 : ℕ) : ℤ) := by
  simpa using ceil_rat_div_eq_nat_div (m := m) (n := 5) (by decide)

end LocalArithmetic

/-! ### 1. Discrepancy 1: Swapped `r = n` / `s = n` Lower-Bound Guards -/

section Main1LiteralDiscrepancy

/-- Counterexample symbol profile `ρ = (5, 3, 3, 3, 2)` (`n = 4, k = 5`) refuting the literal
Corollaries 1.4 and 3.2 under `IsEquitableRhoLatinRectLiteral`. -/
def errataMain1Rho : Fin 5 → ℕ := ![5, 3, 3, 3, 2]

lemma errataMain1Rho_def : errataMain1Rho = ![5, 3, 3, 3, 2] := (rfl)

@[simp]
lemma errataMain1Rho_apply (ℓ : Fin 5) : errataMain1Rho ℓ = ![5, 3, 3, 3, 2] ℓ := (rfl)

/-- `3 × 4` counterexample rectangle on `Fin 5` whose first row omits symbol `0` (`⌊5/4⌋ = 1`),
satisfying `IsEquitableRhoLatinRectLiteral` and all hypotheses of Corollaries 1.4 and 3.2, yet
admitting no `4 × 4` equitable `ρ`-Latin square extension. -/
def errataMain1Rect : Fin 3 → Fin 4 → Fin 5 :=
  ![![1, 2, 3, 4], ![0, 0, 1, 2], ![3, 1, 0, 0]]

lemma errataMain1Rect_def :
    errataMain1Rect = ![![1, 2, 3, 4], ![0, 0, 1, 2], ![3, 1, 0, 0]] := (rfl)

@[simp]
lemma errataMain1Rect_apply (i : Fin 3) (j : Fin 4) :
    errataMain1Rect i j = ![![1, 2, 3, 4], ![0, 0, 1, 2], ![3, 1, 0, 0]] i j := (rfl)

/-- Refutation of the literal Corollaries 1.4 and 3.2
(`arXiv_Embedding_Equitable_Rectangles.tex:121-122, 225-231, 605-611`) when the row and column
lower-bound guards `r = n` and `s = n` are taken literally as written. -/
theorem literal_main1_counterexample :
    IsStandingParams 3 4 4 5 errataMain1Rho ∧
    IsEquitableRhoLatinRectLiteral 4 errataMain1Rho errataMain1Rect ∧
    (∀ ℓ : Fin 5,
      FloorRing.ApproxEq
        (((errataMain1Rho ℓ - totalCount errataMain1Rect ℓ : ℕ) : ℚ) / ((4 - 3 : ℕ) : ℚ))
        ((errataMain1Rho ℓ : ℚ) / 4)) ∧
    (∀ J : Finset (Fin 4),
      ∑ ℓ : Fin 5,
          ((J.card : ℤ) * ⌈(errataMain1Rho ℓ : ℚ) / 4⌉ -
            min ((4 : ℤ) * ⌈(errataMain1Rho ℓ : ℚ) / 4⌉ - errataMain1Rho ℓ)
              (etaCol 4 errataMain1Rho errataMain1Rect J ℓ : ℤ)) ≤
        (4 : ℤ) * J.card) ∧
    ¬ ∃ N : Fin 4 → Fin 4 → Fin 5,
      ExtendsRect (by decide : 3 ≤ 4) le_rfl errataMain1Rect N ∧
        IsEquitableRhoLatinSquare 4 errataMain1Rho N := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isStandingParams_iff, isEquitableProfile_iff, errataMain1Rho_def]
    decide
  · rw [isEquitableRhoLatinRectLiteral_iff_nat (by decide : 0 < 4)]
    simp_rw [totalCount_eq_sum_rowCount, rowCount_eq_sum_ite, colCount_eq_sum_ite,
      errataMain1Rho_def, errataMain1Rect_def]
    decide
  · intro ℓ
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, approxEq_div_nat_iff (by decide : 0 < 4 - 3),
      floor_rat_div_eq_nat_div (by decide : 0 < 4),
      ceil_rat_div_eq_nat_div (by decide : 0 < 4)]
    simp_rw [totalCount_eq_sum_rowCount, rowCount_eq_sum_ite, errataMain1Rho_def,
      errataMain1Rect_def]
    revert ℓ
    decide
  · simp_rw [etaCol_def, ceil_rat_div_eq_nat_div (by decide : 0 < 4), ceil_rat_div_four,
      colCount_eq_sum_ite, errataMain1Rho_def, errataMain1Rect_def]
    decide
  · rintro ⟨N, hExt, hN⟩
    have hlo : ⌊(errataMain1Rho 0 : ℚ) / 4⌋ ≤ (rowCount N 0 0 : ℤ) :=
      hN.floor_le_rowCount 0 0
    have hfloor : ⌊(errataMain1Rho 0 : ℚ) / 4⌋ = 1 := by
      rw [floor_rat_div_four, errataMain1Rho_def]
      decide
    have hrow0 : rowCount N 0 0 = rowCount errataMain1Rect 0 0 := by
      rw [rowCount_eq_sum_ite, rowCount_eq_sum_ite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hExt0 : N (Fin.castLE (by decide : 3 ≤ 4) 0) (Fin.castLE le_rfl j) =
          errataMain1Rect 0 j := (extendsRect_iff.mp hExt) 0 j
      change N 0 j = errataMain1Rect 0 j at hExt0
      rw [hExt0]
    have hrc : rowCount errataMain1Rect 0 0 = 0 := by
      rw [rowCount_eq_sum_ite, errataMain1Rect_def]
      decide
    omega

/-- Under the literal `IsEquitableRhoLatinRectLiteral` definition, no `r × n` rectangle on `Fin n`
with `ρ = fun _ ↦ n` exists whenever `r < n`, making Corollary 3.3 vacuous. -/
theorem literal_cor_ndivrhoi_hall_vacuous {r n : ℕ} (hn : 0 < n) (hr : r < n) :
    ¬ ∃ M : Fin r → Fin n → Fin n,
      IsEquitableRhoLatinRectLiteral n (fun _ : Fin n ↦ n) M := by
  rintro ⟨M, hM⟩
  have hcol := (isEquitableRhoLatinRectLiteral_iff.mp hM).2.2.2.2.2.1 rfl ⟨0, hn⟩
  have hfloor : ⌊((n : ℚ) / n)⌋ = 1 := by
    rw [floor_rat_div_eq_nat_div hn, Nat.div_self hn]
    rfl
  have hle : ∀ ℓ : Fin n, 1 ≤ colCount M ⟨0, hn⟩ ℓ := fun ℓ ↦ by
    have h1 := hcol ℓ
    rw [hfloor] at h1
    omega
  have hsum : n ≤ r := by
    calc
      n = ∑ _ℓ : Fin n, 1 := by simp
      _ ≤ ∑ ℓ : Fin n, colCount M ⟨0, hn⟩ ℓ := Finset.sum_le_sum fun ℓ _ ↦ hle ℓ
      _ = r := sum_colCount_eq M ⟨0, hn⟩
  omega

/-- Theorem 1.3 holds verbatim even under `IsEquitableRhoLatinRectLiteral`, because necessity
requires no rectangle lower bounds (`main2_necessity`) and sufficiency uses only the row and column
upper bounds (`main2_sufficiency_of_upper`). -/
theorem main2_literal {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hM : IsEquitableRhoLatinRectLiteral n ρ M) :
    (∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le hsp.s_le M N ∧ IsEquitableRhoLatinSquare n ρ N) ↔
      ∃ a b : Fin k → ℕ, IsFeasibleSeq n ρ M a b ∧
        (∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
        (∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
        (∀ I : Finset (Fin r),
          ∑ ℓ : Fin k,
              ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
                min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤
            (n : ℤ) * I.card) ∧
        (∀ J : Finset (Fin s),
          ∑ ℓ : Fin k,
              ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
                min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤
            (n : ℤ) * J.card) := by
  refine ⟨fun ⟨N, hExt, hN⟩ ↦ main2_necessity hsp.r_le hsp.s_le hsp.profile hExt hN, ?_⟩
  rintro ⟨a, b, hFeas, hMainR, hMainC, hncondR, hncondC⟩
  have hM' := isEquitableRhoLatinRectLiteral_iff.mp hM
  exact main2_sufficiency_of_upper hsp hM'.2.1 hM'.2.2.1 hFeas hMainR hMainC hncondR hncondC

end Main1LiteralDiscrepancy

/-! ### 2. Discrepancy 2: Omitted Divisors in Lemma 2.1 -/

section Claim1LiteralDiscrepancy

/-- Counterexample symbol profile `ρ = (7, 7, 7, 4)` (`n = 5, k = 4`) refuting the unnormalized
literal conclusion `Claim1LiteralCond` of Lemma 2.1. -/
def errataClaim1Rho : Fin 4 → ℕ := ![7, 7, 7, 4]

lemma errataClaim1Rho_def : errataClaim1Rho = ![7, 7, 7, 4] := (rfl)

@[simp]
lemma errataClaim1Rho_apply (ℓ : Fin 4) : errataClaim1Rho ℓ = ![7, 7, 7, 4] ℓ := (rfl)

/-- `2 × 4` counterexample equitable `ρ`-Latin rectangle on `Fin 4` with `n = 5` satisfying all
hypotheses of Lemma 2.1 while admitting no multi-array satisfying `Claim1LiteralCond`. -/
def errataClaim1Rect : Fin 2 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 2], ![0, 0, 1, 2]]

lemma errataClaim1Rect_def :
    errataClaim1Rect = ![![0, 0, 1, 2], ![0, 0, 1, 2]] := (rfl)

@[simp]
lemma errataClaim1Rect_apply (i : Fin 2) (j : Fin 4) :
    errataClaim1Rect i j = ![![0, 0, 1, 2], ![0, 0, 1, 2]] i j := (rfl)

/-- First component `a = (0, 1, 2, 3)` of a feasible sequence for `errataClaim1Rect`. -/
def errataClaim1A : Fin 4 → ℕ := ![0, 1, 2, 3]

lemma errataClaim1A_def : errataClaim1A = ![0, 1, 2, 3] := (rfl)

@[simp]
lemma errataClaim1A_apply (ℓ : Fin 4) : errataClaim1A ℓ = ![0, 1, 2, 3] ℓ := (rfl)

/-- Second component `b = (0, 0, 1, 1)` of a feasible sequence for `errataClaim1Rect`. -/
def errataClaim1B : Fin 4 → ℕ := ![0, 0, 1, 1]

lemma errataClaim1B_def : errataClaim1B = ![0, 0, 1, 1] := (rfl)

@[simp]
lemma errataClaim1B_apply (ℓ : Fin 4) : errataClaim1B ℓ = ![0, 0, 1, 1] ℓ := (rfl)

/-- Refutation of the literal Lemma 2.1 conclusion `Claim1LiteralCond`
(`arXiv_Embedding_Equitable_Rectangles.tex:378-379, 480-482`): the `2 × 4` array
`errataClaim1Rect` (`n = 5, k = 4`) satisfies every hypothesis of Lemma 2.1, yet any
extending `3 × 5` multi-array `T` with total symbol counts `ρ` has at most `7 - 2 - 2 = 3`
copies of symbol `0` in row `2`, violating `⌊3 * (7 / 5)⌋ = 4`. -/
theorem literal_claim1_counterexample :
    IsStandingParams 2 4 5 4 errataClaim1Rho ∧
    IsEquitableRhoLatinRect 5 errataClaim1Rho errataClaim1Rect ∧
    IsFeasibleSeq 5 errataClaim1Rho errataClaim1Rect errataClaim1A errataClaim1B ∧
    (∀ ℓ : Fin 4, ((5 : ℤ) - 2) * ⌊(errataClaim1Rho ℓ : ℚ) / 5⌋ ≤
      (errataClaim1Rho ℓ : ℤ) - totalCount errataClaim1Rect ℓ) ∧
    (∀ ℓ : Fin 4, ((5 : ℤ) - 4) * ⌊(errataClaim1Rho ℓ : ℚ) / 5⌋ ≤
      (errataClaim1Rho ℓ : ℤ) - totalCount errataClaim1Rect ℓ) ∧
    (∀ I : Finset (Fin 2),
      ∑ ℓ : Fin 4, ((I.card : ℤ) * ⌈(errataClaim1Rho ℓ : ℚ) / 5⌉ -
        min (fSeq 2 5 errataClaim1Rho errataClaim1A ℓ)
          (etaRow 5 errataClaim1Rho errataClaim1Rect I ℓ : ℤ)) ≤ (5 : ℤ) * I.card) ∧
    (∀ J : Finset (Fin 4),
      ∑ ℓ : Fin 4, ((J.card : ℤ) * ⌈(errataClaim1Rho ℓ : ℚ) / 5⌉ -
        min (fSeq 4 5 errataClaim1Rho errataClaim1B ℓ)
          (etaCol 5 errataClaim1Rho errataClaim1Rect J ℓ : ℤ)) ≤ (5 : ℤ) * J.card) ∧
    ¬ ∃ T : Fin (min 5 (2 + 1)) → Fin (min 5 (4 + 1)) → Multiset (Fin 4),
      Claim1LiteralCond 5 (by decide : 2 ≤ 5) (by decide : 4 ≤ 5)
        errataClaim1Rho errataClaim1Rect T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStandingParams_iff, isEquitableProfile_iff, errataClaim1Rho_def]
    decide
  · rw [isEquitableRhoLatinRect_iff_nat (by decide : 0 < 5)]
    simp_rw [totalCount_eq_sum_rowCount, rowCount_eq_sum_ite, colCount_eq_sum_ite,
      errataClaim1Rho_def, errataClaim1Rect_def]
    decide
  · rw [isFeasibleSeq_iff]
    simp_rw [etaRow_def, etaCol_def, floor_rat_div_eq_nat_div (by decide : 0 < 5),
      ceil_rat_div_eq_nat_div (by decide : 0 < 5),
      totalCount_eq_sum_rowCount, rowCount_eq_sum_ite, colCount_eq_sum_ite,
      errataClaim1Rho_def, errataClaim1Rect_def, errataClaim1A_def, errataClaim1B_def]
    decide
  · intro ℓ
    simp_rw [floor_rat_div_five, totalCount_eq_sum_rowCount, rowCount_eq_sum_ite,
      errataClaim1Rho_def, errataClaim1Rect_def]
    revert ℓ
    decide
  · intro ℓ
    simp_rw [floor_rat_div_five, totalCount_eq_sum_rowCount, rowCount_eq_sum_ite,
      errataClaim1Rho_def, errataClaim1Rect_def]
    revert ℓ
    decide
  · simp_rw [fSeq_def, etaRow_def, floor_rat_div_eq_nat_div (by decide : 0 < 5),
      ceil_rat_div_eq_nat_div (by decide : 0 < 5), ceil_rat_div_five,
      rowCount_eq_sum_ite, errataClaim1Rho_def, errataClaim1Rect_def, errataClaim1A_def]
    decide
  · simp_rw [fSeq_def, etaCol_def, floor_rat_div_eq_nat_div (by decide : 0 < 5),
      ceil_rat_div_eq_nat_div (by decide : 0 < 5), ceil_rat_div_five,
      colCount_eq_sum_ite, errataClaim1Rho_def, errataClaim1Rect_def, errataClaim1B_def]
    decide
  · rintro ⟨T, hT⟩
    obtain ⟨hExt, hTot, _, _, _, _, _, hRow2, _⟩ := claim1LiteralCond_iff.mp hT
    have hExt_ij : ∀ (i : Fin 2) (j : Fin 4),
        T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i)
          (Fin.castLE (by decide : 4 ≤ min 5 (4 + 1)) j) = {errataClaim1Rect i j} :=
      multiExtendsRect_iff.mp hExt
    have hrow_ge_two : ∀ i : Fin 2,
        2 ≤ multiRowCount T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) 0 := by
      intro i
      let j₀ : Fin (min 5 (4 + 1)) := Fin.castLE (by decide : 4 ≤ min 5 (4 + 1)) 0
      let j₁ : Fin (min 5 (4 + 1)) := Fin.castLE (by decide : 4 ≤ min 5 (4 + 1)) 1
      have hne : j₀ ≠ j₁ := by decide
      have h0_eq : errataClaim1Rect i 0 = 0 := by
        rw [errataClaim1Rect_def]
        revert i
        decide
      have h1_eq : errataClaim1Rect i 1 = 0 := by
        rw [errataClaim1Rect_def]
        revert i
        decide
      have hj0 : T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j₀ = {0} :=
        (hExt_ij i 0).trans (congrArg (fun x ↦ ({x} : Multiset (Fin 4))) h0_eq)
      have hj1 : T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j₁ = {0} :=
        (hExt_ij i 1).trans (congrArg (fun x ↦ ({x} : Multiset (Fin 4))) h1_eq)
      rw [multiRowCount_def]
      calc
        2 = (T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j₀).count 0 +
              (T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j₁).count 0 := by
              rw [hj0, hj1]
              decide
        _ = ∑ j ∈ ({j₀, j₁} : Finset (Fin (min 5 (4 + 1)))),
              (T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j).count 0 := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ j : Fin (min 5 (4 + 1)),
              (T (Fin.castLE (by decide : 2 ≤ min 5 (2 + 1)) i) j).count 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h0 := hrow_ge_two 0
    have h1 := hrow_ge_two 1
    have htot0 : multiRowCount T ⟨0, by decide⟩ 0 + multiRowCount T ⟨1, by decide⟩ 0 +
        multiRowCount T ⟨2, by decide⟩ 0 = 7 := by
      have h := hTot 0
      rw [multiTotalCount_eq_sum_multiRowCount, errataClaim1Rho_apply] at h
      have hsum3 : ∑ i : Fin (min 5 (2 + 1)), multiRowCount T i 0 =
          multiRowCount T ⟨0, by decide⟩ 0 + multiRowCount T ⟨1, by decide⟩ 0 +
            multiRowCount T ⟨2, by decide⟩ 0 := by
        have huniv : (Finset.univ : Finset (Fin (min 5 (2 + 1)))) =
            {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, add_assoc]
      rw [hsum3] at h
      exact h
    have hpad : paddedMultiRowCount T 2 0 = multiRowCount T ⟨2, by decide⟩ 0 := by
      rw [paddedMultiRowCount_def]
      simp
    have hpad_le : paddedMultiRowCount T 2 0 ≤ 3 := by
      change 2 ≤ multiRowCount T ⟨0, by decide⟩ 0 at h0
      change 2 ≤ multiRowCount T ⟨1, by decide⟩ 0 at h1
      omega
    have happrox := hRow2 0
    have hq : (((5 - 2 : ℕ) : ℚ) * ((errataClaim1Rho 0 : ℚ) / ((5 : ℕ) : ℚ))) =
        ((21 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by
      rw [errataClaim1Rho_apply]
      norm_num
    rw [hq] at happrox
    have hiff : FloorRing.ApproxEq (paddedMultiRowCount T 2 0 : ℚ)
        (((21 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ↔
        ⌊((21 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)⌋ ≤ (paddedMultiRowCount T 2 0 : ℤ) ∧
          (paddedMultiRowCount T 2 0 : ℤ) ≤ ⌈((21 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)⌉ := by
      simpa using FloorRing.intCast_approxEq_iff (paddedMultiRowCount T 2 0 : ℤ)
        (((21 : ℕ) : ℚ) / ((5 : ℕ) : ℚ))
    rw [hiff, floor_rat_div_eq_nat_div (by decide : 0 < 5)] at happrox
    omega

end Claim1LiteralDiscrepancy

/-! ### 3. Discrepancy 3: Boundary and Unnormalized Step in Lemma 2.2 -/

section Claim2LiteralDiscrepancy

/-- When `r = n`, the literal interval `1 ≤ v ≤ n - r` (`v ∈ [n - r]` in line 488) is empty,
explaining why Lemma 2.2 requires `min 1 (n - r) ≤ v ≤ n - r`. -/
theorem claim2_literal_range_empty_of_eq {r n : ℕ} (h : r = n) :
    ¬ ∃ v : ℕ, 1 ≤ v ∧ v ≤ n - r := by
  rintro ⟨v, hv1, hv2⟩
  omega

/-- Scalar failure behind the unnormalized step in line 586 of Lemma 2.2: for
`|Q_ℓ^{r+v+1}| = 0`, `q^{r+v+1} = 2`, `ρ_ℓ = 4`, and `n = 5`, `0 ≈ 2 * (4 / 5)` fails because
`⌊8 / 5⌋ = 1 > 0`. -/
theorem claim2_step_unnormalized_false :
    ¬ FloorRing.ApproxEq (0 : ℚ) ((2 : ℚ) * ((4 : ℚ) / 5)) := by
  intro h
  have hlo := (FloorRing.approxEq_iff (0 : ℚ) ((2 : ℚ) * ((4 : ℚ) / 5))).mp h |>.1
  have hfl : ⌊(2 : ℚ) * ((4 : ℚ) / 5)⌋ = 1 := by
    rw [show (2 : ℚ) * ((4 : ℚ) / 5) = ((8 : ℕ) : ℚ) / 5 by norm_num, floor_rat_div_five 8]
    rfl
  rw [hfl] at hlo
  norm_num at hlo

/-- Contrast with `claim2_step_unnormalized_false`: after normalizing by `q^{r+v+1} = 2`,
`FloorRing.ApproxEq ((0 : ℚ) / 2) ((4 : ℚ) / 5)` holds (and matches `approxEq_split_rem`). -/
theorem claim2_step_normalized_holds :
    FloorRing.ApproxEq ((0 : ℚ) / 2) ((4 : ℚ) / 5) := by
  rw [zero_div, show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, FloorRing.intCast_approxEq_iff,
    show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num,
    show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    floor_rat_div_eq_nat_div (by decide : 0 < 5),
    ceil_rat_div_eq_nat_div (by decide : 0 < 5)]
  decide

end Claim2LiteralDiscrepancy

end Papers.arxiv_2606_26335
