module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Algorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shadow-Box Membership Criterion (`shadowscondition`)

Formalizes the closed-form shadow-box membership criterion in the affine Coxeter group `Ã₂` under
standard Lean axioms:

- Normal-form word bridge `coord_eq_wordProd_normalFormWord` for `(n, m)` with `n ≥ 1`, `m ≥ 0`,
  step relations `coord_add_one_zero` and `coord_add_one_second`, and non-right-descent lemmas.
- Channel counting function `kCount` and shadow-box predicate `inShadowBox`.
- Linear inequality characterizations `inShadowBoxLinearZero`, `inShadowBoxLinearPos`,
  `inShadowBox_zero_iff_linear`, and `inShadowBox_pos_iff_linear`.
- Inductive proof of `mem_Sh_coord_iff_inShadowBox` and Theorem 1.2 (`shadowscondition`).

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Theorem 1.2 (`99–103`),
  Section 6.2 Proposition `k(n, m, c)` (`1574–1605`), and Theorem `shadowscondition`
  (`1607–1620`).

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Normal-form coordinate bridge and right-multiplication descent steps -/

/-- For `n ≥ 1` and `m ≥ 0`, `coord n m` equals the group product of `normalFormWord 0 n m`. -/
theorem coord_eq_wordProd_normalFormWord {n m : ℤ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    coord n m = cs.wordProd (normalFormWord 0 n.toNat m.toNat) := by
  have hn0 : 0 ≤ n := by omega
  have hν : 0 < n.toNat := by omega
  have hc := coordEven_wordsToCoords_normalFormWord 0 hν m.toNat
  have hw := wordsToCoords_normalFormWord_zero hν m.toNat
  have hn_cast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
  have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  by_cases he : Even n
  · have heN : Even n.toNat := by rwa [← Int.even_natCast, hn_cast]
    simp only [heN, ↓reduceIte, hn_cast, hm_cast] at hw
    rw [hw] at hc
    rw [coord_of_even he, hc]
  · have ho : Odd n := Int.not_even_iff_odd.mp he
    have hoN : ¬Even n.toNat := by rwa [← Int.even_natCast, hn_cast]
    simp only [hoN, ↓reduceIte, hn_cast, hm_cast] at hw
    rw [hw] at hc
    rw [coord_of_odd ho, hc]

/-- Advancing the first coordinate from `(n, 0)` to `(n + 1, 0)` multiplies on the right by
`s (n : ZMod 3)` for `n ≥ 1`. -/
theorem coord_add_one_zero {n : ℤ} (hn : 1 ≤ n) :
    coord (n + 1) 0 = coord n 0 * s (n : ZMod 3) := by
  rw [coord_eq_wordProd_normalFormWord (by omega) le_rfl,
    coord_eq_wordProd_normalFormWord hn le_rfl]
  have hn1 : (n + 1).toNat = n.toNat + 1 := by omega
  have h0 : (0 : ℤ).toNat = 0 := by decide
  rw [hn1, h0, normalFormWord_def, normalFormWord_def]
  simp only [deltaWord_zero, List.append_nil]
  rw [gammaWord_succ_right, cs.wordProd_append, cs.wordProd_singleton, ← s_def]
  congr 2
  rw [zero_add, ← Int.cast_natCast (R := ZMod 3), Int.toNat_of_nonneg (by omega)]

/-- For `n ≥ 1`, `s (n : ZMod 3)` is not a right descent of `coord n 0`. -/
theorem not_isRightDescent_coord_zero {n : ℤ} (hn : 1 ≤ n) :
    ¬cs.IsRightDescent (coord n 0) (n : ZMod 3) := by
  rw [cs.not_isRightDescent_iff, ← s_def, ← coord_add_one_zero hn,
    coord_eq_wordProd_normalFormWord hn le_rfl,
    coord_eq_wordProd_normalFormWord (by omega) le_rfl,
    (isReduced_normalFormWord 0 (n + 1).toNat (0 : ℤ).toNat).eq,
    (isReduced_normalFormWord 0 n.toNat (0 : ℤ).toNat).eq]
  simp only [length_normalFormWord]
  omega

/-- Advancing the second coordinate from `(n, m)` to `(n, m + 1)` multiplies on the right by
`s ((n + 1 - m : ℤ) : ZMod 3)` for `n ≥ 1` and `m ≥ 0`. -/
theorem coord_add_one_second {n m : ℤ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    coord n (m + 1) = coord n m * s ((n + 1 - m : ℤ) : ZMod 3) := by
  rw [coord_eq_wordProd_normalFormWord hn (by omega), coord_eq_wordProd_normalFormWord hn hm]
  have hm1 : (m + 1).toNat = m.toNat + 1 := by omega
  rw [hm1, normalFormWord_def, normalFormWord_def, deltaWord_succ_right, ← List.append_assoc,
    cs.wordProd_append, cs.wordProd_singleton, ← s_def]
  congr 2
  rw [zero_add, ← Int.cast_natCast (R := ZMod 3) n.toNat, Int.toNat_of_nonneg (by omega),
    ← Int.cast_natCast (R := ZMod 3) m.toNat, Int.toNat_of_nonneg hm]
  push_cast
  ring

/-- For `n ≥ 1` and `m ≥ 0`, `s ((n + 1 - m : ℤ) : ZMod 3)` is not a right descent of
`coord n m`. -/
theorem not_isRightDescent_coord_pos {n m : ℤ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    ¬cs.IsRightDescent (coord n m) ((n + 1 - m : ℤ) : ZMod 3) := by
  rw [cs.not_isRightDescent_iff, ← s_def, ← coord_add_one_second hn hm,
    coord_eq_wordProd_normalFormWord hn hm,
    coord_eq_wordProd_normalFormWord hn (by omega),
    (isReduced_normalFormWord 0 n.toNat (m + 1).toNat).eq,
    (isReduced_normalFormWord 0 n.toNat m.toNat).eq]
  simp only [length_normalFormWord]
  omega

/-! ### Channel counting function and shadow-box predicates -/

/-- Number of elements of `Sh (coord n m)` lying in the `(α + β)`-channel containing
`coordEven 0 c`. -/
def kCount (n m c : ℤ) : ℤ :=
  if m = 0 then
    if 4 - 2 * n ≤ 2 * c ∧ 2 * c ≤ n - epsParity n then
      2 * ((n + c + 1 + epsParity n) / 3)
    else 0
  else if 4 - 2 * n - m + epsParity m ≤ 2 * c ∧
      2 * c ≤ n - m - 2 * epsParity n + 3 * epsParity m - epsParity n * epsParity m then
    2 * ((2 * n + 4 * m + 2 * c - 2 + 6 * epsParity n) / 6)
  else if n - m + 2 - 3 * epsParity n + 3 * epsParity m ≤ 2 * c ∧
      2 * c ≤ n + 2 * m - 3 * epsParity n then
    2 * ((4 * n + 2 * m - 2 * c + 2 - 2 * epsParity m) / 6)
  else 0

/-- Unfolding lemma for `kCount`. -/
theorem kCount_def (n m c : ℤ) : kCount n m c =
    if m = 0 then
      if 4 - 2 * n ≤ 2 * c ∧ 2 * c ≤ n - epsParity n then
        2 * ((n + c + 1 + epsParity n) / 3)
      else 0
    else if 4 - 2 * n - m + epsParity m ≤ 2 * c ∧
        2 * c ≤ n - m - 2 * epsParity n + 3 * epsParity m - epsParity n * epsParity m then
      2 * ((2 * n + 4 * m + 2 * c - 2 + 6 * epsParity n) / 6)
    else if n - m + 2 - 3 * epsParity n + 3 * epsParity m ≤ 2 * c ∧
        2 * c ≤ n + 2 * m - 3 * epsParity n then
      2 * ((4 * n + 2 * m - 2 * c + 2 - 2 * epsParity m) / 6)
    else 0 := by rfl

/-- Every value of `kCount` is even. -/
theorem even_kCount (n m c : ℤ) : Even (kCount n m c) := by
  rw [kCount_def]
  split_ifs <;> simp

/-- The shadow-box membership predicate for even coordinates `(i, j)` relative to `(n, m)`. -/
def inShadowBox (n m i j : ℤ) : Prop :=
  2 - kCount n m ((i + 2 * j) / 2) ≤ i ∧ i ≤ kCount n m ((i + 2 * j) / 2)

/-- Equivalence unfolding `inShadowBox`. -/
theorem inShadowBox_def (n m i j : ℤ) :
    inShadowBox n m i j ↔
      2 - kCount n m ((i + 2 * j) / 2) ≤ i ∧ i ≤ kCount n m ((i + 2 * j) / 2) :=
  Iff.rfl

/-- Linear inequality characterization of the shadow box for `m = 0`. -/
def inShadowBoxLinearZero (n i j : ℤ) : Prop :=
  4 - 2 * n ≤ i + 2 * j ∧ i + 2 * j ≤ n - epsParity n ∧
    i - j ≤ n + 1 + epsParity n ∧ 2 - n - epsParity n ≤ 2 * i + j

/-- Equivalence unfolding `inShadowBoxLinearZero`. -/
theorem inShadowBoxLinearZero_def (n i j : ℤ) :
    inShadowBoxLinearZero n i j ↔
      4 - 2 * n ≤ i + 2 * j ∧ i + 2 * j ≤ n - epsParity n ∧
        i - j ≤ n + 1 + epsParity n ∧ 2 - n - epsParity n ≤ 2 * i + j :=
  Iff.rfl

/-- Linear inequality characterization of the shadow box for `m ≥ 1`. -/
def inShadowBoxLinearPos (n m i j : ℤ) : Prop :=
  4 - 2 * n - m + epsParity m ≤ i + 2 * j ∧ i + 2 * j ≤ n + 2 * m - 3 * epsParity n ∧
    4 - n - 2 * m - 3 * epsParity n ≤ 2 * i + j ∧ 2 * i + j ≤ 2 * n + m + 1 - epsParity m ∧
    2 - 2 * n - m + epsParity m ≤ i - j ∧ i - j ≤ n + 2 * m - 1 + 3 * epsParity n

/-- Equivalence unfolding `inShadowBoxLinearPos`. -/
theorem inShadowBoxLinearPos_def (n m i j : ℤ) :
    inShadowBoxLinearPos n m i j ↔
      4 - 2 * n - m + epsParity m ≤ i + 2 * j ∧ i + 2 * j ≤ n + 2 * m - 3 * epsParity n ∧
        4 - n - 2 * m - 3 * epsParity n ≤ 2 * i + j ∧ 2 * i + j ≤ 2 * n + m + 1 - epsParity m ∧
        2 - 2 * n - m + epsParity m ≤ i - j ∧ i - j ≤ n + 2 * m - 1 + 3 * epsParity n :=
  Iff.rfl

/-! ### Equivalence of `inShadowBox` with linear inequalities -/

private theorem two_mul_ediv_le_iff {ki d X : ℤ} (hd : 0 < d) :
    2 - 2 * (X / d) ≤ 2 * ki ∧ 2 * ki ≤ 2 * (X / d) ↔ d * (1 - ki) ≤ X ∧ d * ki ≤ X := by
  have h1 : 2 - 2 * (X / d) ≤ 2 * ki ↔ 1 - ki ≤ X / d := by omega
  have h2 : 2 * ki ≤ 2 * (X / d) ↔ ki ≤ X / d := by omega
  rw [h1, h2, Int.le_ediv_iff_mul_le hd, Int.le_ediv_iff_mul_le hd]
  exact and_congr (by rw [mul_comm]) (by rw [mul_comm])

private theorem parity_decomp (x : ℤ) :
    (∃ k : ℤ, x = 2 * k ∧ epsParity x = 0) ∨ (∃ k : ℤ, x = 2 * k + 1 ∧ epsParity x = 1) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    exact ⟨k, by ring, by rw [show k + k = 2 * k by ring, epsParity_two_mul]⟩
  · right
    exact ⟨k, rfl, epsParity_two_mul_add_one k⟩

/-- For `n ≥ 2` and even `i`, `inShadowBox n 0 i j` holds iff `inShadowBoxLinearZero n i j`. -/
theorem inShadowBox_zero_iff_linear {n i j : ℤ} (_hn : 2 ≤ n) (hi : Even i) :
    inShadowBox n 0 i j ↔ inShadowBoxLinearZero n i j := by
  obtain ⟨ki, rfl⟩ := hi
  have hi2 : ki + ki = 2 * ki := by ring
  have hc : (2 * ki + 2 * j) / 2 = ki + j := by omega
  rw [inShadowBox_def, inShadowBoxLinearZero_def, hi2, kCount_def, hc]
  simp only [↓reduceIte]
  split_ifs with h
  · rw [two_mul_ediv_le_iff (by decide : (0 : ℤ) < 3)]
    omega
  · constructor
    · intro h0
      exfalso
      omega
    · intro hl
      exfalso
      omega

private theorem inShadowBox_pos_iff_linear_aux {n m ki j : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {qn : ℤ} (hen : (n = 2 * qn ∧ epsParity n = 0) ∨ (n = 2 * qn + 1 ∧ epsParity n = 1))
    {qm : ℤ} (hem : (m = 2 * qm ∧ epsParity m = 0) ∨ (m = 2 * qm + 1 ∧ epsParity m = 1)) :
    inShadowBox n m (2 * ki) j ↔ inShadowBoxLinearPos n m (2 * ki) j := by
  have hc : (2 * ki + 2 * j) / 2 = ki + j := by omega
  rw [inShadowBox_def, inShadowBoxLinearPos_def, kCount_def, hc]
  simp only [show m ≠ 0 by omega, ↓reduceIte]
  split_ifs with hA hB
  · rw [two_mul_ediv_le_iff (by decide : (0 : ℤ) < 6)]
    rcases hen with ⟨rfl, hen'⟩ | ⟨rfl, hen'⟩ <;> rcases hem with ⟨rfl, hem'⟩ | ⟨rfl, hem'⟩ <;>
      simp only [hen', hem'] at hA ⊢ <;> omega
  · rw [two_mul_ediv_le_iff (by decide : (0 : ℤ) < 6)]
    rcases hen with ⟨rfl, hen'⟩ | ⟨rfl, hen'⟩ <;> rcases hem with ⟨rfl, hem'⟩ | ⟨rfl, hem'⟩ <;>
      simp only [hen', hem'] at hA hB ⊢ <;> omega
  · rcases hen with ⟨rfl, hen'⟩ | ⟨rfl, hen'⟩ <;> rcases hem with ⟨rfl, hem'⟩ | ⟨rfl, hem'⟩ <;>
      simp only [hen', hem'] at hA hB ⊢ <;> exact ⟨fun h0 ↦ by omega, fun hl ↦ by omega⟩

/-- For `n ≥ 2`, `m ≥ 1`, and even `i`, `inShadowBox n m i j` holds iff
`inShadowBoxLinearPos n m i j`. -/
theorem inShadowBox_pos_iff_linear {n m i j : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hi : Even i) :
    inShadowBox n m i j ↔ inShadowBoxLinearPos n m i j := by
  obtain ⟨ki, rfl⟩ := hi
  rw [show ki + ki = 2 * ki by ring]
  rcases parity_decomp n with ⟨qn, hqn, hen⟩ | ⟨qn, hqn, hen⟩ <;>
    rcases parity_decomp m with ⟨qm, hqm, hem⟩ | ⟨qm, hqm, hem⟩
  · exact inShadowBox_pos_iff_linear_aux hn hm (Or.inl ⟨hqn, hen⟩) (Or.inl ⟨hqm, hem⟩)
  · exact inShadowBox_pos_iff_linear_aux hn hm (Or.inl ⟨hqn, hen⟩) (Or.inr ⟨hqm, hem⟩)
  · exact inShadowBox_pos_iff_linear_aux hn hm (Or.inr ⟨hqn, hen⟩) (Or.inl ⟨hqm, hem⟩)
  · exact inShadowBox_pos_iff_linear_aux hn hm (Or.inr ⟨hqn, hen⟩) (Or.inr ⟨hqm, hem⟩)

/-! ### Base case `n = 2, m = 0` and inductive shadow-box recurrences -/

/-- Exact enumeration of even coordinates satisfying `inShadowBoxLinearZero 2 i j`. -/
theorem inShadowBoxLinearZero_two {i j : ℤ} (hi : Even i) :
    inShadowBoxLinearZero 2 i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = -1) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  obtain ⟨ki, rfl⟩ := hi
  rw [inShadowBoxLinearZero_def, show epsParity 2 = 0 by exact epsParity_two_mul 1]
  omega

private theorem mem_Sh_mul_simple_coordEven_iff {w : W} {k : ZMod 3}
    (hdesc : ¬cs.IsRightDescent w k) {i j : ℤ} (hi : Even i) :
    coordEven i j ∈ Sh (w * s k) ↔
      coordEven i j ∈ Sh w ∨
        coordEven (coordStepEven i j k).1 (coordStepEven i j k).2 ∈ Sh w := by
  rw [Sh_mul_simple hdesc, Set.mem_union, Set.mem_image]
  constructor
  · rintro (h | ⟨y, hy, hyx⟩)
    · exact Or.inl h
    · right
      rw [← coordEven_mul_s hi j k, ← hyx, mul_s_cancel_right]
      exact hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨coordEven (coordStepEven i j k).1 (coordStepEven i j k).2, h,
        by rw [← coordEven_mul_s hi j k, mul_s_cancel_right]⟩

private theorem zmod6_ne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧
    (4 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 1 ∧
    (4 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 2 ∧
    (5 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by decide

private theorem zmod3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide

private def stepAt (r6 : Fin 6) (r3 : Fin 3) (i j : ℤ) : ℤ × ℤ :=
  match r6, r3 with
  | 0, 0 => (i + 2, j - 1)
  | 0, 1 => (i, j + 1)
  | 0, 2 => (i, j - 1)
  | 1, 0 => (i, j + 1)
  | 1, 1 => (i, j - 1)
  | 1, 2 => (i - 2, j + 1)
  | 2, 0 => (i, j - 1)
  | 2, 1 => (i + 2, j - 1)
  | 2, 2 => (i, j + 1)
  | 3, 0 => (i - 2, j + 1)
  | 3, 1 => (i, j + 1)
  | 3, 2 => (i, j - 1)
  | 4, 0 => (i, j + 1)
  | 4, 1 => (i, j - 1)
  | 4, 2 => (i + 2, j - 1)
  | 5, 0 => (i, j - 1)
  | 5, 1 => (i - 2, j + 1)
  | 5, 2 => (i, j + 1)

private theorem coordStepEven_eq_stepAt_of {i j a : ℤ} {r6 : Fin 6} {r3 : Fin 3}
    (hr6 : (j + 2 * i) % 6 = r6.val) (hr3 : a % 3 = r3.val) :
    coordStepEven i j (a : ZMod 3) = stepAt r6 r3 i j := by
  have hj6 : ((j + 2 * i : ℤ) : ZMod 6) = (r6.val : ZMod 6) := by
    rw [show j + 2 * i = 6 * ((j + 2 * i) / 6) + r6.val by omega]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul, zero_add]
  have ha3 : (a : ZMod 3) = (r3.val : ZMod 3) := by
    rw [show a = 3 * (a / 3) + r3.val by omega]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
  rw [coordStepEven_def]
  dsimp only
  rw [hj6, ha3]
  fin_cases r6 <;> fin_cases r3 <;> simp [stepAt, zmod6_ne, zmod3_ne]

private theorem stepAt_eq_formula (r6 : Fin 6) (r3 : Fin 3) (i j : ℤ) :
    stepAt r6 r3 i j =
      if ((r6.val : ℤ) + r3.val) % 3 = 0 then
        if (r6.val : ℤ) % 2 = 0 then (i + 2, j - 1) else (i - 2, j + 1)
      else if ((r6.val : ℤ) + r3.val) % 3 = 1 then (i, j + 1)
      else (i, j - 1) := by
  fin_cases r6 <;> fin_cases r3 <;> simp [stepAt]

private theorem coordStepEven_eq_of_mod (i j a : ℤ) :
    coordStepEven i j (a : ZMod 3) =
      if (j + 2 * i + a) % 3 = 0 then
        if (j + 2 * i) % 2 = 0 then (i + 2, j - 1) else (i - 2, j + 1)
      else if (j + 2 * i + a) % 3 = 1 then (i, j + 1)
      else (i, j - 1) := by
  let r6 : Fin 6 := ⟨((j + 2 * i) % 6).toNat, by
    have := Int.emod_nonneg (j + 2 * i) (by decide : (6 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (j + 2 * i) (by decide : (0 : ℤ) < 6)
    omega⟩
  let r3 : Fin 3 := ⟨(a % 3).toNat, by
    have := Int.emod_nonneg a (by decide : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 3)
    omega⟩
  have hr6 : (j + 2 * i) % 6 = r6.val := by
    have := Int.emod_nonneg (j + 2 * i) (by decide : (6 : ℤ) ≠ 0)
    dsimp only [r6]; omega
  have hr3 : a % 3 = r3.val := by
    have := Int.emod_nonneg a (by decide : (3 : ℤ) ≠ 0)
    dsimp only [r3]; omega
  rw [coordStepEven_eq_stepAt_of hr6 hr3, stepAt_eq_formula]
  have hmod3 : (j + 2 * i + a) % 3 = (r6.val + r3.val : ℤ) % 3 := by omega
  have hmod2 : (j + 2 * i) % 2 = (r6.val : ℤ) % 2 := by omega
  rw [hmod3, hmod2]

private theorem mem_Sh_coord_two_zero_iff {i j : ℤ} (hi : Even i) :
    coordEven i j ∈ Sh (coord 2 0) ↔ inShadowBoxLinearZero 2 i j := by
  have hc1 : coord 1 0 = s 0 := by
    rw [coord_eq_wordProd_normalFormWord le_rfl le_rfl]
    simp [normalFormWord_def, gammaWord_succ, gammaWord_zero, deltaWord_zero, cs.wordProd_cons,
      cs.wordProd_nil, ← s_def]
  have hc2 : coord 2 0 = coord 1 0 * s 1 := by
    simpa using coord_add_one_zero (n := 1) le_rfl
  have hdesc1 : ¬cs.IsRightDescent (coord 1 0) 1 := by
    simpa using not_isRightDescent_coord_zero (n := 1) le_rfl
  have hsh1 : Sh (coord 1 0) = {1, s 0} := by
    rw [hc1, Sh_def, s_def, cs.trivialShadow_simple]
  have hce0 : coordEven 0 0 = 1 := coordEven_zero_zero
  have hce1 : coordEven 2 (-1) = s 0 := by
    have h := coordEven_mul_s (by decide : Even (0 : ℤ)) 0 0
    rw [coordEven_zero_zero, one_mul, show (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) by decide,
      coordStepEven_eq_stepAt_of (r6 := 0) (r3 := 0) (by decide) (by decide)] at h
    exact h.symm
  have hce2 : coordEven 0 1 = s 1 := by
    have h := coordEven_mul_s (by decide : Even (0 : ℤ)) 0 1
    rw [coordEven_zero_zero, one_mul, show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by decide,
      coordStepEven_eq_stepAt_of (r6 := 0) (r3 := 1) (by decide) (by decide)] at h
    exact h.symm
  have hce3 : coordEven 2 0 = s 0 * s 1 := by
    have h := coordEven_mul_s (by decide : Even (2 : ℤ)) (-1) 1
    rw [hce1, show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by decide,
      coordStepEven_eq_stepAt_of (r6 := 3) (r3 := 1) (by decide) (by decide)] at h
    exact h.symm
  rw [hc2, Sh_mul_simple hdesc1, hsh1, Set.mem_union, Set.mem_image]
  have hinj (a b : ℤ) (ha : Even a) : coordEven i j = coordEven a b ↔ i = a ∧ j = b :=
    ⟨fun h ↦ Prod.ext_iff.mp (coordEven_injOn hi ha h), fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hset :
      (coordEven i j ∈ ({1, s 0} : Set W) ∨
        ∃ y ∈ ({1, s 0} : Set W), y * s 1 = coordEven i j) ↔
      (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = -1) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      one_mul]
    rw [show (s 1 = coordEven i j) ↔ (coordEven i j = s 1) from eq_comm,
      show (s 0 * s 1 = coordEven i j) ↔ (coordEven i j = s 0 * s 1) from eq_comm,
      ← hce0, ← hce3, ← hce1, ← hce2, hinj 0 0 (by decide), hinj 2 (-1) (by decide),
      hinj 0 1 (by decide), hinj 2 0 (by decide)]
    tauto
  exact hset.trans (inShadowBoxLinearZero_two hi).symm

private theorem inShadowBoxLinearZero_succ_step_or (i' j' n i j en0 en1 : ℤ)
    (hen0 : epsParity n = en0) (_hen1 : epsParity (n + 1) = en1)
    (h1 : inShadowBoxLinearZero (n + 1) i j → ¬(4 - 2 * n ≤ i + 2 * j) →
      inShadowBoxLinearZero n i' j')
    (h2 : inShadowBoxLinearZero (n + 1) i j → ¬(i + 2 * j ≤ n - en0) →
      inShadowBoxLinearZero n i' j')
    (h3 : inShadowBoxLinearZero (n + 1) i j → ¬(i - j ≤ n + 1 + en0) →
      inShadowBoxLinearZero n i' j')
    (h4 : inShadowBoxLinearZero (n + 1) i j → ¬(2 - n - en0 ≤ 2 * i + j) →
      inShadowBoxLinearZero n i' j')
    (hl : inShadowBoxLinearZero (n + 1) i j) :
    inShadowBoxLinearZero n i j ∨ inShadowBoxLinearZero n i' j' := by
  rw [inShadowBoxLinearZero_def, hen0]
  by_cases ha : 4 - 2 * n ≤ i + 2 * j
  · by_cases hb : i + 2 * j ≤ n - en0
    · by_cases hc : i - j ≤ n + 1 + en0
      · by_cases hd : 2 - n - en0 ≤ 2 * i + j
        · exact Or.inl ⟨ha, hb, hc, hd⟩
        · exact Or.inr (h4 hl hd)
      · exact Or.inr (h3 hl hc)
    · exact Or.inr (h2 hl hb)
  · exact Or.inr (h1 hl ha)

private theorem inShadowBoxLinearZero_succ {n i j : ℤ} (hn : 2 ≤ n) (hi : Even i) :
    inShadowBoxLinearZero (n + 1) i j ↔
      inShadowBoxLinearZero n i j ∨
        inShadowBoxLinearZero n (coordStepEven i j (n : ZMod 3)).1
          (coordStepEven i j (n : ZMod 3)).2 := by
  obtain ⟨ki, rfl⟩ := hi
  have hi2 : ki + ki = 2 * ki := by ring
  rw [hi2, coordStepEven_eq_of_mod]
  rcases parity_decomp n with ⟨qn, rfl, he0⟩ | ⟨qn, rfl, he0⟩
  · have he1 : epsParity (2 * qn + 1) = 1 := epsParity_two_mul_add_one qn
    split_ifs with h1 h2 h3
    all_goals
      constructor
      · intro hl
        refine inShadowBoxLinearZero_succ_step_or _ _ (2 * qn) (2 * ki) j 0 1 he0 he1
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩) hl
      · rw [inShadowBoxLinearZero_def, inShadowBoxLinearZero_def, inShadowBoxLinearZero_def,
          he0, he1]
        rintro (h | h) <;> refine ⟨by omega, by omega, by omega, by omega⟩
  · have he1 : epsParity (2 * qn + 1 + 1) = 0 := by
      rw [show 2 * qn + 1 + 1 = 2 * (qn + 1) by ring, epsParity_two_mul]
    split_ifs with h1 h2 h3
    all_goals
      constructor
      · intro hl
        refine inShadowBoxLinearZero_succ_step_or _ _ (2 * qn + 1) (2 * ki) j 1 0 he0 he1
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearZero_def, he1] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩) hl
      · rw [inShadowBoxLinearZero_def, inShadowBoxLinearZero_def, inShadowBoxLinearZero_def,
          he0, he1]
        rintro (h | h) <;> refine ⟨by omega, by omega, by omega, by omega⟩

private theorem inShadowBoxLinearPos_one_step_or (i' j' n i j en : ℤ)
    (hen : epsParity n = en)
    (h1 : inShadowBoxLinearPos n 1 i j → ¬(4 - 2 * n ≤ i + 2 * j) →
      inShadowBoxLinearZero n i' j')
    (h2 : inShadowBoxLinearPos n 1 i j → ¬(i + 2 * j ≤ n - en) →
      inShadowBoxLinearZero n i' j')
    (h3 : inShadowBoxLinearPos n 1 i j → ¬(i - j ≤ n + 1 + en) →
      inShadowBoxLinearZero n i' j')
    (h4 : inShadowBoxLinearPos n 1 i j → ¬(2 - n - en ≤ 2 * i + j) →
      inShadowBoxLinearZero n i' j')
    (hl : inShadowBoxLinearPos n 1 i j) :
    inShadowBoxLinearZero n i j ∨ inShadowBoxLinearZero n i' j' := by
  rw [inShadowBoxLinearZero_def, hen]
  by_cases ha : 4 - 2 * n ≤ i + 2 * j
  · by_cases hb : i + 2 * j ≤ n - en
    · by_cases hc : i - j ≤ n + 1 + en
      · by_cases hd : 2 - n - en ≤ 2 * i + j
        · exact Or.inl ⟨ha, hb, hc, hd⟩
        · exact Or.inr (h4 hl hd)
      · exact Or.inr (h3 hl hc)
    · exact Or.inr (h2 hl hb)
  · exact Or.inr (h1 hl ha)

private theorem inShadowBoxLinearPos_one_iff {n i j : ℤ} (hn : 2 ≤ n) (hi : Even i) :
    inShadowBoxLinearPos n 1 i j ↔
      inShadowBoxLinearZero n i j ∨
        inShadowBoxLinearZero n (coordStepEven i j ((n + 1 : ℤ) : ZMod 3)).1
          (coordStepEven i j ((n + 1 : ℤ) : ZMod 3)).2 := by
  obtain ⟨ki, rfl⟩ := hi
  have hi2 : ki + ki = 2 * ki := by ring
  rw [hi2, coordStepEven_eq_of_mod]
  rcases parity_decomp n with ⟨qn, rfl, he0⟩ | ⟨qn, rfl, he0⟩
  · split_ifs with h1 h2 h3
    all_goals
      constructor
      · intro hl
        refine inShadowBoxLinearPos_one_step_or _ _ (2 * qn) (2 * ki) j 0 he0
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩) hl
      · rw [inShadowBoxLinearPos_def, inShadowBoxLinearZero_def, inShadowBoxLinearZero_def,
          epsParity_one, he0]
        rintro (h | h) <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · split_ifs with h1 h2 h3
    all_goals
      constructor
      · intro hl
        refine inShadowBoxLinearPos_one_step_or _ _ (2 * qn + 1) (2 * ki) j 1 he0
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩)
          (fun h _ ↦ by
            rw [inShadowBoxLinearPos_def, epsParity_one, he0] at h
            rw [inShadowBoxLinearZero_def, he0]
            refine ⟨by omega, by omega, by omega, by omega⟩) hl
      · rw [inShadowBoxLinearPos_def, inShadowBoxLinearZero_def, inShadowBoxLinearZero_def,
          epsParity_one, he0]
        rintro (h | h) <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem inShadowBoxLinearPos_succ_step_or (i' j' n m i j : ℤ)
    (en em : ℤ) (hen : epsParity n = en) (hem : epsParity m = em)
    (h1 : inShadowBoxLinearPos n (m + 1) i j → ¬(4 - 2 * n - m + em ≤ i + 2 * j) →
      inShadowBoxLinearPos n m i' j')
    (h2 : inShadowBoxLinearPos n (m + 1) i j → ¬(i + 2 * j ≤ n + 2 * m - 3 * en) →
      inShadowBoxLinearPos n m i' j')
    (h3 : inShadowBoxLinearPos n (m + 1) i j → ¬(4 - n - 2 * m - 3 * en ≤ 2 * i + j) →
      inShadowBoxLinearPos n m i' j')
    (h4 : inShadowBoxLinearPos n (m + 1) i j → ¬(2 * i + j ≤ 2 * n + m + 1 - em) →
      inShadowBoxLinearPos n m i' j')
    (h5 : inShadowBoxLinearPos n (m + 1) i j → ¬(2 - 2 * n - m + em ≤ i - j) →
      inShadowBoxLinearPos n m i' j')
    (h6 : inShadowBoxLinearPos n (m + 1) i j → ¬(i - j ≤ n + 2 * m - 1 + 3 * en) →
      inShadowBoxLinearPos n m i' j')
    (hl : inShadowBoxLinearPos n (m + 1) i j) :
    inShadowBoxLinearPos n m i j ∨ inShadowBoxLinearPos n m i' j' := by
  rw [inShadowBoxLinearPos_def, hen, hem]
  by_cases ha : 4 - 2 * n - m + em ≤ i + 2 * j
  · by_cases hb : i + 2 * j ≤ n + 2 * m - 3 * en
    · by_cases hc : 4 - n - 2 * m - 3 * en ≤ 2 * i + j
      · by_cases hd : 2 * i + j ≤ 2 * n + m + 1 - em
        · by_cases he : 2 - 2 * n - m + em ≤ i - j
          · by_cases hf : i - j ≤ n + 2 * m - 1 + 3 * en
            · exact Or.inl ⟨ha, hb, hc, hd, he, hf⟩
            · exact Or.inr (h6 hl hf)
          · exact Or.inr (h5 hl he)
        · exact Or.inr (h4 hl hd)
      · exact Or.inr (h3 hl hc)
    · exact Or.inr (h2 hl hb)
  · exact Or.inr (h1 hl ha)

private theorem step_pos_case {n m ki j en em em1 : ℤ}
    (_hen : epsParity n = en) (_hem : epsParity m = em) (_hem1 : epsParity (m + 1) = em1)
    (h1 : (j + 2 * (2 * ki) + (n + 1 - m)) % 3 = 0 → (j + 2 * (2 * ki)) % 2 = 0 →
      (inShadowBoxLinearPos n (m + 1) (2 * ki) j ↔
        inShadowBoxLinearPos n m (2 * ki) j ∨ inShadowBoxLinearPos n m (2 * ki + 2) (j - 1)))
    (h2 : (j + 2 * (2 * ki) + (n + 1 - m)) % 3 = 0 → (j + 2 * (2 * ki)) % 2 ≠ 0 →
      (inShadowBoxLinearPos n (m + 1) (2 * ki) j ↔
        inShadowBoxLinearPos n m (2 * ki) j ∨ inShadowBoxLinearPos n m (2 * ki - 2) (j + 1)))
    (h3 : (j + 2 * (2 * ki) + (n + 1 - m)) % 3 = 1 →
      (inShadowBoxLinearPos n (m + 1) (2 * ki) j ↔
        inShadowBoxLinearPos n m (2 * ki) j ∨ inShadowBoxLinearPos n m (2 * ki) (j + 1)))
    (h4 : (j + 2 * (2 * ki) + (n + 1 - m)) % 3 ≠ 0 →
      (j + 2 * (2 * ki) + (n + 1 - m)) % 3 ≠ 1 →
      (inShadowBoxLinearPos n (m + 1) (2 * ki) j ↔
        inShadowBoxLinearPos n m (2 * ki) j ∨ inShadowBoxLinearPos n m (2 * ki) (j - 1))) :
    inShadowBoxLinearPos n (m + 1) (2 * ki) j ↔
      inShadowBoxLinearPos n m (2 * ki) j ∨
        inShadowBoxLinearPos n m
          (coordStepEven (2 * ki) j ((n + 1 - m : ℤ) : ZMod 3)).1
          (coordStepEven (2 * ki) j ((n + 1 - m : ℤ) : ZMod 3)).2 := by
  rw [coordStepEven_eq_of_mod]
  split_ifs with ha hb hc
  · exact h1 ha hb
  · exact h2 ha hb
  · exact h3 hc
  · exact h4 ha hc

private theorem inShadowBoxLinearPos_mono_m {n m i j : ℤ}
    (h : inShadowBoxLinearPos n m i j) :
    inShadowBoxLinearPos n (m + 1) i j := by
  rw [inShadowBoxLinearPos_def] at h ⊢
  rcases parity_decomp m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩
  · have hem1 : epsParity (2 * qm + 1) = 1 := epsParity_two_mul_add_one qm
    rw [hem] at h; rw [hem1]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hem1 : epsParity (2 * qm + 1 + 1) = 0 := by
      rw [show 2 * qm + 1 + 1 = 2 * (qm + 1) by ring, epsParity_two_mul]
    rw [hem] at h; rw [hem1]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem step_pos_even_n {qn m ki j : ℤ} (hn : 2 ≤ 2 * qn) (hm : 1 ≤ m) :
    inShadowBoxLinearPos (2 * qn) (m + 1) (2 * ki) j ↔
      inShadowBoxLinearPos (2 * qn) m (2 * ki) j ∨
        inShadowBoxLinearPos (2 * qn) m
          (coordStepEven (2 * ki) j ((2 * qn + 1 - m : ℤ) : ZMod 3)).1
          (coordStepEven (2 * ki) j ((2 * qn + 1 - m : ℤ) : ZMod 3)).2 := by
  have hen : epsParity (2 * qn) = 0 := epsParity_two_mul qn
  have hm2 : (∃ qm : ℤ, m = 2 * qm ∧ epsParity m = 0 ∧ epsParity (m + 1) = 1) ∨
      (∃ qm : ℤ, m = 2 * qm + 1 ∧ epsParity m = 1 ∧ epsParity (m + 1) = 0) := by
    rcases parity_decomp m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩
    · exact Or.inl ⟨qm, rfl, hem, epsParity_two_mul_add_one qm⟩
    · exact Or.inr ⟨qm, rfl, hem, by
        rw [show 2 * qm + 1 + 1 = 2 * (qm + 1) by ring, epsParity_two_mul]⟩
  rcases hm2 with ⟨qm, rfl, hem, hem1⟩ | ⟨qm, rfl, hem, hem1⟩
  all_goals
    refine step_pos_case hen hem hem1 ?_ ?_ ?_ ?_
    all_goals
      intros
      constructor
      · intro hl
        refine inShadowBoxLinearPos_succ_step_or _ _ _ _ (2 * ki) j _ _ hen hem
          ?_ ?_ ?_ ?_ ?_ ?_ hl
        all_goals
          intro h _; rw [inShadowBoxLinearPos_def, hen, hem1] at h
          rw [inShadowBoxLinearPos_def, hen, hem]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rintro (h | h)
        · exact inShadowBoxLinearPos_mono_m h
        · rw [inShadowBoxLinearPos_def, hen, hem] at h
          rw [inShadowBoxLinearPos_def, hen, hem1]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem step_pos_odd_n {qn m ki j : ℤ} (hn : 2 ≤ 2 * qn + 1) (hm : 1 ≤ m) :
    inShadowBoxLinearPos (2 * qn + 1) (m + 1) (2 * ki) j ↔
      inShadowBoxLinearPos (2 * qn + 1) m (2 * ki) j ∨
        inShadowBoxLinearPos (2 * qn + 1) m
          (coordStepEven (2 * ki) j ((2 * qn + 1 + 1 - m : ℤ) : ZMod 3)).1
          (coordStepEven (2 * ki) j ((2 * qn + 1 + 1 - m : ℤ) : ZMod 3)).2 := by
  have hen : epsParity (2 * qn + 1) = 1 := epsParity_two_mul_add_one qn
  have hm2 : (∃ qm : ℤ, m = 2 * qm ∧ epsParity m = 0 ∧ epsParity (m + 1) = 1) ∨
      (∃ qm : ℤ, m = 2 * qm + 1 ∧ epsParity m = 1 ∧ epsParity (m + 1) = 0) := by
    rcases parity_decomp m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩
    · exact Or.inl ⟨qm, rfl, hem, epsParity_two_mul_add_one qm⟩
    · exact Or.inr ⟨qm, rfl, hem, by
        rw [show 2 * qm + 1 + 1 = 2 * (qm + 1) by ring, epsParity_two_mul]⟩
  rcases hm2 with ⟨qm, rfl, hem, hem1⟩ | ⟨qm, rfl, hem, hem1⟩
  all_goals
    refine step_pos_case hen hem hem1 ?_ ?_ ?_ ?_
    all_goals
      intros
      constructor
      · intro hl
        refine inShadowBoxLinearPos_succ_step_or _ _ _ _ (2 * ki) j _ _ hen hem
          ?_ ?_ ?_ ?_ ?_ ?_ hl
        all_goals
          intro h _; rw [inShadowBoxLinearPos_def, hen, hem1] at h
          rw [inShadowBoxLinearPos_def, hen, hem]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rintro (h | h)
        · exact inShadowBoxLinearPos_mono_m h
        · rw [inShadowBoxLinearPos_def, hen, hem] at h
          rw [inShadowBoxLinearPos_def, hen, hem1]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem inShadowBoxLinearPos_succ {n m i j : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hi : Even i) :
    inShadowBoxLinearPos n (m + 1) i j ↔
      inShadowBoxLinearPos n m i j ∨
        inShadowBoxLinearPos n m (coordStepEven i j ((n + 1 - m : ℤ) : ZMod 3)).1
          (coordStepEven i j ((n + 1 - m : ℤ) : ZMod 3)).2 := by
  obtain ⟨ki, rfl⟩ := hi
  rw [show ki + ki = 2 * ki by ring]
  rcases Int.even_or_odd n with ⟨qn, rfl⟩ | ⟨qn, rfl⟩
  · rw [show qn + qn = 2 * qn by ring] at hn ⊢
    exact step_pos_even_n hn hm
  · exact step_pos_odd_n hn hm

/-- For `n ≥ 2` and even `i`, `coordEven i j ∈ Sh (coord n 0)` iff
`inShadowBoxLinearZero n i j`. -/
theorem mem_Sh_coord_iff_inShadowBoxLinearZero {n i j : ℤ} (hn : 2 ≤ n) (hi : Even i) :
    coordEven i j ∈ Sh (coord n 0) ↔ inShadowBoxLinearZero n i j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  clear hn
  induction k generalizing i j with
  | zero => simpa using mem_Sh_coord_two_zero_iff hi
  | succ k ih =>
    have hk : 2 ≤ (k : ℤ) + 2 := by omega
    have hsucc : ((k + 1 : ℕ) : ℤ) + 2 = ((k : ℤ) + 2) + 1 := by push_cast; ring
    rw [hsucc, coord_add_one_zero (by omega)]
    rw [mem_Sh_mul_simple_coordEven_iff (not_isRightDescent_coord_zero (by omega)) hi,
      ih hi, ih (coordStepEven_even hi j _), inShadowBoxLinearZero_succ hk hi]

/-- For `n ≥ 2`, `m ≥ 1`, and even `i`, `coordEven i j ∈ Sh (coord n m)` iff
`inShadowBoxLinearPos n m i j`. -/
theorem mem_Sh_coord_iff_inShadowBoxLinearPos {n m i j : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hi : Even i) :
    coordEven i j ∈ Sh (coord n m) ↔ inShadowBoxLinearPos n m i j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  clear hm
  induction k generalizing i j with
  | zero =>
    have h1 : ((0 : ℕ) : ℤ) + 1 = 1 := by decide
    have h10 : coord n 1 = coord n 0 * s ((n + 1 : ℤ) : ZMod 3) := by
      simpa using coord_add_one_second (n := n) (m := 0) (by omega) le_rfl
    have hdesc : ¬cs.IsRightDescent (coord n 0) ((n + 1 : ℤ) : ZMod 3) := by
      simpa using not_isRightDescent_coord_pos (n := n) (m := 0) (by omega) le_rfl
    rw [h1, h10, mem_Sh_mul_simple_coordEven_iff hdesc hi,
      mem_Sh_coord_iff_inShadowBoxLinearZero hn hi,
      mem_Sh_coord_iff_inShadowBoxLinearZero hn (coordStepEven_even hi j _),
      inShadowBoxLinearPos_one_iff hn hi]
  | succ k ih =>
    have hk : 1 ≤ (k : ℤ) + 1 := by omega
    have hsucc : ((k + 1 : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) + 1 := by push_cast; ring
    rw [hsucc, coord_add_one_second (by omega) (by omega)]
    rw [mem_Sh_mul_simple_coordEven_iff (not_isRightDescent_coord_pos (by omega) (by omega)) hi,
      ih hi, ih (coordStepEven_even hi j _), inShadowBoxLinearPos_succ hn hk hi]

/-- For `n ≥ 2`, `m ≥ 0`, and even `i`, `coordEven i j ∈ Sh (coord n m)` iff
`inShadowBox n m i j`. -/
theorem mem_Sh_coord_iff_inShadowBox {n m i j : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) (hi : Even i) :
    coordEven i j ∈ Sh (coord n m) ↔ inShadowBox n m i j := by
  by_cases hm0 : m = 0
  · subst hm0
    exact (mem_Sh_coord_iff_inShadowBoxLinearZero hn hi).trans
      (inShadowBox_zero_iff_linear hn hi).symm
  · have hm1 : 1 ≤ m := by omega
    exact (mem_Sh_coord_iff_inShadowBoxLinearPos hn hm1 hi).trans
      (inShadowBox_pos_iff_linear hn hm1 hi).symm

/-- Theorem `shadowscondition`: for `n ≥ 2`, `m ≥ 0`, and even `i`, the alcove `coordEven i j`
lies in `Sh (coord n m)` if and only if `2 - kCount n m ((i + 2 * j) / 2) ≤ i` and
`i ≤ kCount n m ((i + 2 * j) / 2)`. -/
theorem shadowscondition {n m i j : ℤ} (hn : 2 ≤ n) (hm : 0 ≤ m) (hi : Even i) :
    coordEven i j ∈ Sh (coord n m) ↔
      2 - kCount n m ((i + 2 * j) / 2) ≤ i ∧ i ≤ kCount n m ((i + 2 * j) / 2) :=
  (mem_Sh_coord_iff_inShadowBox hn hm hi).trans (inShadowBox_def n m i j)

end Papers.arxiv_2607_21054
