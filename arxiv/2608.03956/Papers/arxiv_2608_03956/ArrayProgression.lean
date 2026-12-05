module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Ali Mengütürk, "From Triangular
   Array Progression to Near-Log-Concave State Transitions", arXiv:2608.03956,
   https://arxiv.org/abs/2608.03956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.DegreeSequence
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangular Array Progression, Sub-Arrays, Row Sums, and Deviation Polynomials

This module formalizes the foundational integer triangular array progression $\mathcal{T}$ and its
associated combinatorial, algebraic, and normalized structures from Levent Ali Mengütürk's
preprint *From Triangular Array Progression to Near-Log-Concave State Transitions*
(`arXiv:2608.03956`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `generalTriArray`, `generalTriArray_mode_at_diag`, `generalTriArray_isUnimodalFin`: abstract
  recursive triangular array construct after $M^*$ and unimodality from the three functional
  relations.
* `colStep`, `colStep_eq_sub_one`, `colStep_succ_of_four_le`, `colStep_eq_three_mul_pow`: column
  progression function $\psi$ and its exponential doubling law.
* `triArray`, `triArray_diag_eq_two_mul`, `triArray_diag_eq_five_mul_pow`,
  `triArray_eq_closedForm`, `triArray_lt_two_mul`, `triArray_mono_le_diag`,
  `triArray_strictMono_le_diag`: explicit triangular array $\mathcal{T}$, closed form, column
  growth bound, and row monotonicity.
* `triRow`, `triRow_mode_at_pred`, `triRow_isUnimodalFin`, `triRow_le_diag`: finite row sequences
  $\mathcal{T}_{n,*}$ and unimodality with mode at column $n$.
* `triArray_eq_generalTriArray`: specialization of `generalTriArray 3` reproducing $\mathcal{T}$
  while satisfying the three functional relations for all $n > 3$.
* `subTriArray`, `subTriRow`, `alphaCoeff`, `subTriArray_step`, `subTriArray_eq_alphaCoeff_mul`,
  `subTriRow_isLogConcaveFin`, `subTriRow_isUnimodalFin`, `subTriRow_mode_at_pred`,
  `subTriRow_le_diag`, `subTriArray_diag_eq`: sub-triangular array $\tau$, log-concavity for
  $n \ge 2$, unimodality, and shifted diagonal equality.
* `triRowSum`, `triRowSum_eq_two_pow`, `triRow_card_image_eq`, `triRowSum_eq_two_pow_card_image`,
  `sum_triRowSum_eq`, `triRow_isMultigraphDegreeSeq`: power-of-two row sums and multigraph degree
  sequence realization via Hakimi's theorem.
* `triPoly`, `devPoly`, `devPoly_eq_zero_of_le_three`, `devPoly_ne_zero_of_four_le`,
  `devPoly_natDegree_eq`, `devPoly_coeff_sum_eq_zero`, `devPoly_eval_one`: row generating
  polynomials and Pascal-triangle deviation polynomials.
* `scaledTriArray`, `probTriArray`, `scaledTriArray_sum_eq`, `probTriArray_sum_eq_one`,
  `probTriArray_closedForm`: scaled and normalized arrays $\mathcal{T}^{(y)}$ and
  $\mathcal{T}^{(1)}$.

## Source correspondence

Source file: `Triangular_Array_Progression.tex` (Section 2):

* `\label{algorithmgeneral}`, `\label{functionalrelations}`: `generalTriArray`,
  `generalTriArray_mode_at_diag`, `generalTriArray_isUnimodalFin`.
* `\label{algorithm1}`, `\label{columnprogressionfunc}`, `\label{columnprogressiontwo}`:
  `colStep`, `colStep_eq_sub_one`, `colStep_succ_of_four_le`, `colStep_eq_three_mul_pow`,
  `triArray`, `triArray_eq_generalTriArray`.
* `\label{algorithmentire}`, `\label{ratiorows}`, `\label{remakeofdiagonals}`:
  `triArray_diag_eq_two_mul`, `triArray_diag_eq_five_mul_pow`, `triArray_eq_closedForm`,
  `triArray_lt_two_mul`, `triArray_mono_le_diag`, `triArray_strictMono_le_diag`, `triRow`,
  `triRow_mode_at_pred`, `triRow_isUnimodalFin`.
* `\label{mainlemmaone}`, `\label{maindiagonalrelationfirsteq}`, `\label{maindiagonalrelation}`,
  `\label{unimodalitycorollaryres}`: `subTriArray`, `subTriRow`, `alphaCoeff`,
  `subTriArray_step`, `subTriArray_eq_alphaCoeff_mul`, `subTriRow_isLogConcaveFin`,
  `subTriRow_isUnimodalFin`, `subTriRow_mode_at_pred`, `subTriRow_le_diag`, `subTriArray_diag_eq`.
* `\label{summationpowertwo}`, `\label{triangularpolynomial}`, `\label{polynomialcorollary}`:
  `triRowSum`, `triRowSum_eq_two_pow`, `triRow_card_image_eq`, `triRowSum_eq_two_pow_card_image`,
  `sum_triRowSum_eq`, `triRow_isMultigraphDegreeSeq`, `triPoly`, `devPoly`,
  `devPoly_eq_zero_of_le_three`, `devPoly_ne_zero_of_four_le`, `devPoly_natDegree_eq`,
  `devPoly_coeff_sum_eq_zero`, `devPoly_eval_one`.
* `\label{scaledarray}`: `scaledTriArray`, `probTriArray`, `scaledTriArray_pos`,
  `scaledTriArray_sum_eq`, `probTriArray_eq_div_two_pow`, `probTriArray_pos`,
  `probTriArray_sum_eq_one`, `probTriArray_of_gt_succ`, `probTriArray_le_diag`,
  `probTriArray_mono_le_diag`, `probTriArray_lt_prev`, `probTriArray_lt_two_mul`,
  `probTriArray_closedForm`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03956

/-! ### 1. General Construct after M* and Unimodality from Functional Relations -/

section GeneralConstruct

/-- General recursive triangular array construction initialized up to row `M` by `init` and
propagated for `n > M` via functionals `F` (superdiagonal), `G` (diagonal), and `H j`
(subdiagonal columns `1 ≤ j ≤ n - 1`). -/
def generalTriArray (M : ℕ) (init : ℕ → ℕ → ℝ) (F G : (ℕ → ℝ) → ℝ)
    (H : ℕ → (ℕ → ℝ) → ℝ) (n j : ℕ) : ℝ :=
  if n ≤ M then init n j
  else if j = n + 1 then
    F (fun k ↦ if _ : k < n then generalTriArray M init F G H k (k + 1) else 0)
  else if j = n then
    G (fun k ↦ if _ : k < n then generalTriArray M init F G H k k else 0)
  else if 1 ≤ j ∧ j ≤ n - 1 then
    H j (fun k ↦ if _ : k < n then generalTriArray M init F G H k j else 0)
  else 0
termination_by n

/-- Evaluation of `generalTriArray` on rows `n ≤ M`. -/
lemma generalTriArray_of_le {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n j : ℕ} (hn : n ≤ M) :
    generalTriArray M init F G H n j = init n j := by
  rw [generalTriArray.eq_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- Superdiagonal recurrence of `generalTriArray` for `M < n`. -/
lemma generalTriArray_superdiag {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n : ℕ} (hn : M < n) :
    generalTriArray M init F G H n (n + 1) =
      F (fun k ↦ if k < n then generalTriArray M init F G H k (k + 1) else 0) := by
  rw [generalTriArray.eq_def]
  split_ifs <;> first | rfl | omega

/-- Diagonal recurrence of `generalTriArray` for `M < n`. -/
lemma generalTriArray_diag {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n : ℕ} (hn : M < n) :
    generalTriArray M init F G H n n =
      G (fun k ↦ if k < n then generalTriArray M init F G H k k else 0) := by
  rw [generalTriArray.eq_def]
  split_ifs <;> first | rfl | omega

/-- Subdiagonal column recurrence of `generalTriArray` for `M < n` and `1 ≤ j ≤ n - 1`. -/
lemma generalTriArray_subdiag {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n j : ℕ} (hn : M < n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    generalTriArray M init F G H n j =
      H j (fun k ↦ if k < n then generalTriArray M init F G H k j else 0) := by
  rw [generalTriArray.eq_def]
  split_ifs <;> first | rfl | omega

/-- Entries of `generalTriArray` vanish outside `1 ≤ j ≤ n + 1` for `M < n`. -/
lemma generalTriArray_zero_of_outside {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n j : ℕ} (hn : M < n) (hj : j = 0 ∨ n + 1 < j) :
    generalTriArray M init F G H n j = 0 := by
  rw [generalTriArray.eq_def]
  split_ifs <;> first | rfl | omega

/-- If `n > M` and the three functional ordering relations hold at row `n`, then column `n`
(index `⟨n - 1, _⟩` in `Fin (n + 1)`) is a mode of row `n` of `generalTriArray`. -/
theorem generalTriArray_mode_at_diag {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n : ℕ} (hM : M < n)
    (h1 : F (fun k ↦ if k < n then generalTriArray M init F G H k (k + 1) else 0) ≤
      G (fun k ↦ if k < n then generalTriArray M init F G H k k else 0))
    (h2 : 2 ≤ n →
      H (n - 1) (fun k ↦ if k < n then generalTriArray M init F G H k (n - 1) else 0) ≤
        G (fun k ↦ if k < n then generalTriArray M init F G H k k else 0))
    (h3 : ∀ j, 2 ≤ j → j ≤ n - 1 →
      H (j - 1) (fun k ↦ if k < n then generalTriArray M init F G H k (j - 1) else 0) ≤
        H j (fun k ↦ if k < n then generalTriArray M init F G H k j else 0)) :
    IsModeOfFin (fun k : Fin (n + 1) ↦ generalTriArray M init F G H n (k.1 + 1))
      ⟨n - 1, by omega⟩ := by
  refine IsModeOfFin.of_adjacent ?_ ?_
  · intro i hi hik
    rw [Fin.lt_def] at hik
    dsimp only at hik ⊢
    by_cases hlast : i.1 + 1 = n - 1
    · have hi1 : i.1 + 1 = n - 1 := hlast
      have hi2 : (⟨i.1 + 1, hi⟩ : Fin (n + 1)).1 + 1 = n := by dsimp; omega
      rw [hi2, hi1, generalTriArray_subdiag hM (by omega) le_rfl, generalTriArray_diag hM]
      exact h2 (by omega)
    · have hj2 : 2 ≤ i.1 + 2 := by omega
      have hjn : i.1 + 2 ≤ n - 1 := by omega
      have hi2 : (⟨i.1 + 1, hi⟩ : Fin (n + 1)).1 + 1 = i.1 + 2 := rfl
      rw [hi2, generalTriArray_subdiag hM (by omega) (by omega),
        generalTriArray_subdiag hM (by omega) hjn]
      have hstep := h3 (i.1 + 2) hj2 hjn
      simpa only [show i.1 + 2 - 1 = i.1 + 1 by omega] using hstep
  · intro j hj hkj
    rw [Fin.le_def] at hkj
    dsimp only at hkj ⊢
    have hj_is := j.isLt
    have hj_eq : j.1 = n - 1 := by omega
    have hj1' : (⟨j.1 + 1, hj⟩ : Fin (n + 1)).1 + 1 = n + 1 := by dsimp; omega
    have hj' : j.1 + 1 = n := by omega
    rw [hj1', hj', generalTriArray_diag hM, generalTriArray_superdiag hM]
    exact h1

/-- Under the three functional ordering relations at row `n > M`, row `n` of `generalTriArray` is
unimodal. -/
theorem generalTriArray_isUnimodalFin {M : ℕ} {init : ℕ → ℕ → ℝ} {F G : (ℕ → ℝ) → ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} {n : ℕ} (hM : M < n)
    (h1 : F (fun k ↦ if k < n then generalTriArray M init F G H k (k + 1) else 0) ≤
      G (fun k ↦ if k < n then generalTriArray M init F G H k k else 0))
    (h2 : 2 ≤ n →
      H (n - 1) (fun k ↦ if k < n then generalTriArray M init F G H k (n - 1) else 0) ≤
        G (fun k ↦ if k < n then generalTriArray M init F G H k k else 0))
    (h3 : ∀ j, 2 ≤ j → j ≤ n - 1 →
      H (j - 1) (fun k ↦ if k < n then generalTriArray M init F G H k (j - 1) else 0) ≤
        H j (fun k ↦ if k < n then generalTriArray M init F G H k j else 0)) :
    IsUnimodalFin (fun k : Fin (n + 1) ↦ generalTriArray M init F G H n (k.1 + 1)) :=
  ⟨⟨n - 1, by omega⟩, generalTriArray_mode_at_diag hM h1 h2 h3⟩

end GeneralConstruct

/-! ### 2. Column Progression Function ψ -/

section ColStep

/-- Column increment function $\psi : \mathbb{N} \to \mathbb{N}$ defined by $\psi(0) = 0$,
$\psi(1) = 0$, $\psi(2) = 1$, $\psi(3) = 2$, and $\psi(j) = \sum_{k=1}^{j-1} \psi(k)$ for
$j \ge 4$. -/
def colStep : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | m + 4 => (Finset.Icc 1 (m + 3)).attach.sum fun k ↦ colStep k.1
termination_by n => n
decreasing_by
  have hk := Finset.mem_Icc.mp k.2
  omega

@[simp, grind =]
lemma colStep_zero : colStep 0 = 0 := by rw [colStep]

@[simp, grind =]
lemma colStep_one : colStep 1 = 0 := by rw [colStep]

@[simp, grind =]
lemma colStep_two : colStep 2 = 1 := by rw [colStep]

@[simp, grind =]
lemma colStep_three : colStep 3 = 2 := by rw [colStep]

/-- Summation recurrence of `colStep` at `m + 4`. -/
lemma colStep_add_four (m : ℕ) :
    colStep (m + 4) = ∑ k ∈ Finset.Icc 1 (m + 3), colStep k := by
  rw [colStep]
  exact Finset.sum_attach (Finset.Icc 1 (m + 3)) colStep

/-- Summation recurrence of `colStep` for `4 ≤ j`. -/
lemma colStep_def_of_four_le {j : ℕ} (hj : 4 ≤ j) :
    colStep j = ∑ k ∈ Finset.Icc 1 (j - 1), colStep k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show m + 4 - 1 = m + 3 by omega]
  exact colStep_add_four m

/-- Closed form `colStep j = j - 1` on `1 ≤ j ≤ 4`. -/
theorem colStep_eq_sub_one {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) : colStep j = j - 1 := by
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [colStep_add_four 0]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp

/-- Doubling relation `colStep (j + 1) = 2 * colStep j` for all `4 ≤ j`. -/
theorem colStep_succ_of_four_le {j : ℕ} (hj : 4 ≤ j) :
    colStep (j + 1) = 2 * colStep j := by
  rw [colStep_def_of_four_le (by omega), colStep_def_of_four_le hj]
  have hsplit : Finset.Icc 1 (j + 1 - 1) = insert j (Finset.Icc 1 (j - 1)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), colStep_def_of_four_le hj]
  omega

/-- Closed form `colStep j = 3 * 2 ^ (j - 4)` for all `4 ≤ j`. -/
theorem colStep_eq_three_mul_pow {j : ℕ} (hj : 4 ≤ j) :
    colStep j = 3 * 2 ^ (j - 4) := by
  induction j, hj using Nat.le_induction with
  | base => simp [colStep_eq_sub_one (by omega) le_rfl]
  | succ m hm ih =>
    rw [colStep_succ_of_four_le hm, ih]
    have hsub : m + 1 - 4 = m - 4 + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- Positivity of `colStep j` for `2 ≤ j`. -/
lemma colStep_pos {j : ℕ} (hj : 2 ≤ j) : 0 < colStep j := by
  rcases lt_or_ge j 4 with hj4 | hj4
  · rw [colStep_eq_sub_one (by omega) (by omega)]
    omega
  · rw [colStep_eq_three_mul_pow hj4]
    positivity

end ColStep

/-! ### 3. Explicit Triangular Array T, Closed Form, Monotonicity, and Row Unimodality -/

section TriArray

/-- Explicit triangular array progression $\mathcal{T}_{n,j}$ with unit boundary diagonals
$\mathcal{T}_{n,n+1} = 1$, base diagonal values $\mathcal{T}_{1,1} = 1$, $\mathcal{T}_{2,2} = 2$,
$\mathcal{T}_{3,3} = 3$, partial-diagonal sums $\mathcal{T}_{n,n} = \sum_{k=1}^{n-2}
\mathcal{T}_{n-k, n-k}$ for $n \ge 4$, column progression $\mathcal{T}_{n,j} =
\mathcal{T}_{n-1,j} + \psi(j)$ for $1 \le j \le n - 1$, and zero outside $1 \le j \le n + 1$. -/
def triArray (n j : ℕ) : ℕ :=
  if j = 0 ∨ n + 1 < j then 0
  else if j = n + 1 then 1
  else if j = n then
    match n with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | m + 4 => (Finset.Icc 1 (m + 2)).attach.sum fun k ↦
        triArray (m + 4 - k.1) (m + 4 - k.1)
  else triArray (n - 1) j + colStep j
termination_by n
decreasing_by
  · have hk := Finset.mem_Icc.mp k.2
    omega
  · omega

@[simp, grind =]
lemma triArray_zero_col (n : ℕ) : triArray n 0 = 0 := by
  rw [triArray.eq_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h

@[simp, grind =]
lemma triArray_of_gt_succ {n j : ℕ} (hj : n + 1 < j) : triArray n j = 0 := by
  rw [triArray.eq_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hj) h

@[simp, grind =]
lemma triArray_superdiag (n : ℕ) : triArray n (n + 1) = 1 := by
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp, grind =]
lemma triArray_one_one : triArray 1 1 = 1 := by
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp, grind =]
lemma triArray_two_two : triArray 2 2 = 2 := by
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp, grind =]
lemma triArray_three_three : triArray 3 3 = 3 := by
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Partial-diagonal summation recurrence of `triArray` for `4 ≤ n`. -/
lemma triArray_diag_sum {n : ℕ} (hn : 4 ≤ n) :
    triArray n n = ∑ k ∈ Finset.Icc 1 (n - 2), triArray (n - k) (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  change (Finset.Icc 1 (m + 2)).attach.sum (fun k ↦ triArray (m + 4 - k.1) (m + 4 - k.1)) = _
  rw [show m + 4 - 2 = m + 2 by omega]
  exact Finset.sum_attach (Finset.Icc 1 (m + 2)) (fun k ↦ triArray (m + 4 - k) (m + 4 - k))

/-- Column-step recurrence of `triArray` for `1 ≤ j ≤ n - 1`. -/
lemma triArray_step_col {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    triArray n j = triArray (n - 1) j + colStep j := by
  rw [triArray.eq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Diagonal doubling identity `triArray n n = 2 * triArray (n - 1) (n - 1)` for `5 ≤ n`. -/
theorem triArray_diag_eq_two_mul {n : ℕ} (hn : 5 ≤ n) :
    triArray n n = 2 * triArray (n - 1) (n - 1) := by
  rw [triArray_diag_sum (by omega)]
  have hsplit : Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hshift : ∑ k ∈ Finset.Icc 2 (n - 2), triArray (n - k) (n - k) =
      ∑ k ∈ Finset.Icc 1 (n - 1 - 2), triArray (n - 1 - k) (n - 1 - k) := by
    refine Finset.sum_nbij (fun k ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun m hm ↦ ⟨m + 1, ?_, rfl⟩) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hk
      have heq : n - k = n - 1 - (k - 1) := by omega
      rw [heq]
  rw [hshift, ← triArray_diag_sum (by omega)]
  omega

/-- Closed form on the main diagonal: `triArray n n = 5 * 2 ^ (n - 4)` for `4 ≤ n`. -/
theorem triArray_diag_eq_five_mul_pow {n : ℕ} (hn : 4 ≤ n) :
    triArray n n = 5 * 2 ^ (n - 4) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [triArray_diag_sum le_rfl]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp
  | succ m hm ih =>
    rw [triArray_diag_eq_two_mul (by omega), Nat.add_sub_cancel, ih]
    have hsub : m + 1 - 4 = m - 4 + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- First column closed form: `triArray n 1 = 1` for all `n`. -/
theorem triArray_col_one (n : ℕ) : triArray n 1 = 1 := by
  induction n with
  | zero => exact triArray_superdiag 0
  | succ m ih =>
    rcases m with _ | m
    · exact triArray_one_one
    · rw [triArray_step_col le_rfl (by omega), Nat.add_sub_cancel, colStep_one, add_zero, ih]

/-- Second column closed form: `triArray n 2 = n` for `1 ≤ n`. -/
theorem triArray_col_two {n : ℕ} (hn : 1 ≤ n) : triArray n 2 = n := by
  induction n, hn using Nat.le_induction with
  | base => exact triArray_superdiag 1
  | succ m hm ih =>
    rcases eq_or_lt_of_le hm with rfl | hm1
    · exact triArray_two_two
    · rw [triArray_step_col (by omega) (by omega), Nat.add_sub_cancel, colStep_two, ih]

/-- Third column closed form: `triArray n 3 = 2 * n - 3` for `2 ≤ n`. -/
theorem triArray_col_three {n : ℕ} (hn : 2 ≤ n) : triArray n 3 = 2 * n - 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact triArray_superdiag 2
  | succ m hm ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact triArray_three_three
    · rw [triArray_step_col (by omega) (by omega), Nat.add_sub_cancel, colStep_three, ih]
      omega

/-- Closed form for columns `4 ≤ j ≤ n`: `triArray n j = (5 + 3 * (n - j)) * 2 ^ (j - 4)`. -/
theorem triArray_col_ge_four {n j : ℕ} (hj4 : 4 ≤ j) (hjn : j ≤ n) :
    triArray n j = (5 + 3 * (n - j)) * 2 ^ (j - 4) := by
  induction n, hjn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, mul_zero, add_zero]
    exact triArray_diag_eq_five_mul_pow hj4
  | succ m hjm ih =>
    rw [triArray_step_col (by omega) (by omega), Nat.add_sub_cancel, ih,
      colStep_eq_three_mul_pow hj4]
    have hsub : m + 1 - j = m - j + 1 := by omega
    rw [hsub]
    ring

/-- Complete closed-form piecewise representation of the triangular array `triArray`. -/
theorem triArray_eq_closedForm (n : ℕ) :
    triArray n 1 = 1 ∧
      triArray n (n + 1) = 1 ∧
      (1 ≤ n → triArray n 2 = n) ∧
      (2 ≤ n → triArray n 3 = 2 * n - 3) ∧
      (∀ j, 4 ≤ j → j ≤ n → triArray n j = (5 + 3 * (n - j)) * 2 ^ (j - 4)) :=
  ⟨triArray_col_one n, triArray_superdiag n, triArray_col_two, triArray_col_three,
    fun _ hj4 hjn ↦ triArray_col_ge_four hj4 hjn⟩

/-- Strict positivity of every entry of `triArray` on `1 ≤ j ≤ n + 1`. -/
theorem triArray_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) : 0 < triArray n j := by
  rcases eq_or_lt_of_le hjn with rfl | hj_le
  · rw [triArray_superdiag]; exact zero_lt_one
  · have hjn' : j ≤ n := by omega
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | hj4
    · rw [triArray_col_one]; exact zero_lt_one
    · rw [triArray_col_two (by omega)]; omega
    · rw [triArray_col_three (by omega)]; omega
    · rw [triArray_col_ge_four hj4 hjn']
      positivity

/-- Column growth bound: `triArray n j < 2 * triArray (n - 1) j` for `1 ≤ n` and `1 ≤ j ≤ n - 1`. -/
theorem triArray_lt_two_mul {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    triArray n j < 2 * triArray (n - 1) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hjn ⊢
  rw [triArray_step_col hj1 (by omega), Nat.add_sub_cancel]
  have hlt : colStep j < triArray m j := by
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | hj4
    · rw [colStep_one, triArray_col_one]; exact zero_lt_one
    · rw [colStep_two, triArray_col_two (by omega)]; omega
    · rw [colStep_three, triArray_col_three (by omega)]; omega
    · rw [colStep_eq_three_mul_pow hj4, triArray_col_ge_four hj4 (by omega)]
      have hp : 0 < 2 ^ (j - 4) := by positivity
      nlinarith
  omega

/-- Strict monotonicity along row `n` up to the main diagonal for `5 ≤ n`. -/
theorem triArray_strictMono_le_diag {n j₁ j₂ : ℕ} (hn : 5 ≤ n) (h1 : 1 ≤ j₁)
    (h12 : j₁ < j₂) (h2 : j₂ ≤ n) : triArray n j₁ < triArray n j₂ := by
  have hadj : ∀ j, 1 ≤ j → j < n → triArray n j < triArray n (j + 1) := by
    intro j hj1 hjn
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | hj4
    · rw [triArray_col_one, triArray_col_two (by omega)]; omega
    · rw [triArray_col_two (by omega), triArray_col_three (by omega)]; omega
    · rw [triArray_col_three (by omega), triArray_col_ge_four (by omega) (by omega), pow_zero]
      omega
    · rw [triArray_col_ge_four hj4 (by omega), triArray_col_ge_four (by omega) (by omega)]
      have hpow : 2 ^ (j + 1 - 4) = 2 * 2 ^ (j - 4) := by
        rw [← pow_succ', show j - 4 + 1 = j + 1 - 4 by omega]
      rw [hpow]
      have hpos : 0 < 2 ^ (j - 4) := by positivity
      have hsub : n - (j + 1) + 1 = n - j := by omega
      nlinarith
  have hstep : ∀ k, j₁ + 1 ≤ k → k ≤ n → triArray n j₁ < triArray n k := by
    intro k hk hkn
    induction k, hk using Nat.le_induction with
    | base => exact hadj j₁ h1 (by omega)
    | succ m hm ih => exact (ih (by omega)).trans (hadj m (by omega) (by omega))
  exact hstep j₂ (Nat.succ_le_of_lt h12) h2

/-- Non-decreasing monotonicity along row `n` up to the main diagonal for `1 ≤ n`. -/
theorem triArray_mono_le_diag {n j₁ j₂ : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂)
    (h2 : j₂ ≤ n) : triArray n j₁ ≤ triArray n j₂ := by
  rcases le_or_gt 5 n with hn5 | hn4
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (triArray_strictMono_le_diag hn5 h1 hlt h2).le
  · have hadj : ∀ j, 1 ≤ j → j < n → triArray n j ≤ triArray n (j + 1) := by
      intro j hj1 hjn
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · rw [triArray_col_one, triArray_col_two hn]; omega
      · rw [triArray_col_two hn, triArray_col_three (by omega)]; omega
      · rw [triArray_col_three (by omega), triArray_col_ge_four (by omega) (by omega), pow_zero]
        omega
    have hstep : ∀ k, j₁ ≤ k → k ≤ n → triArray n j₁ ≤ triArray n k := by
      intro k hk hkn
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (ih (by omega)).trans (hadj m (by omega) (by omega))
    exact hstep j₂ h12 h2

/-- Row `n` of `triArray` as a finite sequence `Fin (n + 1) → ℕ` (indexing columns `1..n+1`). -/
def triRow (n : ℕ) : Fin (n + 1) → ℕ := fun k ↦ triArray n (k.1 + 1)

@[simp, grind =]
lemma triRow_apply (n : ℕ) (k : Fin (n + 1)) : triRow n k = triArray n (k.1 + 1) := rfl

/-- Every entry of `triRow n` is strictly positive. -/
theorem triRow_pos (n : ℕ) (k : Fin (n + 1)) : 0 < triRow n k :=
  triArray_pos (by omega) (by omega)

/-- For `1 ≤ n`, the main-diagonal index `⟨n - 1, _⟩` is a mode of `triRow n`. -/
theorem triRow_mode_at_pred {n : ℕ} (hn : 1 ≤ n) :
    IsModeOfFin (triRow n) ⟨n - 1, by omega⟩ := by
  refine IsModeOfFin.of_adjacent ?_ ?_
  · intro i hi hik
    rw [Fin.lt_def] at hik
    dsimp only at hik
    rw [triRow_apply, triRow_apply]
    dsimp only
    exact triArray_mono_le_diag hn (by omega) (by omega) (by omega)
  · intro j hj hkj
    rw [Fin.le_def] at hkj
    dsimp only at hkj
    have hj_is := j.isLt
    have hj_eq : j.1 = n - 1 := by omega
    have hj1' : (⟨j.1 + 1, hj⟩ : Fin (n + 1)).1 + 1 = n + 1 := by dsimp; omega
    have hj' : j.1 + 1 = n := by omega
    rw [triRow_apply, triRow_apply, hj1', hj', triArray_superdiag]
    exact triArray_pos (by omega) (by omega)

/-- Every row `triRow n` with `1 ≤ n` is unimodal. -/
theorem triRow_isUnimodalFin {n : ℕ} (hn : 1 ≤ n) : IsUnimodalFin (triRow n) :=
  ⟨⟨n - 1, by omega⟩, triRow_mode_at_pred hn⟩

/-- Every entry of `triRow n` (`1 ≤ n`) is bounded above by the diagonal entry `triArray n n`. -/
theorem triRow_le_diag {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    triRow n k ≤ triArray n n := by
  simpa only [triRow_apply, show n - 1 + 1 = n by omega] using
    (triRow_mode_at_pred hn).le_mode k

/-- Specialization of the general recursive construct at `M* = 3`: `triArray` (cast to `ℝ`)
coincides with `generalTriArray 3` for appropriate functionals `F, G, H` satisfying all three
ordering relations for every `n > 3`. -/
theorem triArray_eq_generalTriArray :
    ∃ (F G : (ℕ → ℝ) → ℝ) (H : ℕ → (ℕ → ℝ) → ℝ),
      (∀ n j, (triArray n j : ℝ) =
        generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H n j) ∧
      (∀ n, 3 < n →
        F (fun k ↦ if k < n then
            generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k (k + 1) else 0) ≤
          G (fun k ↦ if k < n then
            generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k k else 0) ∧
        H (n - 1) (fun k ↦ if k < n then
            generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k (n - 1) else 0) ≤
          G (fun k ↦ if k < n then
            generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k k else 0) ∧
        ∀ j, 2 ≤ j → j ≤ n - 1 →
          H (j - 1) (fun k ↦ if k < n then
              generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k (j - 1) else 0) ≤
            H j (fun k ↦ if k < n then
              generalTriArray 3 (fun a b ↦ (triArray a b : ℝ)) F G H k j else 0)) := by
  classical
  let init : ℕ → ℕ → ℝ := fun a b ↦ (triArray a b : ℝ)
  let F : (ℕ → ℝ) → ℝ := fun _ ↦ 1
  let G : (ℕ → ℝ) → ℝ := fun d ↦
    if h : ∃ m, 1 ≤ m ∧ d m = 0 then ∑ m ∈ Finset.Icc 2 (Nat.find h - 1), d m else 0
  let H : ℕ → (ℕ → ℝ) → ℝ := fun j c ↦
    if h : ∃ m, j - 1 ≤ m ∧ c m = 0 then c (Nat.find h - 1) + (colStep j : ℝ) else 0
  have hG_eval : ∀ n, 3 < n →
      G (fun k ↦ if k < n then (triArray k k : ℝ) else 0) = (triArray n n : ℝ) := by
    intro n hn
    let d : ℕ → ℝ := fun k ↦ if k < n then (triArray k k : ℝ) else 0
    have hex : ∃ m, 1 ≤ m ∧ d m = 0 := ⟨n, by omega, by simp [d]⟩
    have hfind : Nat.find hex = n := by
      refine (Nat.find_eq_iff hex).mpr ⟨⟨by omega, by simp [d]⟩, fun m hm ⟨hm1, hdm⟩ ↦ ?_⟩
      have hpos : 0 < triArray m m := triArray_pos hm1 (by omega)
      simp only [d, hm, ↓reduceIte, Nat.cast_eq_zero] at hdm
      omega
    have hG_eq : G d = ∑ m ∈ Finset.Icc 2 (n - 1), d m := by
      dsimp only [G]
      split_ifs
      rw [hfind]
    rw [show (fun k ↦ if k < n then (triArray k k : ℝ) else 0) = d from rfl, hG_eq]
    have hsum : ∑ m ∈ Finset.Icc 2 (n - 1), d m =
        ∑ k ∈ Finset.Icc 1 (n - 2), (triArray (n - k) (n - k) : ℝ) := by
      refine Finset.sum_nbij (fun m ↦ n - m) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun k hk ↦ ⟨n - k, ?_, ?_⟩) (fun m hm ↦ ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega
      · simp only [Finset.mem_Icc] at hm
        simp only [d, show m < n by omega, ↓reduceIte, show n - (n - m) = m by omega]
    rw [hsum, ← Nat.cast_sum, ← triArray_diag_sum (by omega)]
  have hH_eval : ∀ n j, 3 < n → 1 ≤ j → j ≤ n - 1 →
      H j (fun k ↦ if k < n then (triArray k j : ℝ) else 0) = (triArray n j : ℝ) := by
    intro n j hn hj1 hjn
    let c : ℕ → ℝ := fun k ↦ if k < n then (triArray k j : ℝ) else 0
    have hex : ∃ m, j - 1 ≤ m ∧ c m = 0 := ⟨n, by omega, by simp [c]⟩
    have hfind : Nat.find hex = n := by
      refine (Nat.find_eq_iff hex).mpr ⟨⟨by omega, by simp [c]⟩, fun m hm ⟨hmj, hcm⟩ ↦ ?_⟩
      have hpos : 0 < triArray m j := triArray_pos hj1 (by omega)
      simp only [c, hm, ↓reduceIte, Nat.cast_eq_zero] at hcm
      omega
    have hH_eq : H j c = c (n - 1) + (colStep j : ℝ) := by
      dsimp only [H]
      split_ifs
      rw [hfind]
    rw [show (fun k ↦ if k < n then (triArray k j : ℝ) else 0) = c from rfl, hH_eq]
    dsimp only [c]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - 1 < n) h]
    rw [triArray_step_col hj1 hjn, Nat.cast_add]
  have hag : ∀ n j, (triArray n j : ℝ) = generalTriArray 3 init F G H n j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j
      rcases le_or_gt n 3 with hn3 | hn3
      · rw [generalTriArray_of_le hn3]
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [triArray_zero_col, Nat.cast_zero, generalTriArray_zero_of_outside hn3 (Or.inl rfl)]
        · rcases lt_or_ge (n + 1) j with hjgt | hjle
          · rw [triArray_of_gt_succ hjgt, Nat.cast_zero,
              generalTriArray_zero_of_outside hn3 (Or.inr hjgt)]
          · rcases eq_or_ne j (n + 1) with rfl | hjne1
            · rw [triArray_superdiag, Nat.cast_one, generalTriArray_superdiag hn3]
            · rcases eq_or_ne j n with rfl | hjnen
              · rw [generalTriArray_diag hn3]
                have hfun : (fun k ↦ if k < j then generalTriArray 3 init F G H k k else 0) =
                    (fun k ↦ if k < j then (triArray k k : ℝ) else 0) := by
                  funext k
                  split_ifs with hk
                  · exact (ih k hk k).symm
                  · rfl
                rw [hfun, hG_eval j hn3]
              · have hj1 : 1 ≤ j := by omega
                have hjn : j ≤ n - 1 := by omega
                rw [generalTriArray_subdiag hn3 hj1 hjn]
                have hfun : (fun k ↦ if k < n then generalTriArray 3 init F G H k j else 0) =
                    (fun k ↦ if k < n then (triArray k j : ℝ) else 0) := by
                  funext k
                  split_ifs with hk
                  · exact (ih k hk j).symm
                  · rfl
                rw [hfun, hH_eval n j hn3 hj1 hjn]
  refine ⟨F, G, H, hag, fun n hn ↦ ?_⟩
  have hd_eq : (fun k ↦ if k < n then generalTriArray 3 init F G H k k else 0) =
      (fun k ↦ if k < n then (triArray k k : ℝ) else 0) := by
    funext k; split_ifs with hk <;> [exact (hag k k).symm; rfl]
  have hc_eq : ∀ j, (fun k ↦ if k < n then generalTriArray 3 init F G H k j else 0) =
      (fun k ↦ if k < n then (triArray k j : ℝ) else 0) := by
    intro j; funext k; split_ifs with hk <;> [exact (hag k j).symm; rfl]
  rw [hd_eq, hG_eval n hn]
  refine ⟨?_, ?_, ?_⟩
  · change (1 : ℝ) ≤ (triArray n n : ℝ)
    exact_mod_cast triArray_pos (by omega) (by omega)
  · rw [hc_eq (n - 1), hH_eval n (n - 1) hn (by omega) le_rfl]
    exact_mod_cast triArray_mono_le_diag (by omega) (by omega) (by omega) le_rfl
  · intro j hj2 hjn
    rw [hc_eq (j - 1), hc_eq j, hH_eval n (j - 1) hn (by omega) (by omega),
      hH_eval n j hn (by omega) hjn]
    exact_mod_cast triArray_mono_le_diag (by omega) (by omega) (by omega) (by omega)

end TriArray

/-! ### 4. Sub-Triangular Array τ, Log-Concavity, and Unimodality -/

section SubTriArray

/-- Sub-triangular array $\tau_{n,j} = \mathcal{T}_{n+3, j+3}$. -/
def subTriArray (n j : ℕ) : ℕ := triArray (n + 3) (j + 3)

@[simp, grind =]
lemma subTriArray_apply (n j : ℕ) : subTriArray n j = triArray (n + 3) (j + 3) := rfl

/-- Row `n` of the sub-triangular array `subTriArray` as a finite sequence `Fin (n + 1) → ℕ`. -/
def subTriRow (n : ℕ) : Fin (n + 1) → ℕ := fun k ↦ subTriArray n (k.1 + 1)

@[simp, grind =]
lemma subTriRow_apply (n : ℕ) (k : Fin (n + 1)) :
    subTriRow n k = subTriArray n (k.1 + 1) := rfl

/-- Doubling/unit multiplier coefficient $\alpha_j(n)$ (`1` when `j = n + 1`, `2` otherwise). -/
def alphaCoeff (n j : ℕ) : ℕ := if j = n + 1 then 1 else 2

@[simp, grind =]
lemma alphaCoeff_succ (n : ℕ) : alphaCoeff n (n + 1) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma alphaCoeff_of_le {n j : ℕ} (hj : j ≤ n) : alphaCoeff n j = 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

lemma alphaCoeff_le_two (n j : ℕ) : alphaCoeff n j ≤ 2 := by
  rw [alphaCoeff]
  split_ifs <;> omega

/-- Every entry of `subTriArray` on `1 ≤ j ≤ n + 1` is strictly positive. -/
lemma subTriArray_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) : 0 < subTriArray n j :=
  triArray_pos (by omega) (by omega)

/-- Every entry of `subTriRow n` is strictly positive. -/
theorem subTriRow_pos {n : ℕ} (k : Fin (n + 1)) : 0 < subTriRow n k :=
  subTriArray_pos (by omega) (by omega)

/-- Superdiagonal entries of `subTriArray` equal `1`. -/
lemma subTriArray_superdiag (n : ℕ) : subTriArray n (n + 1) = 1 :=
  triArray_superdiag (n + 3)

/-- Diagonal-shift doubling relation `subTriArray n j = 2 * subTriArray (n - 1) (j - 1)` for
`2 ≤ n` and `2 ≤ j ≤ n`. -/
theorem subTriArray_step {n j : ℕ} (hn : 2 ≤ n) (hj1 : 2 ≤ j) (hjn : j ≤ n) :
    subTriArray n j = 2 * subTriArray (n - 1) (j - 1) := by
  rw [subTriArray_apply, subTriArray_apply,
    triArray_col_ge_four (by omega : 4 ≤ j + 3) (by omega : j + 3 ≤ n + 3),
    triArray_col_ge_four (by omega : 4 ≤ j - 1 + 3) (by omega : j - 1 + 3 ≤ n - 1 + 3)]
  have hsub1 : n + 3 - (j + 3) = n - 1 + 3 - (j - 1 + 3) := by omega
  have hpow : 2 ^ (j + 3 - 4) = 2 * 2 ^ (j - 1 + 3 - 4) := by
    rw [show j + 3 - 4 = j - 1 + 3 - 4 + 1 by omega, pow_succ']
  rw [hsub1, hpow]
  ring

/-- Combined scaling relation `subTriArray n j = alphaCoeff n j * subTriArray (n - 1) (j - 1)` for
`2 ≤ n` and `2 ≤ j ≤ n + 1`. -/
theorem subTriArray_eq_alphaCoeff_mul {n j : ℕ} (hn : 2 ≤ n) (hj1 : 2 ≤ j)
    (hjn : j ≤ n + 1) :
    subTriArray n j = alphaCoeff n j * subTriArray (n - 1) (j - 1) := by
  rcases eq_or_lt_of_le hjn with rfl | hj_le
  · rw [alphaCoeff_succ, one_mul, subTriArray_superdiag,
      show n + 1 - 1 = n - 1 + 1 by omega, subTriArray_superdiag]
  · rw [alphaCoeff_of_le (by omega)]
    exact subTriArray_step hn hj1 (by omega)

/-- Every row `subTriRow n` with `2 ≤ n` is log-concave. -/
theorem subTriRow_isLogConcaveFin {n : ℕ} (hn : 2 ≤ n) :
    IsLogConcaveFin (subTriRow n) := by
  have hfirst : ∀ m, 2 ≤ m →
      subTriArray m 1 * subTriArray m 3 ≤ subTriArray m 2 ^ 2 := by
    intro m hm
    rw [subTriArray_apply, subTriArray_apply, subTriArray_apply,
      triArray_col_ge_four (by omega : 4 ≤ 1 + 3) (by omega : 1 + 3 ≤ m + 3),
      triArray_col_ge_four (by omega : 4 ≤ 2 + 3) (by omega : 2 + 3 ≤ m + 3)]
    rcases eq_or_lt_of_le hm with rfl | hm3
    · rw [show 2 + 3 + 1 = 3 + 3 by rfl] at *
      rw [show triArray (2 + 3) (3 + 3) = 1 from triArray_superdiag 5]
      norm_num
    · rw [triArray_col_ge_four (by omega : 4 ≤ 3 + 3) (by omega : 3 + 3 ≤ m + 3)]
      have h1 : m + 3 - (1 + 3) = m - 1 := by omega
      have h2 : m + 3 - (2 + 3) = m - 2 := by omega
      have h3 : m + 3 - (3 + 3) = m - 3 := by omega
      rw [h1, h2, h3, show 1 + 3 - 4 = 0 by rfl, show 2 + 3 - 4 = 1 by rfl,
        show 3 + 3 - 4 = 2 by rfl]
      norm_num
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega]
      nlinarith
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact hfirst 2 le_rfl
  | succ m hm ih =>
    intro k hk
    rcases k with _ | k
    · exact hfirst (m + 1) (by omega)
    · have hk' : k + 2 < m + 1 := by omega
      have hstep := ih k hk'
      rw [subTriRow_apply, subTriRow_apply, subTriRow_apply] at hstep ⊢
      have h0 : subTriArray (m + 1) (k + 1 + 1) = 2 * subTriArray m (k + 1) := by
        simpa only [Nat.add_sub_cancel] using
          subTriArray_step (by omega) (by omega) (by omega : k + 1 + 1 ≤ m + 1)
      have h1 : subTriArray (m + 1) (k + 1 + 1 + 1) = 2 * subTriArray m (k + 1 + 1) := by
        simpa only [Nat.add_sub_cancel] using
          subTriArray_step (by omega) (by omega) (by omega : k + 1 + 1 + 1 ≤ m + 1)
      have h2 : subTriArray (m + 1) (k + 1 + 2 + 1) =
          alphaCoeff (m + 1) (k + 1 + 2 + 1) * subTriArray m (k + 2 + 1) := by
        simpa only [Nat.add_sub_cancel, show k + 1 + 2 + 1 - 1 = k + 2 + 1 by omega] using
          subTriArray_eq_alphaCoeff_mul (by omega) (by omega) (by omega : k + 1 + 2 + 1 ≤ m + 2)
      rw [h0, h1, h2]
      have ha : alphaCoeff (m + 1) (k + 1 + 2 + 1) ≤ 2 := alphaCoeff_le_two _ _
      nlinarith

/-- Every row `subTriRow n` with `2 ≤ n` is unimodal. -/
theorem subTriRow_isUnimodalFin {n : ℕ} (hn : 2 ≤ n) :
    IsUnimodalFin (subTriRow n) := by
  let a : Fin (n + 1) → ℤ := fun k ↦ (subTriRow n k : ℤ)
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ Int.natCast_nonneg _
  have hanoz : HasNoInternalZerosFin a :=
    hasNoInternalZerosFin_of_pos fun k ↦ Int.natCast_pos.mpr (subTriRow_pos k)
  have halc : IsLogConcaveFin a := by
    intro k hk
    dsimp only [a]
    exact_mod_cast subTriRow_isLogConcaveFin hn k hk
  obtain ⟨m, hm⟩ := halc.isUnimodalFin (Nat.succ_pos n) ha0 hanoz
  refine ⟨m, ?_⟩
  rw [isModeOfFin_iff] at hm ⊢
  exact ⟨fun i j hij hjk ↦ Int.ofNat_le.mp (hm.1 i j hij hjk),
    fun i j hki hij ↦ Int.ofNat_le.mp (hm.2 i j hki hij)⟩

/-- For `1 ≤ n`, the main-diagonal index `⟨n - 1, _⟩` is a mode of `subTriRow n`. -/
theorem subTriRow_mode_at_pred {n : ℕ} (hn : 1 ≤ n) :
    IsModeOfFin (subTriRow n) ⟨n - 1, by omega⟩ := by
  refine IsModeOfFin.of_adjacent ?_ ?_
  · intro i hi hik
    rw [Fin.lt_def] at hik
    dsimp only at hik
    rw [subTriRow_apply, subTriRow_apply, subTriArray_apply, subTriArray_apply]
    dsimp only
    exact triArray_mono_le_diag (by omega) (by omega) (by omega) (by omega)
  · intro j hj hkj
    rw [Fin.le_def] at hkj
    dsimp only at hkj
    have hj_is := j.isLt
    have hj_eq : j.1 = n - 1 := by omega
    have hj1' : (⟨j.1 + 1, hj⟩ : Fin (n + 1)).1 + 1 = n + 1 := by dsimp; omega
    have hj' : j.1 + 1 = n := by omega
    rw [subTriRow_apply, subTriRow_apply, hj1', hj', subTriArray_superdiag]
    exact subTriArray_pos (by omega) (by omega)

/-- Every entry of `subTriRow n` (`1 ≤ n`) is bounded above by `subTriArray n n`. -/
theorem subTriRow_le_diag {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    subTriRow n k ≤ subTriArray n n := by
  simpa only [subTriRow_apply, show n - 1 + 1 = n by omega] using
    (subTriRow_mode_at_pred hn).le_mode k

/-- Shifted diagonal equality `subTriArray n n = subTriArray (n + 3) (n - 2)` for `3 ≤ n`. -/
theorem subTriArray_diag_eq {n : ℕ} (hn : 3 ≤ n) :
    subTriArray n n = subTriArray (n + 3) (n - 2) := by
  rw [subTriArray_apply, subTriArray_apply, triArray_diag_eq_five_mul_pow (by omega),
    triArray_col_ge_four (by omega : 4 ≤ n - 2 + 3) (by omega : n - 2 + 3 ≤ n + 3 + 3)]
  have h1 : n + 3 + 3 - (n - 2 + 3) = 5 := by omega
  have h2 : n + 3 - 4 = n - 2 + 3 - 4 + 2 := by omega
  rw [h1, h2, pow_add]
  ring

end SubTriArray

/-! ### 5. Row Sums, Multigraph Degree Sequences, and Deviation Polynomials -/

section RowSumsAndPolynomials

open Polynomial

/-- Sum of row `n` of `triArray`. -/
def triRowSum (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (n + 1), triArray n j

/-- Definitional expansion of `triRowSum`. -/
lemma triRowSum_def (n : ℕ) :
    triRowSum n = ∑ j ∈ Finset.Icc 1 (n + 1), triArray n j := rfl

/-- Equivalence between `triRowSum n` and the `Fin (n + 1)` sum over `triRow n`. -/
lemma triRowSum_eq_sum_fin (n : ℕ) :
    triRowSum n = ∑ k : Fin (n + 1), triRow n k := by
  rw [triRowSum]
  refine (Finset.sum_nbij (fun k : Fin (n + 1) ↦ k.1 + 1) (fun k _ ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega)) (fun j hj ↦ ⟨⟨j - 1, ?_⟩, ?_, ?_⟩)
    (fun _ _ ↦ rfl)).symm
  · have := k.isLt; simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hj; omega
  · exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp; omega

/-- Every row `n` of `triArray` sums to `2 ^ n`. -/
theorem triRowSum_eq_two_pow (n : ℕ) : triRowSum n = 2 ^ n := by
  have hsmall : ∀ m ≤ 4, triRowSum m = 2 ^ m := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp [triRowSum]
    · simp [triRowSum, Finset.sum_Icc_succ_top]
    · rw [triRowSum, show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [triArray_col_one, triArray_two_two, triArray_superdiag]
    · rw [triRowSum, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [triArray_col_one, triArray_col_two, triArray_three_three, triArray_superdiag]
    · rw [triRowSum, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
      simp [triArray_col_one, triArray_col_two, triArray_col_three,
        triArray_col_ge_four (n := 4) (j := 4) le_rfl le_rfl, triArray_superdiag]
  rcases lt_or_ge n 4 with hn4 | hn4
  · exact hsmall n hn4.le
  · induction n, hn4 using Nat.le_induction with
    | base => exact hsmall 4 le_rfl
    | succ m hm ih =>
      have hsplit_next :
          triRowSum (m + 1) =
            triArray (m + 1) 1 + triArray (m + 1) 2 + triArray (m + 1) 3 +
              triArray (m + 1) 4 + (∑ j ∈ Finset.Icc 5 (m + 1), triArray (m + 1) j) +
              triArray (m + 1) (m + 2) := by
        rw [triRowSum]
        have hI : Finset.Icc 1 (m + 2) =
            insert 1 (insert 2 (insert 3 (insert 4 (insert (m + 2) (Finset.Icc 5 (m + 1)))))) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      have hsplit_curr :
          triRowSum m =
            triArray m 1 + triArray m 2 + triArray m 3 +
              (∑ j ∈ Finset.Icc 4 m, triArray m j) + triArray m (m + 1) := by
        rw [triRowSum]
        have hI : Finset.Icc 1 (m + 1) =
            insert 1 (insert 2 (insert 3 (insert (m + 1) (Finset.Icc 4 m)))) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      have hmid : ∑ j ∈ Finset.Icc 5 (m + 1), triArray (m + 1) j =
          2 * ∑ j ∈ Finset.Icc 4 m, triArray m j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun j ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun k hk ↦ ⟨k + 1, ?_, rfl⟩) (fun j hj ↦ ?_)
        · simp only [Finset.mem_Icc] at hj ⊢; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
        · simp only [Finset.mem_Icc] at hj
          rw [triArray_col_ge_four (by omega : 4 ≤ j) (by omega : j ≤ m + 1),
            triArray_col_ge_four (by omega : 4 ≤ j - 1) (by omega : j - 1 ≤ m)]
          have hsub : m + 1 - j = m - (j - 1) := by omega
          have hpow : 2 ^ (j - 4) = 2 * 2 ^ (j - 1 - 4) := by
            rw [← pow_succ', show j - 1 - 4 + 1 = j - 4 by omega]
          rw [hsub, hpow]
          ring
      rw [hsplit_next, hmid, triArray_col_one, triArray_col_two (by omega),
        triArray_col_three (by omega), triArray_col_ge_four le_rfl (by omega), pow_zero, mul_one,
        triArray_superdiag]
      rw [hsplit_curr, triArray_col_one, triArray_col_two (by omega),
        triArray_col_three (by omega), triArray_superdiag] at ih
      rw [pow_succ']
      omega

/-- For `5 ≤ n`, the image of `triRow n` has cardinality `n` (all entries are distinct except
the two boundary `1`s). -/
theorem triRow_card_image_eq {n : ℕ} (hn : 5 ≤ n) :
    (Finset.univ.image (triRow n)).card = n := by
  let f : Fin n → ℕ := fun k ↦ triRow n k.castSucc
  have himg : Finset.univ.image (triRow n) = (Finset.univ : Finset (Fin n)).image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k.castSucc, hk⟩⟩
    rintro ⟨k, rfl⟩
    by_cases hkn : k.1 < n
    · exact ⟨⟨k.1, hkn⟩, rfl⟩
    · have hk_eq : k.1 = n := by have := k.isLt; omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp [triRow_apply, hk_eq, triArray_col_one]
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    dsimp only [f] at hab
    rw [triRow_apply, triRow_apply, Fin.val_castSucc, Fin.val_castSucc] at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (triArray_strictMono_le_diag hn (by omega) (by omega) (by omega)).ne hab
    · exact (triArray_strictMono_le_diag hn (by omega) (by omega) (by omega)).ne hab.symm
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- For `5 ≤ n`, `triRowSum n` equals `2 ^ (Finset.univ.image (triRow n)).card`. -/
theorem triRowSum_eq_two_pow_card_image {n : ℕ} (hn : 5 ≤ n) :
    triRowSum n = 2 ^ (Finset.univ.image (triRow n)).card := by
  rw [triRow_card_image_eq hn, triRowSum_eq_two_pow]

/-- Cumulative sum of rows `0..N` of `triArray` equals `2 ^ (N + 1) - 1`. -/
theorem sum_triRowSum_eq (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), triRowSum m = 2 ^ (N + 1) - 1 := by
  induction N with
  | zero => simp [triRowSum_eq_two_pow]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, triRowSum_eq_two_pow]
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- For every `1 ≤ n`, `triRow n` is the degree sequence of a loopless multigraph. -/
theorem triRow_isMultigraphDegreeSeq {n : ℕ} (hn : 1 ≤ n) :
    Graph.IsMultigraphDegreeSeq (triRow n) := by
  rw [Graph.isMultigraphDegreeSeq_iff, ← triRowSum_eq_sum_fin, triRowSum_eq_two_pow]
  refine ⟨⟨2 ^ (n - 1), ?_⟩, fun v ↦ ?_⟩
  · rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hn]
  · refine (Nat.mul_le_mul_left 2 (triRow_le_diag hn v)).trans ?_
    rcases lt_or_ge n 4 with hn4 | hn4
    · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl <;> norm_num
    · rw [triArray_diag_eq_five_mul_pow hn4, show n = n - 4 + 4 by omega, pow_add]
      norm_num [Nat.mul_assoc]
      omega

/-- Row generating polynomial $p^{(n)}_{\mathcal{T}}(X) = \sum_{j=1}^{n+1} \mathcal{T}_{n,j}
X^{j-1} \in \mathbb{R}[X]$. -/
noncomputable def triPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 (n + 1), (triArray n j : ℝ) • X ^ (j - 1)

/-- Deviation polynomial $q^{(n)}(X) = p^{(n)}_{\mathcal{T}}(X) - (X + 1)^n \in \mathbb{R}[X]$. -/
noncomputable def devPoly (n : ℕ) : ℝ[X] :=
  triPoly n - (X + 1) ^ n

/-- Coefficient formula for `triPoly n`. -/
lemma triPoly_coeff (n k : ℕ) : (triPoly n).coeff k = (triArray n (k + 1) : ℝ) := by
  rw [triPoly, finsetSum_coeff]
  have hsmul : ∀ j : ℕ, (triArray n j : ℝ) • (X : ℝ[X]) ^ (j - 1) =
      C (triArray n j : ℝ) * X ^ (j - 1) := fun j ↦ by ext m; simp
  simp_rw [hsmul, coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · have hmem : k + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · intro habs; exact absurd hmem habs
  · rw [Finset.sum_eq_zero, triArray_of_gt_succ (by omega), Nat.cast_zero]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Coefficient formula for `devPoly n`. -/
lemma devPoly_coeff (n k : ℕ) :
    (devPoly n).coeff k = (triArray n (k + 1) : ℝ) - (n.choose k : ℝ) := by
  rw [devPoly, coeff_sub, triPoly_coeff]
  congr 1
  rw [add_pow, finsetSum_coeff]
  simp_rw [one_pow, mul_one, show ∀ i : ℕ, (X : ℝ[X]) ^ i * (n.choose i : ℝ[X]) =
      C (n.choose i : ℝ) * X ^ i from fun i ↦ by rw [mul_comm, ← C_eq_natCast],
    coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- For `n ≤ 3`, `triPoly n` coincides with `(X + 1) ^ n`, so `devPoly n = 0`. -/
theorem devPoly_eq_zero_of_le_three {n : ℕ} (hn : n ≤ 3) : devPoly n = 0 := by
  ext k
  rw [devPoly_coeff, coeff_zero, sub_eq_zero]
  congr 1
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [triArray_superdiag]
    · rw [triArray_of_gt_succ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ 1 < k) with rfl | rfl | hk
    · simp [triArray_col_one]
    · simp [triArray_superdiag]
    · rw [triArray_of_gt_succ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k) with rfl | rfl | rfl | hk
    · simp [triArray_col_one]
    · simp [triArray_col_two]
    · simp [triArray_superdiag]
    · rw [triArray_of_gt_succ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k) with
      rfl | rfl | rfl | rfl | hk
    · simp [triArray_col_one]
    · simp [triArray_col_two]
    · simp [triArray_col_three]
    · simp [triArray_superdiag]
    · rw [triArray_of_gt_succ (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- For `4 ≤ n`, `triArray n n > n`, yielding nonzero `(n - 1)`-st coefficient of `devPoly n`. -/
private lemma four_le_choose_lt_diag {n : ℕ} (hn : 4 ≤ n) :
    n.choose (n - 1) < triArray n n := by
  rw [Nat.choose_symm (by omega), Nat.choose_one_right, triArray_diag_eq_five_mul_pow hn]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 4 = m - 4 + 1 by omega, pow_succ']
    omega

/-- For `4 ≤ n`, `devPoly n` has degree `n - 1`. -/
theorem devPoly_natDegree_eq {n : ℕ} (hn : 4 ≤ n) : (devPoly n).natDegree = n - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [devPoly_coeff]
    rcases eq_or_lt_of_le (by omega : n ≤ k) with rfl | hkgt
    · rw [triArray_superdiag, Nat.choose_self, Nat.cast_one, sub_self]
    · rw [triArray_of_gt_succ (by omega), Nat.choose_eq_zero_of_lt hkgt, Nat.cast_zero, sub_zero]
  · rw [devPoly_coeff, show n - 1 + 1 = n by omega]
    have hlt : n.choose (n - 1) < triArray n n := four_le_choose_lt_diag hn
    exact sub_ne_zero.mpr (by exact_mod_cast hlt.ne')

/-- For `4 ≤ n`, `devPoly n` is nonzero. -/
theorem devPoly_ne_zero_of_four_le {n : ℕ} (hn : 4 ≤ n) : devPoly n ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 1)) h0
  rw [coeff_zero, devPoly_coeff, show n - 1 + 1 = n by omega] at hcoeff
  have hlt : n.choose (n - 1) < triArray n n := four_le_choose_lt_diag hn
  exact (sub_ne_zero.mpr (by exact_mod_cast hlt.ne')) hcoeff

/-- The coefficients of `devPoly n` sum to zero for every `n`. -/
theorem devPoly_coeff_sum_eq_zero (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (devPoly n).coeff k = 0 := by
  simp_rw [devPoly_coeff, Finset.sum_sub_distrib]
  have htri : ∑ k ∈ Finset.range (n + 1), (triArray n (k + 1) : ℝ) = (2 ^ n : ℝ) := by
    have hbij : ∑ k ∈ Finset.range (n + 1), triArray n (k + 1) = triRowSum n := by
      rw [triRowSum]
      refine Finset.sum_nbij (fun k ↦ k + 1) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ by dsimp at h; omega) (fun j hj ↦ ⟨j - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hj; simp only [Finset.mem_coe,
          Finset.mem_range]; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp; omega
    rw [← Nat.cast_sum, hbij, triRowSum_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 ^ n : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [htri, hbin, sub_self]

/-- Evaluation of `devPoly n` at `1` equals `0` for every `n`. -/
theorem devPoly_eval_one (n : ℕ) : (devPoly n).eval 1 = 0 := by
  rw [devPoly, eval_sub, triPoly]
  simp only [eval_finsetSum, eval_smul, eval_pow, eval_X, one_pow, smul_eq_mul, mul_one,
    eval_add, eval_one]
  rw [← Nat.cast_sum, ← triRowSum, triRowSum_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  norm_num [sub_self]

end RowSumsAndPolynomials

/-! ### 6. Scaled and Normalized Arrays T^(y) and T^(1) -/

section ScaledArrays

/-- Scaled triangular array $\mathcal{T}^{(y)}_{n,j} = (y / 2)^n \mathcal{T}_{n,j}$. -/
noncomputable def scaledTriArray (y : ℝ) (n j : ℕ) : ℝ :=
  (y / 2) ^ n * (triArray n j : ℝ)

/-- Definitional expansion of `scaledTriArray`. -/
lemma scaledTriArray_def (y : ℝ) (n j : ℕ) :
    scaledTriArray y n j = (y / 2) ^ n * (triArray n j : ℝ) := rfl

/-- Probability-normalized triangular array $\mathcal{T}^{(1)}_{n,j} = 2^{-n} \mathcal{T}_{n,j}$. -/
noncomputable def probTriArray (n j : ℕ) : ℝ := scaledTriArray 1 n j

/-- Definitional expansion of `probTriArray`. -/
lemma probTriArray_def (n j : ℕ) : probTriArray n j = scaledTriArray 1 n j := rfl

/-- Positivity of `scaledTriArray y n j` for `0 < y` and `1 ≤ j ≤ n + 1`. -/
lemma scaledTriArray_pos {y : ℝ} (hy : 0 < y) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) :
    0 < scaledTriArray y n j := by
  rw [scaledTriArray]
  have htri : (0 : ℝ) < (triArray n j : ℝ) := by exact_mod_cast triArray_pos hj1 hjn
  positivity

/-- Row `n` of `scaledTriArray y` sums to `y ^ n`. -/
theorem scaledTriArray_sum_eq (y : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), scaledTriArray y n j = y ^ n := by
  simp_rw [scaledTriArray, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [← triRowSum, triRowSum_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  ring

/-- Expression of `probTriArray n j` as `(triArray n j : ℝ) / 2 ^ n`. -/
lemma probTriArray_eq_div_two_pow (n j : ℕ) :
    probTriArray n j = (triArray n j : ℝ) / 2 ^ n := by
  rw [probTriArray, scaledTriArray, one_div, inv_pow, mul_comm, div_eq_mul_inv]

/-- Positivity of `probTriArray n j` on `1 ≤ j ≤ n + 1`. -/
lemma probTriArray_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) : 0 < probTriArray n j :=
  scaledTriArray_pos zero_lt_one hj1 hjn

/-- Every row `n` of `probTriArray` sums to `1`. -/
theorem probTriArray_sum_eq_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), probTriArray n j = 1 := by
  change ∑ j ∈ Finset.Icc 1 (n + 1), scaledTriArray 1 n j = 1
  simpa only [one_pow] using scaledTriArray_sum_eq 1 n

/-- Zero-column vanishing of `probTriArray`. -/
lemma probTriArray_zero_col (n : ℕ) : probTriArray n 0 = 0 := by
  rw [probTriArray_eq_div_two_pow, triArray_zero_col, Nat.cast_zero, zero_div]

/-- Vanishing of `probTriArray` strictly above the superdiagonal `j > n + 1`. -/
lemma probTriArray_of_gt_succ {n j : ℕ} (hj : n + 1 < j) : probTriArray n j = 0 := by
  rw [probTriArray_eq_div_two_pow, triArray_of_gt_succ hj, Nat.cast_zero, zero_div]

/-- Superdiagonal entries of `probTriArray` equal `1 / 2 ^ n`. -/
lemma probTriArray_superdiag (n : ℕ) : probTriArray n (n + 1) = (1 : ℝ) / 2 ^ n := by
  rw [probTriArray_eq_div_two_pow, triArray_superdiag, Nat.cast_one]

/-- Diagonal-peak bound: `probTriArray n j ≤ probTriArray n n` for `1 ≤ n` and `1 ≤ j ≤ n + 1`. -/
lemma probTriArray_le_diag {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) :
    probTriArray n j ≤ probTriArray n n := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases eq_or_lt_of_le hjn with rfl | hj_le
  · rw [triArray_superdiag]
    exact_mod_cast triArray_pos hn (by omega)
  · exact_mod_cast triArray_mono_le_diag hn hj1 (by omega) (by omega)

/-- Row monotonicity up to the diagonal for `probTriArray`. -/
lemma probTriArray_mono_le_diag {n j₁ j₂ : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂)
    (h2 : j₂ ≤ n) : probTriArray n j₁ ≤ probTriArray n j₂ := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast triArray_mono_le_diag hn h1 h12 h2)
    (by positivity)

/-- Column-decay inequality `probTriArray n j < probTriArray (n - 1) j` for `1 ≤ n` and
`1 ≤ j ≤ n - 1`. -/
lemma probTriArray_lt_prev {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    probTriArray n j < probTriArray (n - 1) j := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow]
  have hlt : (triArray n j : ℝ) < 2 * (triArray (n - 1) j : ℝ) := by
    exact_mod_cast triArray_lt_two_mul hn hj1 hjn
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  nlinarith

/-- Column comparison `probTriArray n j < 2 * probTriArray (n - 1) j` for `1 ≤ n` and
`1 ≤ j ≤ n - 1`. -/
lemma probTriArray_lt_two_mul {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    probTriArray n j < 2 * probTriArray (n - 1) j := by
  have hpos : 0 < probTriArray (n - 1) j := probTriArray_pos hj1 (by omega)
  exact (probTriArray_lt_prev hn hj1 hjn).trans (by linarith)

/-- Stationary diagonal value `probTriArray n n = probTriArray (n - 1) (n - 1)` for `5 ≤ n`. -/
lemma probTriArray_diag_eq_prev {n : ℕ} (hn : 5 ≤ n) :
    probTriArray n n = probTriArray (n - 1) (n - 1) := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow, triArray_diag_eq_two_mul hn,
    Nat.cast_mul, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp

/-- Wave-shift invariance `probTriArray n j = probTriArray (n - 1) (j - 1)` for `5 ≤ n` and
`5 ≤ j ≤ n`. -/
lemma probTriArray_step_eq_prev {n j : ℕ} (hn : 5 ≤ n) (hj5 : 5 ≤ j) (hjn : j ≤ n) :
    probTriArray n j = probTriArray (n - 1) (j - 1) := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow,
    triArray_col_ge_four (by omega : 4 ≤ j) hjn,
    triArray_col_ge_four (by omega : 4 ≤ j - 1) (by omega : j - 1 ≤ n - 1)]
  have hsub : n - 1 - (j - 1) = n - j := by omega
  have hpowj : (2 : ℝ) ^ (j - 4) = 2 * (2 : ℝ) ^ (j - 1 - 4) := by
    rw [← pow_succ', show j - 1 - 4 + 1 = j - 4 by omega]
  have hpown : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hsub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpowj, hpown]
  push_cast
  field_simp

/-- Closed form for normalized probabilities `probTriArray n j` on `4 ≤ j ≤ n`. -/
theorem probTriArray_closedForm {n j : ℕ} (hj4 : 4 ≤ j) (hjn : j ≤ n) :
    probTriArray n j = (5 + 3 * (n - j) : ℝ) / 2 ^ (n - j + 4) := by
  rw [probTriArray_eq_div_two_pow, triArray_col_ge_four hj4 hjn]
  have hpown : (2 : ℝ) ^ n = (2 : ℝ) ^ (j - 4) * (2 : ℝ) ^ (n - j + 4) := by
    rw [← pow_add, show j - 4 + (n - j + 4) = n by omega]
  push_cast
  rw [Nat.cast_sub hjn, hpown]
  field_simp

end ScaledArrays

end Papers.arxiv_2608_03956
