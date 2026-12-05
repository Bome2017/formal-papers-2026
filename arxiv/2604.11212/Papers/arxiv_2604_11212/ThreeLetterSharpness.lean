module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.ExteriorOrderBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Letter Sharpness, Example 5.4, and Counterexample to Literal `\label{theoremRankr}`
Formalizes the 3-letter tightness construction (`soficMeasures.tex:769–840`), Example 5.4
(`\label{figureSharp}`, `n = 5`), and `theoremRankr_counterexample` (`soficMeasures.tex:751–754`)
from *Sofic measures* (`arXiv:2604.11212` v2), under standard Lean axioms only. -/

public section
noncomputable section
namespace Papers.arxiv_2604_11212
open MeasureTheory SymbolicDynamics.FullShift TauCeti.LinearRepresentation

/-! ### 1. Three-Letter Sharpness Linear Representation & Deterministic Step -/
/-- Transition scaling coefficient `κ_i` (`1` at 1-based state `⌊n/2⌋`, `1/2` elsewhere). -/
@[expose] def sharpThreeKappa (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 + 1 = n / 2 then 1 else 1 / 2
@[simp] theorem sharpThreeKappa_apply (n : ℕ) (i : Fin n) :
    sharpThreeKappa n i = if i.1 + 1 = n / 2 then 1 else 1 / 2 := rfl
theorem sharpThreeKappa_pos (n : ℕ) (i : Fin n) : 0 < sharpThreeKappa n i := by
  rw [sharpThreeKappa_apply]; split_ifs <;> norm_num
/-- Transition matrices `φ(a)`, `φ(b)`, `φ(c)` over `Fin 3` (`0 = a, 1 = b, 2 = c`). -/
@[expose] def sharpThreeTransition (n : ℕ) : Fin 3 → Matrix (Fin n) (Fin n) ℝ
  | 0 => Matrix.of fun i j ↦ if i.1 + 1 = j.1 then sharpThreeKappa n i else 0
  | 1 => Matrix.of fun i j ↦
      if (n / 2 < i.1 + 1 ∧ i.1 + 1 < n ∧ i.1 + 1 = j.1) ∨ (i.1 + 1 = n ∧ j.1 = 0)
      then sharpThreeKappa n i else 0
  | 2 => Matrix.of fun i j ↦
      if (i.1 + 1 < n / 2 ∧ i.1 + 2 = j.1) ∨ (i.1 + 1 = n ∧ j.1 = 0)
      then sharpThreeKappa n i else 0
@[simp] theorem sharpThreeTransition_zero (n : ℕ) (i j : Fin n) :
    sharpThreeTransition n 0 i j = if i.1 + 1 = j.1 then sharpThreeKappa n i else 0 := rfl
@[simp] theorem sharpThreeTransition_one (n : ℕ) (i j : Fin n) :
    sharpThreeTransition n 1 i j =
      if (n / 2 < i.1 + 1 ∧ i.1 + 1 < n ∧ i.1 + 1 = j.1) ∨ (i.1 + 1 = n ∧ j.1 = 0)
      then sharpThreeKappa n i else 0 := rfl
@[simp] theorem sharpThreeTransition_two (n : ℕ) (i j : Fin n) :
    sharpThreeTransition n 2 i j =
      if (i.1 + 1 < n / 2 ∧ i.1 + 2 = j.1) ∨ (i.1 + 1 = n ∧ j.1 = 0)
      then sharpThreeKappa n i else 0 := rfl
/-- Unnormalized stationary left eigenvector `λ_i` (`2 + (-1/2)^i.1` or `3`). -/
@[expose] def sharpThreeUnnormVec (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 + 1 ≤ n / 2 then 2 + (-1 / 2 : ℝ) ^ i.1 else 3
@[simp] theorem sharpThreeUnnormVec_apply (n : ℕ) (i : Fin n) : sharpThreeUnnormVec n i =
    if i.1 + 1 ≤ n / 2 then 2 + (-1 / 2 : ℝ) ^ i.1 else 3 := rfl
theorem sharpThreeUnnormVec_pos (n : ℕ) (i : Fin n) : 0 < sharpThreeUnnormVec n i := by
  rw [sharpThreeUnnormVec_apply]; split_ifs
  · linarith [neg_le_of_abs_le ((abs_pow (-1 / 2 : ℝ) i.1).trans_le
      (pow_le_one₀ (abs_nonneg _) (by norm_num : |(-1 / 2 : ℝ)| ≤ 1)))]
  · norm_num
/-- Normalized `n`-dimensional linear representation `(λ / ‖λ‖₁, φ, 1)` on `Fin 3`. -/
@[expose] def sharpThreeRep (n : ℕ) : TauCeti.LinearRepresentation (Fin 3) (Fin n) ℝ where
  init := fun i ↦ sharpThreeUnnormVec n i / ∑ j : Fin n, sharpThreeUnnormVec n j
  transition := sharpThreeTransition n; final := fun _ ↦ 1
@[simp] theorem sharpThreeRep_init (n : ℕ) (i : Fin n) : (sharpThreeRep n).init i =
    sharpThreeUnnormVec n i / ∑ j : Fin n, sharpThreeUnnormVec n j := rfl
@[simp] theorem sharpThreeRep_transition (n : ℕ) :
    (sharpThreeRep n).transition = sharpThreeTransition n := rfl
@[simp] theorem sharpThreeRep_final (n : ℕ) (i : Fin n) : (sharpThreeRep n).final i = 1 := rfl
/-- Deterministic single-letter step on `Fin n` associated with `sharpThreeTransition n`. -/
@[expose] def sharpThreeStep (n : ℕ) : Fin 3 → Fin n → Option (Fin n)
  | 0, i => if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none
  | 1, i => if h : n / 2 < i.1 + 1 ∧ i.1 + 1 < n then some ⟨i.1 + 1, h.2⟩
      else if i.1 + 1 = n then some ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ else none
  | 2, i => if h : i.1 + 1 < n / 2 then some ⟨i.1 + 2, by have := i.isLt; omega⟩
      else if i.1 + 1 = n then some ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ else none
/-- Iterated deterministic transition along a word `w : List (Fin 3)`. -/
@[expose] def sharpThreeRun (n : ℕ) : List (Fin 3) → Fin n → Option (Fin n)
  | [], i => some i
  | x :: w, i => (sharpThreeStep n x i).bind (sharpThreeRun n w)
@[simp] theorem sharpThreeRun_nil (n : ℕ) (i : Fin n) : sharpThreeRun n [] i = some i := rfl
@[simp] theorem sharpThreeRun_cons (n : ℕ) (x : Fin 3) (w : List (Fin 3)) (i : Fin n) :
    sharpThreeRun n (x :: w) i = (sharpThreeStep n x i).bind (sharpThreeRun n w) := rfl
theorem sharpThreeRun_singleton (n : ℕ) (x : Fin 3) (i : Fin n) :
    sharpThreeRun n [x] i = sharpThreeStep n x i := by
  simp only [sharpThreeRun_cons]; cases sharpThreeStep n x i <;> rfl
theorem sharpThreeRun_append (n : ℕ) (u v : List (Fin 3)) (i : Fin n) :
    sharpThreeRun n (u ++ v) i = (sharpThreeRun n u i).bind (sharpThreeRun n v) := by
  induction u generalizing i with | nil => simp | cons x u ih =>
    simp only [List.cons_append, sharpThreeRun_cons]; cases sharpThreeStep n x i <;> simp [ih]
theorem sharpThreeTransition_eq_ite_step (n : ℕ) (x : Fin 3) (i j : Fin n) :
    sharpThreeTransition n x i j =
      if sharpThreeStep n x i = some j then sharpThreeKappa n i else 0 := by
  fin_cases x <;> dsimp [sharpThreeTransition, sharpThreeStep] <;>
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma sum_fin_single {n : ℕ} (a : Fin n) (f : Fin n → ℝ) (h : ∀ i, i ≠ a → f i = 0) :
    (∑ i : Fin n, f i) = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ h i hi) fun hm ↦ absurd (Finset.mem_univ a) hm

theorem sharpThreeMatrixWord_pos_and_zero (n : ℕ) (w : List (Fin 3)) (i j : Fin n) :
    (sharpThreeRun n w i = some j → 0 < (sharpThreeRep n).matrixWord w i j) ∧
      (sharpThreeRun n w i ≠ some j → (sharpThreeRep n).matrixWord w i j = 0) := by
  induction w generalizing i with
  | nil => simp only [sharpThreeRun_nil, matrixWord_nil, Matrix.one_apply, Option.some.injEq]
           exact ⟨fun h ↦ by simp [h],
             fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd (congrArg some h') h⟩
  | cons x w ih =>
    simp only [sharpThreeRun_cons, matrixWord_cons, Matrix.mul_apply, sharpThreeRep_transition]
    simp_rw [sharpThreeTransition_eq_ite_step]; cases hstep : sharpThreeStep n x i with
    | none => simp
    | some k₀ =>
      rw [show (∑ k : Fin n, (if some k₀ = some k then sharpThreeKappa n i else 0) *
          (sharpThreeRep n).matrixWord w k j) = sharpThreeKappa n i *
          (sharpThreeRep n).matrixWord w k₀ j by
        rw [sum_fin_single k₀ _ (fun k hk ↦ by simp [Ne.symm hk])]; simp, Option.bind_some]
      exact ⟨fun h ↦ mul_pos (sharpThreeKappa_pos n i) ((ih k₀).1 h),
        fun h ↦ by rw [(ih k₀).2 h, mul_zero]⟩

theorem sharpThreeMatrixWord_pos_iff (n : ℕ) (w : List (Fin 3)) (i j : Fin n) :
    0 < (sharpThreeRep n).matrixWord w i j ↔ sharpThreeRun n w i = some j :=
  ⟨fun hp ↦ by_contra fun hn ↦ lt_irrefl 0
    ((sharpThreeMatrixWord_pos_and_zero n w i j).2 hn ▸ hp),
    (sharpThreeMatrixWord_pos_and_zero n w i j).1⟩

/-! ### 2. Stochastic Presentation, Minimality, and Irreducible Sofic Realization -/
private lemma unnorm_sum_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ∑ j : Fin n, sharpThreeUnnormVec n j :=
  Finset.sum_pos (fun j _ ↦ sharpThreeUnnormVec_pos n j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
theorem sharpThreeRep_init_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : 0 < (sharpThreeRep n).init i :=
  div_pos (sharpThreeUnnormVec_pos n i) (unnorm_sum_pos hn)
private lemma trans_row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ x : Fin 3, ∑ j : Fin n, sharpThreeTransition n x i j = 1 := by
  have hx : ∀ x : Fin 3, ∑ j : Fin n, sharpThreeTransition n x i j =
      if (sharpThreeStep n x i).isSome then sharpThreeKappa n i else 0 := fun x ↦ by
    simp_rw [sharpThreeTransition_eq_ite_step]; cases sharpThreeStep n x i with
    | none => simp | some j₀ => rw [sum_fin_single j₀ _ (fun j hj ↦ by simp [Ne.symm hj])]; simp
  rw [Fin.sum_univ_three, hx 0, hx 1, hx 2]; dsimp [sharpThreeStep, sharpThreeKappa]
  by_cases hlt_n : i.1 + 1 < n
  · rcases Nat.lt_trichotomy (i.1 + 1) (n / 2) with hlt | heq | hgt
    · simp [hlt_n, hlt, show ¬ n / 2 < i.1 + 1 by omega, show i.1 + 1 ≠ n / 2 by omega,
        show i.1 + 1 ≠ n by omega]; norm_num
    · simp [heq, show n / 2 < n by omega, show n / 2 ≠ n by omega]
    · simp [hlt_n, hgt, show ¬ i.1 + 1 < n / 2 by omega, show i.1 + 1 ≠ n / 2 by omega,
        show i.1 + 1 ≠ n by omega]; norm_num
  · simp [show i.1 + 1 = n by have := i.isLt; omega, show ¬ n < n / 2 by omega,
      show n ≠ n / 2 by omega]; norm_num
private lemma unnorm_stationary {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ∑ i : Fin n, sharpThreeUnnormVec n i *
        (∑ x : Fin 3, sharpThreeTransition n x) i j = sharpThreeUnnormVec n j := by
  simp only [Matrix.sum_apply, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib]
  have hne : ∀ {m : ℕ} {hm : m < n} {i : Fin n}, i ≠ ⟨m, hm⟩ → i.1 ≠ m :=
    fun h heq ↦ h (Fin.ext heq)
  rcases hjn : j.1 with _ | k
  · have h12 : ∀ x : Fin 3, x = 1 ∨ x = 2 → (∑ i : Fin n, sharpThreeUnnormVec n i *
        sharpThreeTransition n x i j) = 3 / 2 := fun x hx ↦ by
      rw [sum_fin_single (⟨n - 1, by omega⟩ : Fin n) _ fun i hi ↦ by
        rcases hx with rfl | rfl <;> simp [hjn, show i.1 + 1 ≠ n by have := hne hi; omega]]
      rcases hx with rfl | rfl <;> simp [sharpThreeUnnormVec, sharpThreeKappa, hjn,
        show n - 1 + 1 = n by omega, show ¬ n ≤ n / 2 by omega, show n ≠ n / 2 by omega] <;>
        norm_num
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [hjn], h12 1 (Or.inl rfl), h12 2 (Or.inr rfl)]
    simp [sharpThreeUnnormVec, hjn, show 1 ≤ n / 2 by omega]; norm_num
  · rcases k with _ | k
    · rw [sum_fin_single (⟨0, by omega⟩ : Fin n) _ (fun i hi ↦ by simp [hjn, hne hi]),
        Finset.sum_eq_zero fun i _ ↦ by
          have h01 : ¬ ((n / 2 < i.1 + 1 ∧ i.1 + 1 < n ∧ i.1 + 1 = 1) ∨
              (i.1 + 1 = n ∧ (0 + 1 : ℕ) = 0)) := by omega
          rw [sharpThreeTransition_one, hjn, ite_eq_right_iff.mpr fun h ↦ absurd h h01, mul_zero],
        Finset.sum_eq_zero fun i _ ↦ by simp [hjn]]
      simp only [sharpThreeTransition_zero, sharpThreeKappa_apply, sharpThreeUnnormVec_apply, hjn,
        show 1 ≤ n / 2 by omega, ↓reduceIte, pow_zero, add_zero]
      by_cases hn2 : n / 2 = 1 <;> [simp [hn2]; simp [Ne.symm hn2, show 2 ≤ n / 2 by omega]] <;>
        norm_num
    · have hk2 : k + 2 < n := by have := j.isLt; omega
      rw [sum_fin_single (⟨k + 1, by omega⟩ : Fin n) _ (fun i hi ↦ by simp [hjn, hne hi]),
        sum_fin_single (⟨k + 1, by omega⟩ : Fin n) _ (fun i hi ↦ by simp [hjn, hne hi]),
        sum_fin_single (⟨k, by omega⟩ : Fin n) _ (fun i hi ↦ by simp [hjn, hne hi])]
      simp only [sharpThreeTransition_zero, sharpThreeTransition_one, sharpThreeTransition_two,
        sharpThreeUnnormVec_apply, sharpThreeKappa_apply, hjn, hk2,
        show ¬ (k + 1 + 1 = n ∧ k + 1 + 1 = 0) by omega,
        show ¬ (k + 1 = n ∧ k + 1 + 1 = 0) by omega]
      rcases Nat.lt_trichotomy (k + 2) (n / 2) with hlt | heq | hgt
      · simp [show k + 1 < n / 2 by omega, show k + 1 ≤ n / 2 by omega,
          show k + 2 ≤ n / 2 by omega, show k + 2 + 1 ≤ n / 2 by omega,
          show k + 1 ≠ n / 2 by omega, show k + 2 ≠ n / 2 by omega,
          show ¬ n / 2 < k + 2 by omega, pow_succ]; ring
      · simp [heq, show k + 1 < n / 2 by omega, show k + 1 ≤ n / 2 by omega,
          show k + 1 ≠ n / 2 by omega, pow_succ]; ring
      · simp [hgt, show ¬ k + 1 < n / 2 by omega, show ¬ k + 2 ≤ n / 2 by omega,
          show ¬ k + 2 + 1 ≤ n / 2 by omega, show k + 2 ≠ n / 2 by omega]; norm_num

/-- For `2 ≤ n`, `sharpThreeRep n` is a stochastic linear presentation. -/
theorem sharpThreeRep_isStochasticPresentation {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticPresentation (sharpThreeRep n) := by
  refine ⟨⟨fun i ↦ (sharpThreeRep_init_pos hn i).le, fun x i j ↦ ?_, fun _ ↦ zero_le_one⟩,
    ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ (sharpThreeRep_init_pos hn i).le, ?_⟩, fun _ ↦ rfl, ?_⟩
  · rw [sharpThreeRep_transition, sharpThreeTransition_eq_ite_step]
    split_ifs <;> [exact (sharpThreeKappa_pos n i).le; rfl]
  · rw [sharpThreeRep_transition, Matrix.sum_apply]; exact Finset.sum_nonneg fun x _ ↦ by
      rw [sharpThreeTransition_eq_ite_step]; split_ifs <;> [exact (sharpThreeKappa_pos n i).le; rfl]
  · simp only [sharpThreeRep_transition, Matrix.sum_apply]; rw [Finset.sum_comm]
    exact trans_row_sum hn i
  · simp only [sharpThreeRep_init, ← Finset.sum_div]; exact div_self (unnorm_sum_pos hn).ne'
  · ext j; simp only [Matrix.vecMul, dotProduct, sharpThreeRep_init, sharpThreeRep_transition,
      div_mul_eq_mul_div, ← Finset.sum_div]; rw [unnorm_stationary hn j]

private lemma evalVec_rep0 {n : ℕ} (hn : 2 ≤ n) : ∀ (k : ℕ) (j : Fin n),
    (j.1 < k → (sharpThreeRep n).evalVec (List.replicate k 0) j = 0) ∧
      (k ≤ j.1 → 0 < (sharpThreeRep n).evalVec (List.replicate k 0) j)
  | 0, j => ⟨fun h ↦ by omega, fun _ ↦ sharpThreeRep_init_pos hn j⟩
  | k + 1, j => by
    rw [List.replicate_succ', evalVec_append_vecMul, matrixWord_singleton, sharpThreeRep_transition]
    simp only [Matrix.vecMul, dotProduct, sharpThreeTransition_zero]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · simp [hj0]
    · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      rw [sum_fin_single i₀ _ (fun i hi ↦ by simp [show i.1 + 1 ≠ j.1 from fun h ↦
        hi (Fin.ext (by dsimp [i₀]; omega))]), show i₀.1 + 1 = j.1 by dsimp [i₀]; omega,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; have ih := evalVec_rep0 hn k i₀
      exact ⟨fun hlt ↦ by rw [ih.1 (by dsimp [i₀]; omega), zero_mul],
        fun hle ↦ mul_pos (ih.2 (by dsimp [i₀]; omega)) (sharpThreeKappa_pos n _)⟩
private lemma colVec_rep0 {n : ℕ} (hn : 2 ≤ n) : ∀ (k : ℕ) (i : Fin n),
    (n ≤ i.1 + k → colVec (sharpThreeRep n) (List.replicate k 0) i = 0) ∧
      (i.1 + k < n → 0 < colVec (sharpThreeRep n) (List.replicate k 0) i)
  | 0, i => by simp only [List.replicate_zero, colVec_nil, sharpThreeRep_final, add_zero]
               exact ⟨fun h ↦ absurd i.isLt (not_lt.mpr h), fun _ ↦ one_pos⟩
  | k + 1, i => by
    rw [List.replicate_succ, colVec_cons, sharpThreeRep_transition]
    simp only [Matrix.mulVec, dotProduct, sharpThreeTransition_zero]; by_cases hi : i.1 + 1 < n
    · rw [sum_fin_single ⟨i.1 + 1, hi⟩ _ (fun j hj ↦ by
        simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)])]
      simp only [↓reduceIte]; have ih := colVec_rep0 hn k ⟨i.1 + 1, hi⟩
      exact ⟨fun hge ↦ by rw [ih.1 (by dsimp; omega), mul_zero],
        fun hlt ↦ mul_pos (sharpThreeKappa_pos n i) (ih.2 (by dsimp; omega))⟩
    · rw [Finset.sum_eq_zero fun (j : Fin n) _ ↦ by
        simp [show i.1 + 1 ≠ j.1 by have := j.isLt; omega]]
      exact ⟨fun _ ↦ rfl, fun hlt ↦ by omega⟩
private lemma span_top_tri {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) (r : Fin n → ℕ)
    (hr : Function.Injective r)
    (hvec : ∀ i : Fin n, ∃ v ∈ S, 0 < v i ∧ ∀ j : Fin n, r i < r j → v j = 0) : S = ⊤ := by
  have hsingle : ∀ d : ℕ, ∀ i : Fin n, r i = d → Pi.single i (1 : ℝ) ∈ S := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro i hd; obtain ⟨v, hvS, hvi, hv0⟩ := hvec i
      let elim := ∑ j ∈ Finset.univ.filter (fun j ↦ r j < r i), v j • Pi.single j (1 : ℝ)
      have hdiff : v - elim = v i • Pi.single i (1 : ℝ) := by
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, elim, Finset.sum_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Nat.lt_trichotomy (r k) (r i) with hlt | heq | hgt
        · simp [hlt, show k ≠ i from fun h ↦ by subst h; omega]
        · rw [hr heq]; simp
        · simp [show ¬ r k < r i by omega, show k ≠ i from fun h ↦ by subst h; omega, hv0 k hgt]
      rw [show Pi.single i (1 : ℝ) = (v i)⁻¹ • (v - elim) by
        rw [hdiff, smul_smul, inv_mul_cancel₀ hvi.ne', one_smul]]
      exact S.smul_mem _ (S.sub_mem hvS (Submodule.sum_mem S fun j hj ↦
        S.smul_mem (v j) (ih _ ((Finset.mem_filter.mp hj).2.trans_eq hd) j rfl)))
  rw [eq_top_iff]; intro x _; rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply]]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (x i) (hsingle _ i rfl)

/-- For `2 ≤ n`, `sharpThreeRep n` is reduced (minimal). -/
theorem sharpThreeRep_isReduced {n : ℕ} (hn : 2 ≤ n) : IsReducedRep (sharpThreeRep n) := by
  refine ⟨span_top_tri _ (fun i ↦ n - 1 - i.1)
      (fun i j h ↦ Fin.ext (by dsimp at h; have := i.isLt; have := j.isLt; omega)) fun i ↦ ?_,
    span_top_tri _ (fun i ↦ i.1) (fun i j h ↦ Fin.ext h) fun i ↦ ?_⟩
  · exact ⟨_, Submodule.subset_span ⟨_, rfl⟩, (evalVec_rep0 hn i.1 i).2 le_rfl, fun j hj ↦
      (evalVec_rep0 hn i.1 j).1 (by have := i.isLt; have := j.isLt; omega)⟩
  · exact ⟨_, Submodule.subset_span ⟨_, rfl⟩, (colVec_rep0 hn (n - 1 - i.1) i).2
      (by have := i.isLt; omega), fun j hj ↦ (colVec_rep0 hn (n - 1 - i.1) j).1
        (by have := i.isLt; omega)⟩

private abbrev Edge3 (n : ℕ) : Type :=
  {e : Fin n × Fin 3 × Fin n // 0 < (sharpThreeRep n).transition e.2.1 e.1 e.2.2}
private noncomputable def edgeVec (n : ℕ) (e : Edge3 n) : ℝ :=
  (sharpThreeRep n).init e.1.1 * (sharpThreeRep n).transition e.1.2.1 e.1.1 e.1.2.2
private noncomputable def edgeMat (n : ℕ) : Matrix (Edge3 n) (Edge3 n) ℝ := Matrix.of fun e₁ e₂ ↦
  if e₁.1.2.2 = e₂.1.1 then (sharpThreeRep n).transition e₂.1.2.1 e₂.1.1 e₂.1.2.2 else 0
private lemma edgeMat_pos {n : ℕ} {e₁ e₂ : Edge3 n} (h : e₁.1.2.2 = e₂.1.1) :
    0 < edgeMat n e₁ e₂ := by
  dsimp only [edgeMat, Matrix.of_apply]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact e₂.2
private lemma sum_edge3 {n : ℕ} [Fintype (Edge3 n)] (hn : 2 ≤ n) (f : Fin n × Fin 3 × Fin n → ℝ)
    (hf : ∀ p, (sharpThreeRep n).transition p.2.1 p.1 p.2.2 = 0 → f p = 0) :
    (∑ e : Edge3 n, f e.1) = ∑ i : Fin n, ∑ x : Fin 3, ∑ j : Fin n, f (i, x, j) := by
  classical
  have hnn := (sharpThreeRep_isStochasticPresentation hn).1.2.1
  let S := Finset.univ.filter fun p : Fin n × Fin 3 × Fin n ↦
    0 < (sharpThreeRep n).transition p.2.1 p.1 p.2.2
  refine (Fintype.sum_equiv (⟨fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩,
      fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : Edge3 n ≃ S)
      (fun e ↦ f e.1) (fun s ↦ f s.1) fun _ ↦ rfl).trans ?_
  rw [Finset.sum_coe_sort S f, Finset.sum_filter, Finset.sum_congr rfl fun p _ ↦ by
      split_ifs with hp <;> [rfl; exact (hf p (le_antisymm (not_lt.mp hp) (hnn _ _ _))).symm],
    Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
private lemma matrix_pow_nonneg {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : α), 0 ≤ (M ^ k) i j
  | 0, _, _ => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> [exact zero_le_one; rfl]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM i r) (matrix_pow_nonneg M hM k r j)
private lemma edge3_isMarkovPair {n : ℕ} (hn : 2 ≤ n) [Fintype (Edge3 n)] :
    IsMarkovPair (edgeVec n) (edgeMat n) := by
  classical
  have hst := sharpThreeRep_isStochasticPresentation hn
  refine ⟨⟨⟨fun e ↦ mul_nonneg (hst.1.1 _) e.2.le, ?_⟩, ⟨fun _ e₂ ↦ ?_, fun e₁ ↦ ?_⟩, ?_⟩, ?_⟩
  · refine (sum_edge3 hn (fun p ↦ (sharpThreeRep n).init p.1 *
        (sharpThreeRep n).transition p.2.1 p.1 p.2.2) fun p h0 ↦ by simp [h0]).trans ?_
    simp_rw [← Finset.mul_sum, sharpThreeRep_transition, trans_row_sum hn, mul_one]
    exact hst.2.2.1.sum_eq_one
  · dsimp only [edgeMat, Matrix.of_apply]; split_ifs <;> [exact e₂.2.le; rfl]
  · refine (sum_edge3 hn (fun p ↦ if e₁.1.2.2 = p.1 then
        (sharpThreeRep n).transition p.2.1 p.1 p.2.2 else 0) fun p h0 ↦ by simp [h0]).trans ?_
    rw [sum_fin_single e₁.1.2.2 _ (fun i hi ↦ by simp [Ne.symm hi])]; simp [trans_row_sum hn]
  · ext e₂; let w₀ := (sharpThreeRep n).transition e₂.1.2.1 e₂.1.1 e₂.1.2.2
    refine (sum_edge3 hn (fun p ↦ (sharpThreeRep n).init p.1 *
        (sharpThreeRep n).transition p.2.1 p.1 p.2.2 * (if p.2.2 = e₂.1.1 then w₀ else 0))
        fun p h0 ↦ by simp [h0]).trans ?_
    have hx : ∀ i x, (∑ j : Fin n, (sharpThreeRep n).init i * (sharpThreeRep n).transition x i j *
        (if j = e₂.1.1 then w₀ else 0)) = (sharpThreeRep n).init i *
          (sharpThreeRep n).transition x i e₂.1.1 * w₀ := fun i x ↦ by
      rw [sum_fin_single e₂.1.1 _ (fun j hj ↦ by simp [hj])]; simp
    simp_rw [hx, ← Finset.sum_mul, ← Finset.mul_sum]; have hstat := congrFun hst.2.2.2.2 e₂.1.1
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply] at hstat; rw [hstat]; rfl
  · have hME_nn : ∀ e₁ e₂ : Edge3 n, 0 ≤ edgeMat n e₁ e₂ := fun _ e₂ ↦ by
      dsimp only [edgeMat, Matrix.of_apply]; split_ifs <;> [exact e₂.2.le; rfl]
    rw [Matrix.isIrreducible_iff_exists_pow_pos hME_nn]
    let nextE : Fin n → Edge3 n := fun s ↦ ⟨(s, if s.1 + 1 < n then 0 else 1,
        ⟨(s.1 + 1) % n, Nat.mod_lt _ (by omega)⟩), (by
      dsimp; split_ifs with hs
      · simp only [sharpThreeTransition_zero]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mod_eq_of_lt hs).symm h]
        exact sharpThreeKappa_pos n s
      · have hsn : s.1 + 1 = n := (by have := s.isLt; omega); simp only [sharpThreeTransition_one]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hsn, by rw [hsn, Nat.mod_self]⟩) h]
        exact sharpThreeKappa_pos n s)⟩
    have hreach : ∀ (d : ℕ) (e₁ e₂ : Edge3 n),
        (e₁.1.2.2.1 + d) % n = e₂.1.1.1 → 0 < (edgeMat n ^ (d + 1)) e₁ e₂ := by
      intro d; induction d with
      | zero =>
        intro e₁ e₂ heq; rw [zero_add, pow_one]; exact edgeMat_pos (Fin.ext (by
          simpa [Nat.mod_eq_of_lt e₁.1.2.2.isLt, Nat.mod_eq_of_lt e₂.1.1.isLt] using heq))
      | succ d ih =>
        intro e₁ e₂ heq; have heq' : ((nextE e₁.1.2.2).1.2.2.1 + d) % n = e₂.1.1.1 := by
          dsimp [nextE]; rw [Nat.mod_add_mod, add_assoc, add_comm 1 d]; exact heq
        rw [pow_succ', Matrix.mul_apply]; exact lt_of_lt_of_le
          (mul_pos (edgeMat_pos rfl) (ih (nextE e₁.1.2.2) e₂ heq'))
          (Finset.single_le_sum (fun e _ ↦ mul_nonneg (hME_nn e₁ e) (matrix_pow_nonneg _ hME_nn
            (d + 1) e e₂)) (Finset.mem_univ (nextE e₁.1.2.2)))
    intro e₁ e₂; refine ⟨(n - e₁.1.2.2.1 + e₂.1.1.1) % n + 1, Nat.succ_pos _, hreach _ e₁ e₂ ?_⟩
    rw [Nat.add_mod_mod, show e₁.1.2.2.1 + (n - e₁.1.2.2.1 + e₂.1.1.1) = n + e₂.1.1.1 by
      have := e₁.1.2.2.isLt; omega, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt e₂.1.1.isLt]
private lemma sum_edgeCons_eq {n : ℕ} [Fintype (Edge3 n)] (a : Fin 3) (w : List (Fin 3))
    (f : Edge3 n → ℝ) (g : Edge3 n → List (Edge3 n) → ℝ) :
    (∑ u : Fin (a :: w).length → Edge3 n, if List.ofFn (fun k ↦ (u k).1.2.1) = a :: w
      then f (u 0) * g (u 0) (List.ofFn (Fin.tail u)) else 0) =
    ∑ e₀ : Edge3 n, if e₀.1.2.1 = a then f e₀ * ∑ u : Fin w.length → Edge3 n,
      if List.ofFn (fun k ↦ (u k).1.2.1) = w then g e₀ (List.ofFn u) else 0 else 0 := by
  classical
  let E : Edge3 n × (Fin w.length → Edge3 n) ≃ (Fin (w.length + 1) → Edge3 n) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun u ↦ (u 0, Fin.tail u),
      fun ⟨_, _⟩ ↦ by dsimp; rw [Fin.tail_cons]; rfl, Fin.cons_self_tail⟩
  let F : (Fin (w.length + 1) → Edge3 n) → ℝ := fun u ↦ if List.ofFn (fun k ↦ (u k).1.2.1) =
    a :: w then f (u 0) * g (u 0) (List.ofFn (Fin.tail u)) else 0
  refine (Fintype.sum_equiv E (fun p ↦ F (E p)) F fun _ ↦ rfl).symm.trans ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  have hterm : ∀ u : Fin w.length → Edge3 n, F (E (e₀, u)) = (if e₀.1.2.1 = a then f e₀ else 0) *
      (if List.ofFn (fun k ↦ (u k).1.2.1) = w then g e₀ (List.ofFn u) else 0) := fun u ↦ by
    dsimp only [F]; rw [show List.ofFn (fun k ↦ (E (e₀, u) k).1.2.1) =
        e₀.1.2.1 :: List.ofFn (fun k ↦ (u k).1.2.1) by simp [E, List.ofFn_succ],
      show Fin.tail (E (e₀, u)) = u by dsimp [E]; rw [Fin.tail_cons]]; dsimp [E]
    by_cases h1 : e₀.1.2.1 = a <;> by_cases h2 : List.ofFn (fun k ↦ (u k).1.2.1) = w <;>
      simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum]; split_ifs <;> simp
private lemma edge3_colVec_eq {n : ℕ} (hn : 2 ≤ n) [Fintype (Edge3 n)]
    (w : List (Fin 3)) (e₀ : Edge3 n) : colVec (sharpThreeRep n) w e₀.1.2.2 =
      ∑ u : Fin w.length → Edge3 n, if List.ofFn (fun k ↦ (u k).1.2.1) = w
        then markovTransitionProd (edgeMat n) e₀ (List.ofFn u) else 0 := by
  induction w generalizing e₀ with
  | nil =>
    have : IsEmpty (Fin ([] : List (Fin 3)).length) := ⟨fun k ↦ Nat.not_lt_zero k.1 k.2⟩
    have : Unique (Fin ([] : List (Fin 3)).length → Edge3 n) := Pi.uniqueOfIsEmpty _
    rw [colVec_nil, sharpThreeRep_final, Fintype.sum_unique]; simp [List.ofFn_zero]
  | cons b ws ih =>
    have hprod : ∀ u : Fin (b :: ws).length → Edge3 n, markovTransitionProd (edgeMat n) e₀
        (List.ofFn u) = edgeMat n e₀ (u 0) * markovTransitionProd (edgeMat n) (u 0)
          (List.ofFn (Fin.tail u)) := fun u ↦ by
      rw [List.ofFn_succ, markovTransitionProd_cons]; rfl
    simp_rw [hprod]; rw [sum_edgeCons_eq b ws (edgeMat n e₀) (markovTransitionProd (edgeMat n))]
    simp_rw [← ih, edgeMat, Matrix.of_apply]; symm
    refine (sum_edge3 hn (fun p ↦ if p.2.1 = b then
        (if e₀.1.2.2 = p.1 then (sharpThreeRep n).transition p.2.1 p.1 p.2.2 else 0) *
          colVec (sharpThreeRep n) ws p.2.2 else 0) fun p h0 ↦ by simp [h0]).trans ?_
    rw [sum_fin_single e₀.1.2.2 _ (fun i hi ↦ by simp [Ne.symm hi]),
      sum_fin_single b _ (fun x hx ↦ by simp [hx])]; simp [colVec_cons, Matrix.mulVec, dotProduct]

private lemma sharpThreeRep_sofic_realization {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧ IsReducedRep (sharpThreeRep n) ∧
        (∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ w) ∧
        (∀ w ∈ subshiftLang Y, 0 < wordMeasure μ w) ∧
        (∀ u₁ ∈ subshiftLang Y, ∀ u₂ ∈ subshiftLang Y,
          ∃ z : List (Fin 3), u₁ ++ z ++ u₂ ∈ subshiftLang Y) := by
  classical
  have hst := sharpThreeRep_isStochasticPresentation hn
  let _ : Inhabited (Edge3 n) :=
    ⟨⟨(⟨0, by omega⟩, 0, ⟨1, by omega⟩), by simp; split_ifs <;> norm_num⟩⟩
  let hp := edge3_isMarkovPair hn; let X : Subshift (Edge3 n) ℤ := markovSubshift (edgeMat n)
  obtain ⟨μX, hμX_inv, hμX_word⟩ := exists_markovMeasure hp.toIsMarkovPairUnrestricted X le_rfl
  let lbl : Edge3 n → Fin 3 := fun e ↦ e.1.2.1; let Φ := fun x : X ↦ oneBlockCode lbl x.1
  have hΦc : Continuous Φ := (continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val
  have hΦe : IsShiftEquivariant X Φ := fun k x ↦ oneBlockCode_shift lbl k x.1
  let Y : Subshift (Fin 3) ℤ := X.imageOfMorphism Φ hΦc hΦe
  let ϕ : X → Y := Set.rangeFactorization Φ
  have hϕ : X.IsFactorMap Y ϕ := X.isFactorMap_rangeFactorization Φ hΦc hΦe
  obtain ⟨hpos, hirr⟩ := factor_of_markovSubshift_irreducible_fullSupport hp hμX_inv hμX_word lbl
  refine ⟨Y, μX.map ϕ, ⟨Edge3 n, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, X, μX, ϕ, isOfFiniteType_markovSubshift (edgeMat n),
      ⟨hμX_inv, edgeVec n, edgeMat n, hp, le_rfl, hμX_word⟩, hϕ, rfl⟩,
    sharpThreeRep_isReduced hn, fun w ↦ ?_, hpos, hirr⟩
  cases w with
  | nil => rw [wordMeasure_nil (isShiftInvariantMeasure_map hμX_inv hϕ.1.1 (hϕ.1.2 1)), eval_nil]
           simpa [dotProduct, hst.2.2.2.1] using hst.2.2.1.sum_eq_one
  | cons a w' =>
    rw [wordMeasure_map_oneBlock hμX_inv lbl hϕ.1.1 (fun _ _ ↦ rfl) (a :: w')]
    have hword : ∀ u : Fin (a :: w').length → Edge3 n, wordMeasure μX (List.ofFn u) =
        edgeVec n (u 0) * markovTransitionProd (edgeMat n) (u 0) (List.ofFn (Fin.tail u)) :=
      fun u ↦ by rw [hμX_word, List.ofFn_succ, markovWordFun_cons]; rfl
    simp_rw [hword]; rw [sum_edgeCons_eq a w' (edgeVec n) (markovTransitionProd (edgeMat n))]
    simp_rw [← edge3_colVec_eq hn w', edgeVec]; symm
    refine (sum_edge3 hn (fun p ↦ if p.2.1 = a then (sharpThreeRep n).init p.1 *
        (sharpThreeRep n).transition p.2.1 p.1 p.2.2 * colVec (sharpThreeRep n) w' p.2.2 else 0)
      fun p h0 ↦ by simp [h0]).trans ?_
    rw [eval_eq_dotProduct_colVec, colVec_cons]; simp only [dotProduct, Matrix.mulVec,
      sharpThreeRep_transition, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin_single a _ (fun x hx ↦ by simp [hx])]; simp [mul_assoc]

/-- Realization of `sharpThreeRep n` (`2 ≤ n`) by `(⊤, μ_top)` and an irreducible edge chain. -/
theorem sharpThreeRep_exists_soficMeasure {n : ℕ} (hn : 2 ≤ n) :
    (∃ μ_top : Measure (⊤ : Subshift (Fin 3) ℤ),
      IsSoficMeasureUnrestricted (⊤ : Subshift (Fin 3) ℤ) μ_top ∧
        ∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ_top w) ∧
    (∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧ IsReducedRep (sharpThreeRep n) ∧
        ∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ w) := by
  obtain ⟨Y, μ, hsof, hred, heval, _⟩ := sharpThreeRep_sofic_realization hn
  exact ⟨exists_soficMeasureUnrestricted_of_isStochasticPresentation (sharpThreeRep n)
    (sharpThreeRep_isStochasticPresentation hn), Y, μ, hsof, hred, heval⟩

/-! ### 3. Tight Markov Order `n.choose 2`, Example 5.4, & `\label{theoremRankr}` Counterexample -/

/-- Linear order `1 ≺ n - 1 ≺ 2 ≺ n - 2 ≺ 3 ≺ ⋯` on differences `d ∈ {1, …, n - 1}`. -/
@[expose] def diffOrder (n d : ℕ) : ℕ := if d ≤ n / 2 then 2 * (d - 1) else 2 * (n - d) - 1
/-- Explicit 0-based position in `0, …, n.choose 2 - 1` of pair `(i, j)` (`i < j < n`). -/
@[expose] def pairRank (n i j : ℕ) : ℕ :=
  let d := j - i; if d ≤ n / 2 then (d - 1) * n + i else (n - d - 1) * n + d + i
private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; have : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show n = 2 * m by omega]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 m) _
    · rw [show n = 2 * m + 1 by omega]; exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  omega
private lemma pairRank_lt_choose {n i j : ℕ} (hn : 2 ≤ n) (hij : i < j) (hjn : j < n) :
    pairRank n i j < n.choose 2 := by
  have h2c := two_mul_choose_two n; suffices h : 2 * pairRank n i j < n * (n - 1) by omega
  dsimp only [pairRank]; split_ifs with hd
  · zify [(by omega : 1 ≤ j - i), (by omega : 1 ≤ n), (by omega : i ≤ j)] at *
    have : (2 : ℤ) * (j - i) ≤ n := (by omega); nlinarith
  · zify [(by omega : 1 ≤ n - (j - i)), (by omega : 1 ≤ n), (by omega : i ≤ j),
      (by omega : j - i ≤ n)] at *
    have : (2 : ℤ) * (n - (j - i)) ≤ n - 1 := (by omega); nlinarith
private lemma pairRank_add {n i j c : ℕ} (hij : i < j) :
    pairRank n (i + c) (j + c) = pairRank n i j + c := by
  dsimp only [pairRank]; rw [show j + c - (i + c) = j - i by omega]; split_ifs <;> omega
private lemma pairRank_wrap_one {n i j : ℕ} (hij : i < j) (hjn : j + 1 = n) (him : n / 2 < i + 1) :
    pairRank n 0 (i + 1) = pairRank n i j + 1 := by
  dsimp only [pairRank]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i + 1 - 0 ≤ n / 2),
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j - i ≤ n / 2) h,
    show n - (i + 1 - 0) - 1 = j - i - 1 by omega]; omega
private lemma pairRank_wrap_two {n i j : ℕ} (hij : i < j) (hjn : j + 1 = n) (him : i + 1 < n / 2) :
    pairRank n 0 (i + 2) = pairRank n i j + 1 := by
  dsimp only [pairRank]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i + 2 - 0 ≤ n / 2) h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ j - i ≤ n / 2),
    show (i + 2 - 0 : ℕ) = i + 2 by omega]
  zify [(by omega : 1 ≤ n - (j - i)), (by omega : j - i ≤ n), hij.le, (by omega : 1 ≤ i + 2)]
  rw [show (i : ℤ) + 2 - 1 = (n : ℤ) - ((j : ℤ) - i) by omega]; nlinarith
private lemma pr_add {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} {c : ℕ} (hij : i₁.1 < j₁.1) (hc : 0 < c)
    (hi : i₂.1 = i₁.1 + c) (hj : j₂.1 = j₁.1 + c) :
    i₂ ≠ j₂ ∧ pairRank n i₁.1 j₁.1 < pairRank n (min i₂.1 j₂.1) (max i₂.1 j₂.1) := by
  rw [min_eq_left (by omega), max_eq_right (by omega), hi, hj, pairRank_add hij]
  exact ⟨Fin.ne_of_val_ne (by omega), by omega⟩
private lemma pr_zero {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (hi₂ : 0 < i₂.1) (hj₂ : j₂.1 = 0)
    (hrk : pairRank n i₁.1 j₁.1 < pairRank n 0 i₂.1) :
    i₂ ≠ j₂ ∧ pairRank n i₁.1 j₁.1 < pairRank n (min i₂.1 j₂.1) (max i₂.1 j₂.1) := by
  rw [hj₂, min_eq_right hi₂.le, max_eq_left hi₂.le]; exact ⟨Fin.ne_of_val_ne (by omega), hrk⟩
private lemma step_pair_strict {n : ℕ} {x : Fin 3} {i₁ j₁ i₂ j₂ : Fin n}
    (hij : i₁ ≠ j₁) (hi : sharpThreeStep n x i₁ = some i₂) (hj : sharpThreeStep n x j₁ = some j₂) :
    i₂ ≠ j₂ ∧ pairRank n (min i₁.1 j₁.1) (max i₁.1 j₁.1) <
      pairRank n (min i₂.1 j₂.1) (max i₂.1 j₂.1) := by
  wlog hij_lt : i₁ < j₁ generalizing i₁ j₁ i₂ j₂
  · obtain ⟨hne, hrk⟩ := this hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
    simpa only [min_comm i₁.1 j₁.1, max_comm i₁.1 j₁.1,
      min_comm i₂.1 j₂.1, max_comm i₂.1 j₂.1] using ⟨hne.symm, hrk⟩
  have hij_val : i₁.1 < j₁.1 := hij_lt; rw [min_eq_left hij_val.le, max_eq_right hij_val.le]
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · change sharpThreeStep n 0 i₁ = some i₂ at hi; change sharpThreeStep n 0 j₁ = some j₂ at hj
    simp only [sharpThreeStep] at hi hj
    by_cases hi_lt : i₁.1 + 1 < n; swap; · simp [hi_lt] at hi
    by_cases hj_lt : j₁.1 + 1 < n; swap; · simp [hj_lt] at hj
    exact pr_add hij_val one_pos (by simp [hi_lt] at hi; exact Fin.val_eq_of_eq hi.symm)
      (by simp [hj_lt] at hj; exact Fin.val_eq_of_eq hj.symm)
  · change sharpThreeStep n 1 i₁ = some i₂ at hi; change sharpThreeStep n 1 j₁ = some j₂ at hj
    simp only [sharpThreeStep] at hi hj; have hi_lt_n : i₁.1 + 1 < n := by omega
    by_cases him : n / 2 < i₁.1 + 1; swap; · simp [him, show i₁.1 + 1 ≠ n by omega] at hi
    have hi2 : i₂.1 = i₁.1 + 1 := by simp [him, hi_lt_n] at hi; exact Fin.val_eq_of_eq hi.symm
    by_cases hj_lt_n : j₁.1 + 1 < n
    · exact pr_add hij_val one_pos hi2 (by
        simp [(by omega : n / 2 < j₁.1 + 1), hj_lt_n] at hj; exact Fin.val_eq_of_eq hj.symm)
    · have hj_n : j₁.1 + 1 = n := by have := j₁.isLt; omega
      have hj2 : j₂.1 = 0 := by simp [hj_n] at hj; exact Fin.val_eq_of_eq hj.symm
      exact pr_zero (hi2 ▸ Nat.succ_pos _) hj2 (by
        rw [hi2, pairRank_wrap_one hij_val hj_n him]; omega)
  · change sharpThreeStep n 2 i₁ = some i₂ at hi; change sharpThreeStep n 2 j₁ = some j₂ at hj
    simp only [sharpThreeStep] at hi hj
    by_cases him : i₁.1 + 1 < n / 2; swap
    · simp [him, show i₁.1 + 1 ≠ n by have := j₁.isLt; omega] at hi
    have hi2 : i₂.1 = i₁.1 + 2 := by simp [him] at hi; exact Fin.val_eq_of_eq hi.symm
    by_cases hj_m : j₁.1 + 1 < n / 2
    · exact pr_add hij_val (by omega) hi2 (by simp [hj_m] at hj; exact Fin.val_eq_of_eq hj.symm)
    · have hj_n : j₁.1 + 1 = n := by by_contra hne; simp [hj_m, hne] at hj
      have hj2 : j₂.1 = 0 := by
        simp [hj_n, show ¬ n < n / 2 by omega] at hj; exact Fin.val_eq_of_eq hj.symm
      exact pr_zero (hi2 ▸ Nat.succ_pos _) hj2 (by
        rw [hi2, pairRank_wrap_two hij_val hj_n him]; omega)
  · omega

/-- Every word matrix of `sharpThreeRep n` (`2 ≤ n`) of length `≥ n.choose 2` has rank `≤ 1`. -/
theorem sharpThreeRep_rank_le_one_of_length_ge {n : ℕ} (hn : 2 ≤ n) (w : List (Fin 3))
    (hw : n.choose 2 ≤ w.length) : ((sharpThreeRep n).matrixWord w).rank ≤ 1 := by
  by_contra hgt; have htwo : ∃ s₁ s₂ t₁ t₂ : Fin n,
      t₁ ≠ t₂ ∧ sharpThreeRun n w s₁ = some t₁ ∧ sharpThreeRun n w s₂ = some t₂ := by
    by_contra hno; push Not at hno
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, ∀ i j, sharpThreeRun n w i = some j → j = j₀ := by
      by_cases hex : ∃ i j : Fin n, sharpThreeRun n w i = some j
      · obtain ⟨i₀, j₀, hij₀⟩ := hex
        exact ⟨j₀, fun i j hij ↦ by_contra fun hne ↦ hno i i₀ j j₀ hne hij hij₀⟩
      · push Not at hex; exact ⟨⟨0, by omega⟩, fun i j hij ↦ absurd hij (hex i j)⟩
    have houter : (sharpThreeRep n).matrixWord w =
        Matrix.vecMulVec (fun i ↦ (sharpThreeRep n).matrixWord w i j₀) (Pi.single j₀ 1) := by
      ext i j; by_cases hj : j = j₀
      · subst hj; simp [Matrix.vecMulVec]
      · rw [(sharpThreeMatrixWord_pos_and_zero n w i j).2 fun h ↦ hj (hj₀ i j h)]
        simp [Matrix.vecMulVec, hj]
    exact hgt (houter ▸ Matrix.rank_vecMulVec_le _ _)
  obtain ⟨s₁, s₂, t₁, t₂, ht_ne, hs₁, hs₂⟩ := htwo
  have hwalk : ∀ (u : List (Fin 3)) (a b : Fin n), a ≠ b → ∀ {ta tb : Fin n}, ta ≠ tb →
      sharpThreeRun n u a = some ta → sharpThreeRun n u b = some tb →
      u.length ≤ pairRank n (min ta.1 tb.1) (max ta.1 tb.1) := by
    intro u; induction u using List.reverseRecOn with
    | nil => intro _ _ _ _ _ _ _ _; exact Nat.zero_le _
    | append_singleton u x ih =>
      intro a b hab ta tb htab hta htb; rw [sharpThreeRun_append] at hta htb
      cases hua : sharpThreeRun n u a with | none => simp [hua] at hta | some ua =>
        cases hub : sharpThreeRun n u b with | none => simp [hub] at htb | some ub =>
          rw [hua, Option.bind_some, sharpThreeRun_singleton] at hta
          rw [hub, Option.bind_some, sharpThreeRun_singleton] at htb
          have huab : ua ≠ ub := fun h ↦ by
            rw [h] at hta; exact htab (Option.some.inj (hta.symm.trans htb))
          have := ih a b hab huab hua hub; have := (step_pair_strict huab hta htb).2; simp; omega
  have hrk := hwalk w s₁ s₂ (fun h ↦ by
    rw [h] at hs₁; exact ht_ne (Option.some.inj (hs₁.symm.trans hs₂))) ht_ne hs₁ hs₂
  have hmin_lt : min t₁.1 t₂.1 < max t₁.1 t₂.1 := lt_of_le_of_ne min_le_max
    fun h ↦ ht_ne (Fin.ext (by rcases le_total t₁.1 t₂.1 with hle | hle <;> simp_all))
  have := pairRank_lt_choose hn hmin_lt (max_lt t₁.isLt t₂.isLt); omega

private def nextLtr (n i j : ℕ) : Fin 3 :=
  if j + 1 < n then 0 else if n / 2 < i + 1 then 1 else 2
private lemma nextLtr_step {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i < j)
    (hrk : pairRank n i.1 j.1 + 1 < n.choose 2) :
    ∃ i' j' : Fin n, i' < j' ∧ pairRank n i'.1 j'.1 = pairRank n i.1 j.1 + 1 ∧
      ((sharpThreeStep n (nextLtr n i.1 j.1) i = some i' ∧
          sharpThreeStep n (nextLtr n i.1 j.1) j = some j') ∨
        (sharpThreeStep n (nextLtr n i.1 j.1) i = some j' ∧
          sharpThreeStep n (nextLtr n i.1 j.1) j = some i')) := by
  dsimp only [nextLtr]; by_cases hj : j.1 + 1 < n
  · simp only [hj, ↓reduceIte]
    exact ⟨⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, hj⟩, Fin.mk_lt_mk.mpr (by omega), pairRank_add hij,
      Or.inl ⟨by simp [sharpThreeStep, show i.1 + 1 < n by omega], by simp [sharpThreeStep, hj]⟩⟩
  · have hjn : j.1 + 1 = n := by have := j.isLt; omega
    simp only [hj, ↓reduceIte]; by_cases him : n / 2 < i.1 + 1
    · simp only [him, ↓reduceIte]
      exact ⟨⟨0, by omega⟩, ⟨i.1 + 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
        pairRank_wrap_one hij hjn him, Or.inr ⟨by simp [sharpThreeStep, him,
          (by omega : i.1 + 1 < n)], by simp [sharpThreeStep, hjn]⟩⟩
    · have hine : i.1 + 1 ≠ n / 2 := fun heq ↦ by
        have h2c := two_mul_choose_two n
        suffices h : 2 * (pairRank n i.1 j.1 + 1) = n * (n - 1) by omega
        dsimp only [pairRank]; split_ifs with hd <;>
          zify [(by omega : 1 ≤ n), (by omega : 1 ≤ j.1 - i.1), (by omega : i.1 ≤ j.1),
            (by omega : 1 ≤ n - (j.1 - i.1)), (by omega : j.1 - i.1 ≤ n)]
        · have : (j.1 : ℤ) - i.1 = n / 2 := (by omega)
          have : (i.1 : ℤ) = (n : ℤ) / 2 - 1 := (by omega)
          have : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := (by omega); nlinarith
        · have : (j.1 : ℤ) - i.1 = (n / 2 : ℕ) + 1 := (by omega)
          have : (i.1 : ℤ) = (n / 2 : ℕ) - 1 := (by omega)
          have : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := (by omega); nlinarith
      have hilt : i.1 + 1 < n / 2 := (by omega); simp only [him, ↓reduceIte]
      exact ⟨⟨0, by omega⟩, ⟨i.1 + 2, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
        pairRank_wrap_two hij hjn hilt, Or.inr ⟨by simp [sharpThreeStep, hilt],
          by simp [sharpThreeStep, hjn, show ¬ n < n / 2 by omega]⟩⟩
private lemma run_rep0 {n : ℕ} (k : ℕ) (s : Fin n) :
    (∀ hlt : s.1 + k < n, sharpThreeRun n (List.replicate k 0) s = some ⟨s.1 + k, hlt⟩) ∧
    (n ≤ s.1 + k → sharpThreeRun n (List.replicate k 0) s = none) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ ↦ rfl, fun h ↦ absurd s.isLt (not_lt.mpr h)⟩
  | succ k ih =>
    simp only [List.replicate_succ, sharpThreeRun_cons, sharpThreeStep]; by_cases hs : s.1 + 1 < n
    · simp only [hs, ↓reduceDIte, Option.bind_some]; have ih' := ih ⟨s.1 + 1, hs⟩
      exact ⟨fun hlt ↦ (ih'.1 (by dsimp; omega)).trans (congrArg some (Fin.ext (by dsimp; omega))),
        fun hge ↦ ih'.2 (by dsimp; omega)⟩
    · simp only [hs, ↓reduceDIte, Option.bind_none]; exact ⟨fun hlt ↦ by omega, fun _ ↦ trivial⟩
private lemma rank_eq_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {s₀ s₁ i' j' : Fin n}
    (hs : s₀ ≠ s₁) (hij : i' ≠ j') (h0 : 0 < M s₀ i') (h1 : 0 < M s₁ j')
    (hzero : ∀ i k : Fin n, (i, k) ≠ (s₀, i') → (i, k) ≠ (s₁, j') → M i k = 0) : M.rank = 2 := by
  let M₁ := Matrix.vecMulVec (Pi.single s₀ (M s₀ i')) (Pi.single i' (1 : ℝ))
  let M₂ := Matrix.vecMulVec (Pi.single s₁ (M s₁ j')) (Pi.single j' (1 : ℝ))
  have hsum : M = M₁ + M₂ := by
    ext i k; simp only [Matrix.add_apply, M₁, M₂, Matrix.vecMulVec, Matrix.of_apply,
      Pi.single_apply]
    by_cases hsi : (i, k) = (s₀, i')
    · rcases Prod.mk.inj hsi with ⟨rfl, rfl⟩; simp [hs]
    · by_cases hsj : (i, k) = (s₁, j')
      · rcases Prod.mk.inj hsj with ⟨rfl, rfl⟩; simp [hs.symm]
      · rw [hzero i k hsi hsj]; by_cases h1i : i = s₀ <;> by_cases h1k : k = i' <;>
          by_cases h2i : i = s₁ <;> by_cases h2k : k = j' <;> simp_all
  have hrk_le : M.rank ≤ 2 := (Submodule.finrank_mono (by
      rintro _ ⟨v, rfl⟩; rw [hsum, Matrix.mulVecLin_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right ⟨v, rfl⟩)
      : LinearMap.range M.mulVecLin ≤ LinearMap.range M₁.mulVecLin ⊔
        LinearMap.range M₂.mulVecLin)).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _
      ).trans (add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _)))
  have hrk_gt : 1 < M.rank := by
    by_contra hle; obtain ⟨c, r, houter⟩ := (rank_le_one_iff_exists_outer M).mp (not_lt.mp hle)
    have heq : M s₀ i' * M s₁ j' = M s₀ j' * M s₁ i' := by simp [houter, Matrix.vecMulVec]; ring
    rw [hzero s₀ j' (by simp [hij.symm]) (by simp [hs]), hzero s₁ i' (by simp [hs.symm])
      (by simp [hij]), mul_zero] at heq; exact (mul_pos h0 h1).ne' heq
  omega

/-- Explicit word of length `n.choose 2 - 1` whose word matrix has exact rank `2`. -/
theorem sharpThreeRep_exists_word_rank_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : List (Fin 3), w.length = n.choose 2 - 1 ∧
      ((sharpThreeRep n).matrixWord w).rank = 2 := by
  have hwalk : ∀ (t : ℕ) (i j : Fin n), i < j → pairRank n i.1 j.1 + t < n.choose 2 →
      ∃ (u : List (Fin 3)) (i' j' : Fin n), u.length = t ∧ i' < j' ∧
        pairRank n i'.1 j'.1 = pairRank n i.1 j.1 + t ∧
        ((sharpThreeRun n u i = some i' ∧ sharpThreeRun n u j = some j') ∨
          (sharpThreeRun n u i = some j' ∧ sharpThreeRun n u j = some i')) := by
    intro t; induction t with
    | zero => intro i j hij _; exact ⟨[], i, j, rfl, hij, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | succ t ih =>
      intro i j hij hlt; obtain ⟨u, i₁, j₁, hu_len, hij₁, _, hcases⟩ := ih i j hij (by omega)
      obtain ⟨i₂, j₂, hij₂, _, hstep⟩ := nextLtr_step hn hij₁ (by omega)
      refine ⟨u ++ [nextLtr n i₁.1 j₁.1], i₂, j₂, by simp [hu_len], hij₂, by omega, ?_⟩
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hstep with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
        [left; right; right; left] <;> simp [sharpThreeRun_append, h1, h2, hs1, hs2]
  have hn_le : n - 2 ≤ n.choose 2 - 1 := by
    have h2c := two_mul_choose_two n
    have : 2 * n ≤ n * (n - 1) + 2 := (by zify [(by omega : 1 ≤ n)]; nlinarith); omega
  let a₀ : Fin n := ⟨n - 2, by omega⟩; let b₀ : Fin n := ⟨n - 1, by omega⟩
  have hrk_ab : pairRank n a₀.1 b₀.1 = n - 2 := by dsimp only [pairRank, a₀, b₀]; rw [show
    n - 1 - (n - 2) = 1 by omega, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; simp
  obtain ⟨u, i', j', hu_len, hij', _, hcases⟩ := hwalk (n.choose 2 - 1 - (n - 2)) a₀ b₀
    (Fin.mk_lt_mk.mpr (by omega)) (by rw [hrk_ab]; have := Nat.choose_pos hn; omega)
  let w : List (Fin 3) := List.replicate (n - 2) 0 ++ u
  let s₀ : Fin n := ⟨0, by omega⟩; let s₁ : Fin n := ⟨1, by omega⟩
  have hrun_rep : ∀ s t : Fin n, s.1 + (n - 2) = t.1 →
      sharpThreeRun n w s = sharpThreeRun n u t := fun s t hst ↦ by
    have hlt : s.1 + (n - 2) < n := hst ▸ t.isLt
    rw [sharpThreeRun_append, (run_rep0 (n - 2) s).1 hlt,
      show (⟨s.1 + (n - 2), hlt⟩ : Fin n) = t from Fin.ext hst, Option.bind_some]
  obtain ⟨t₀, t₁, ht_ne, ht0, ht1⟩ : ∃ t₀ t₁ : Fin n,
      t₀ ≠ t₁ ∧ sharpThreeRun n w s₀ = some t₀ ∧ sharpThreeRun n w s₁ = some t₁ := by
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      [exact ⟨i', j', hij'.ne, (hrun_rep s₀ a₀ (by dsimp [s₀, a₀]; omega)).trans ha,
        (hrun_rep s₁ b₀ (by dsimp [s₁, b₀]; omega)).trans hb⟩;
       exact ⟨j', i', hij'.ne.symm, (hrun_rep s₀ a₀ (by dsimp [s₀, a₀]; omega)).trans ha,
        (hrun_rep s₁ b₀ (by dsimp [s₁, b₀]; omega)).trans hb⟩]
  refine ⟨w, by simp [w, hu_len]; omega, rank_eq_two _
      (fun h ↦ by have := Fin.ext_iff.mp h; dsimp [s₀, s₁] at this; omega) ht_ne
      ((sharpThreeMatrixWord_pos_and_zero n w _ _).1 ht0)
      ((sharpThreeMatrixWord_pos_and_zero n w _ _).1 ht1)
      fun s k hs0 hs1 ↦ (sharpThreeMatrixWord_pos_and_zero n w s k).2 fun hrun ↦ by
        rcases Nat.lt_trichotomy s.1 1 with h0 | h1 | h2
        · have hs' : s = s₀ := Fin.ext (by dsimp [s₀]; omega); subst hs'; rw [ht0] at hrun
          exact hs0 (Prod.ext rfl (Option.some.inj hrun.symm))
        · have hs' : s = s₁ := Fin.ext (by dsimp [s₁]; omega); subst hs'; rw [ht1] at hrun
          exact hs1 (Prod.ext rfl (Option.some.inj hrun.symm))
        · rw [sharpThreeRun_append, (run_rep0 (n - 2) s).2 (by omega)] at hrun; simp at hrun⟩

/-- Minimal Markov order of `sharpThreeRep n` (`2 ≤ n`) is `n.choose 2`. -/
theorem sharpThreeRep_tight_of_measure {n : ℕ} (hn : 2 ≤ n)
    {Y : Subshift (Fin 3) ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    (hrep : ∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ w) :
    IsKStepMarkovMeasureUnrestricted Y μ (n.choose 2) ∧
      ∀ k : ℕ, 1 ≤ k → k < n.choose 2 → ¬ IsKStepMarkovMeasureUnrestricted Y μ k := by
  have hn_pos : 0 < n := (by omega); have hred := sharpThreeRep_isReduced hn
  refine ⟨(theoremHolland hμ hn_pos (sharpThreeRep n) hred hrep (Nat.choose_pos hn)).mpr
    (fun w hw ↦ sharpThreeRep_rank_le_one_of_length_ge hn w hw.ge), fun k hk_ge hk_lt hm ↦ ?_⟩
  obtain ⟨w, hw_len, hw_rk⟩ := sharpThreeRep_exists_word_rank_two hn
  have hk := (theoremHolland hμ hn_pos (sharpThreeRep n) hred hrep hk_ge).mp hm (w.take k)
    (by simp [List.length_take, hw_len]; omega)
  have hk' := (Matrix.rank_mul_le_left _ ((sharpThreeRep n).matrixWord (w.drop k))).trans hk
  rw [← matrixWord_append, List.take_append_drop, hw_rk] at hk'; omega

/-- Combined tightness theorem for `sharpThreeRep n` (`2 ≤ n`): `(⊤, μ_top)` is unrestricted
`n.choose 2`-step Markov and `(Y, μ)` is irreducible `n.choose 2`-step Markov
(`IsKStepMarkovMeasure`), while neither is `k`-step Markov for `1 ≤ k < n.choose 2`. -/
theorem sharpThreeRep_tight {n : ℕ} (hn : 2 ≤ n) :
    (∃ μ_top : Measure (⊤ : Subshift (Fin 3) ℤ),
      IsSoficMeasureUnrestricted (⊤ : Subshift (Fin 3) ℤ) μ_top ∧
        (∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ_top w) ∧
        IsKStepMarkovMeasureUnrestricted (⊤ : Subshift (Fin 3) ℤ) μ_top (n.choose 2) ∧
        ∀ k : ℕ, 1 ≤ k → k < n.choose 2 → ¬ IsKStepMarkovMeasureUnrestricted _ μ_top k) ∧
    (∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧ IsReducedRep (sharpThreeRep n) ∧
        (∀ w : List (Fin 3), (sharpThreeRep n).eval w = wordMeasure μ w) ∧
        IsKStepMarkovMeasure Y μ (n.choose 2) ∧
        ∀ k : ℕ, 1 ≤ k → k < n.choose 2 → ¬ IsKStepMarkovMeasureUnrestricted Y μ k) := by
  obtain ⟨μt, ht1, ht2⟩ := (sharpThreeRep_exists_soficMeasure hn).1
  obtain ⟨Y, μ, hy1, hy2, hy3, hpos, hirr⟩ := sharpThreeRep_sofic_realization hn
  obtain ⟨hunres, hnotk⟩ := sharpThreeRep_tight_of_measure hn hy1.toUnrestricted.toMorphism hy3
  exact ⟨⟨μt, ht1, ht2, sharpThreeRep_tight_of_measure hn ht1.toMorphism ht2⟩,
    ⟨Y, μ, hy1, hy2, hy3, isKStepMarkovMeasure_of_unrestricted_of_irreducible hunres hpos hirr,
      hnotk⟩⟩

/-- **Example 5.4 (`\label{figureSharp}`, `n = 5`)**: genuine irreducible `10`-step Markov
(`IsKStepMarkovMeasure`) and not `< 10`-step Markov (`¬ IsKStepMarkovMeasureUnrestricted`). -/
theorem example54_sharp_five :
    ∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧ IsReducedRep (sharpThreeRep 5) ∧ (sharpThreeRep 5).rank = 5 ∧
      (∀ w : List (Fin 3), (sharpThreeRep 5).eval w = wordMeasure μ w) ∧
      IsKStepMarkovMeasure Y μ 10 ∧
      ∀ k : ℕ, 1 ≤ k → k < 10 → ¬ IsKStepMarkovMeasureUnrestricted Y μ k := by
  obtain ⟨_, Y, μ, hμ_sof, hred, hμ_word, h10, hnotk⟩ := sharpThreeRep_tight (n := 5) (by omega)
  rw [show Nat.choose 5 2 = 10 by decide] at h10 hnotk
  exact ⟨Y, μ, hμ_sof, hred, rfl, hμ_word, h10, hnotk⟩

/-- Counterexample to literal `\label{theoremRankr}` (`n = 5, r = 1`). -/
theorem theoremRankr_counterexample :
    ∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y)
      (rep : TauCeti.LinearRepresentation (Fin 3) (Fin 5) ℝ),
      IsSoficMeasure Y μ ∧ IsReducedRep rep ∧
      (∀ w : List (Fin 3), rep.eval w = wordMeasure μ w) ∧
      IsKStepOfRank Y μ 10 1 ∧ ¬ IsKStepOfRank Y μ (Nat.choose 5 1) 1 := by
  obtain ⟨Y, μ, hμ_sof, hred, _, hμ_word, h10, hnotk⟩ := example54_sharp_five
  refine ⟨Y, μ, sharpThreeRep 5, hμ_sof, hred, hμ_word,
    (isKStepOfRank_one_iff_isKStepMarkov hμ_sof.toUnrestricted.toMorphism (by omega)).mpr
      h10.toUnrestricted, ?_⟩
  intro h5; rw [Nat.choose_one_right] at h5
  exact hnotk 5 (by omega) (by omega)
    ((isKStepOfRank_one_iff_isKStepMarkov hμ_sof.toUnrestricted.toMorphism (by omega)).mp h5)
end Papers.arxiv_2604_11212
