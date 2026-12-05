module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.UnitaryEstimates

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Recursive Zassenhaus Formula and Unitary Truncation Error Bounds

This module formalizes the recursive construction of the homogeneous Zassenhaus Lie polynomials
`C_n(A, B)` and commutator-scaling error bounds for the truncated Zassenhaus approximation to
`exp (t • (A + B))` for skew-adjoint generators in a complete real C⋆-algebra
(`arXiv:2607.07692v1`, Sections 1 and 6).

## Main declarations

* `Papers.arxiv_2607_07692.zassFExpr`, `Papers.arxiv_2607_07692.zassCExpr`,
  `Papers.arxiv_2607_07692.zassF`, `Papers.arxiv_2607_07692.zassC`: syntactic Lie bracket lists
  and homogeneous Zassenhaus operators, with explicit formulas for `C_2`, `C_3`, `C_4`.
* `Papers.arxiv_2607_07692.zassCorrProd`, `Papers.arxiv_2607_07692.zassApprox`,
  `Papers.arxiv_2607_07692.zassApprox_error_eq_reduced`, `Papers.arxiv_2607_07692.zassGenM1`,
  `Papers.arxiv_2607_07692.zassGenM2`: truncated product, unitary reduction, and ODE generators.
* `Papers.arxiv_2607_07692.zassM10`, `Papers.arxiv_2607_07692.zassM11`,
  `Papers.arxiv_2607_07692.zassZ`, `Papers.arxiv_2607_07692.zassZ0`,
  `Papers.arxiv_2607_07692.zassZ1`, `Papers.arxiv_2607_07692.zassM10_eq_zassZ0`: degree-`< q`
  generator decompositions and order-matching identity `M_{1,0}(t) = Z_{2,0}(t)`.
* `Papers.arxiv_2607_07692.zassenhaus_bound`, `Papers.arxiv_2607_07692.zassenhaus_bound_nonneg`,
  `Papers.arxiv_2607_07692.zassenhaus_bound_two`,
  `Papers.arxiv_2607_07692.zassenhaus_bound_two_unit`,
  `Papers.arxiv_2607_07692.zassenhaus_bound_three`,
  `Papers.arxiv_2607_07692.zassenhaus_bound_three_nonneg`,
  `Papers.arxiv_2607_07692.zassBoundCoeffList`, `Papers.arxiv_2607_07692.zassBoundCoeff`,
  `Papers.arxiv_2607_07692.zassenhaus_polynomial_bound`: general `q ≥ 2`, optimal `q = 2`,
  `q = 3`, and degree-graded commutator-norm polynomial bounds.

## Source correspondence

* Section 1 (`\label{zass_1}`, `BBCHZ.tex:169-218`).
* Section 6, Algorithm 1 (`\label{alg_zass}`, `BBCHZ.tex:780-815`) and truncation bounds
  (`\label{bound_z1}`--`\label{gen_expl}`, `BBCHZ.tex:823-945`).

## Formalization Notes

* Algorithm 1 (`\label{alg_zass}`, Step 3, `BBCHZ.tex:804`): the stage range should read `m ≥ 2,
  k ≥ m` rather than `n ≥ 5, k ≥ n` so that intermediate stages such as `f_{2, 4}` are defined.
* Problem 2 (`BBCHZ.tex:825`): for signed `t ∈ ℝ`, odd powers in the norm bounds require `|t|`.
* Equation `\label{expre_M1}` (`BBCHZ.tex:880`): `\ad_{_B}^j` is a typo for `\ad_{-B}^j`.
* Equation `\label{expre_Z1}` (`BBCHZ.tex:898-900`): truncating each degree-`d` monomial of
  `Z_{j+1, 0}(t)` (`j ≤ d ≤ q - 1`) at its degree-`< q` Taylor order `n_{j, d} = ⌊(q-1-d)/j⌋ + 1`
  (rather than uniform `\ell_j = ⌊q/j⌋`, which leaves degree-`≥ q` terms for `q ≥ 4`) restores
  `M_{1,0}(t) = Z_{2,0}(t)` and `\label{gen_expl}` for all `q ≥ 2`, `t ∈ ℝ`.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section ZassenhausAlgorithm

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]

private def scaleLieList (c : ℚ) (L : List (ℚ × BinaryLieExpr)) : List (ℚ × BinaryLieExpr) :=
  L.map fun p => (c * p.1, p.2)

private theorem eval_scaleLieList (c : ℚ) (L : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (scaleLieList c L) A B = (c : ℝ) • evalBinaryLieList L A B := by
  induction L with
  | nil => simp [scaleLieList, evalBinaryLieList_def]
  | cons hd tl ih =>
    simp only [scaleLieList, evalBinaryLieList_def, List.map_cons, List.sum_cons, Rat.cast_mul,
      mul_smul, smul_add] at ih ⊢; rw [ih]

private theorem deg_scaleLieList {d : ℕ} {c : ℚ} {L : List (ℚ × BinaryLieExpr)}
    (hL : ∀ p ∈ L, p.2.deg = d) : ∀ p ∈ scaleLieList c L, p.2.deg = d := by
  rintro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hL q hq

private def bracketLieList (L₁ L₂ : List (ℚ × BinaryLieExpr)) : List (ℚ × BinaryLieExpr) :=
  L₁.flatMap fun p₁ => L₂.map fun p₂ => (p₁.1 * p₂.1, .bracket p₁.2 p₂.2)

private theorem eval_bracketLieList (L₁ L₂ : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (bracketLieList L₁ L₂) A B = evalBinaryLieList L₁ A B *
      evalBinaryLieList L₂ A B - evalBinaryLieList L₂ A B * evalBinaryLieList L₁ A B := by
  have hs (p₁ : ℚ × BinaryLieExpr) :
      evalBinaryLieList (L₂.map fun p₂ => (p₁.1 * p₂.1, .bracket p₁.2 p₂.2)) A B =
        ((p₁.1 : ℝ) • p₁.2.eval A B) * evalBinaryLieList L₂ A B -
          evalBinaryLieList L₂ A B * ((p₁.1 : ℝ) • p₁.2.eval A B) := by
    induction L₂ with
    | nil => simp [evalBinaryLieList_def]
    | cons hd₂ tl₂ ih =>
      simp only [evalBinaryLieList_def, List.map_cons, List.sum_cons, BinaryLieExpr.eval_bracket,
        Rat.cast_mul] at ih ⊢; rw [ih]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add, smul_smul,
        mul_add, add_mul, mul_comm (p₁.1 : ℝ) (hd₂.1 : ℝ)]; abel
  induction L₁ with
  | nil => simp [bracketLieList, evalBinaryLieList_def]
  | cons hd₁ tl₁ ih =>
    have hcons : bracketLieList (hd₁ :: tl₁) L₂ =
        (L₂.map fun p₂ => (hd₁.1 * p₂.1, .bracket hd₁.2 p₂.2)) ++ bracketLieList tl₁ L₂ := rfl
    rw [hcons, evalBinaryLieList_def, List.map_append, List.sum_append,
      ← evalBinaryLieList_def, ← evalBinaryLieList_def, hs, ih]
    simp only [evalBinaryLieList_def, List.map_cons, List.sum_cons]; noncomm_ring

private def adPowLieList (L₁ : List (ℚ × BinaryLieExpr)) :
    ℕ → List (ℚ × BinaryLieExpr) → List (ℚ × BinaryLieExpr)
  | 0, L₂ => L₂
  | k + 1, L₂ => bracketLieList L₁ (adPowLieList L₁ k L₂)

private theorem eval_adPowLieList (L₁ : List (ℚ × BinaryLieExpr)) (k : ℕ)
    (L₂ : List (ℚ × BinaryLieExpr)) (A B : 𝒜) : evalBinaryLieList (adPowLieList L₁ k L₂) A B =
      adPow (evalBinaryLieList L₁ A B) k (evalBinaryLieList L₂ A B) := by
  induction k with
  | zero => rw [adPowLieList, adPow_zero]
  | succ k ih => simp [adPowLieList, eval_bracketLieList, ih]

private theorem deg_adPowLieList {d₁ d₂ : ℕ} {L₁ L₂ : List (ℚ × BinaryLieExpr)}
    (h₁ : ∀ p ∈ L₁, p.2.deg = d₁) (h₂ : ∀ p ∈ L₂, p.2.deg = d₂) (k : ℕ) :
    ∀ p ∈ adPowLieList L₁ k L₂, p.2.deg = k * d₁ + d₂ := by
  induction k with
  | zero => intro p hp; simpa [adPowLieList] using h₂ p hp
  | succ k ih =>
    intro p hp; simp only [adPowLieList, bracketLieList, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    simp only [BinaryLieExpr.deg_bracket, h₁ p₁ hp₁, ih p₂ hp₂, Nat.succ_mul]; omega

private theorem eval_flatMap_range (n : ℕ) (f : ℕ → List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList ((List.range n).flatMap f) A B =
      ∑ j ∈ Finset.range n, evalBinaryLieList (f j) A B := by
  induction n with
  | zero => simp [evalBinaryLieList_def]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, show ∀ X Y, evalBinaryLieList (X ++ Y) A B =
      evalBinaryLieList X A B + evalBinaryLieList Y A B from fun _ _ => by
        simp [evalBinaryLieList_def], ih, Finset.sum_range_succ]
    simp [List.flatMap_cons, List.flatMap_nil]

private theorem list_sum_range_shift {M : Type*} [AddCommMonoid M] (n : ℕ) {a : ℕ} (ha : 1 ≤ a)
    (g : ℕ → M) :
    (((List.range n).map (· + a)).map g).sum = ∑ j ∈ Finset.Icc a (a + n - 1), g j := by
  induction n with
  | zero => rw [show Finset.Icc a (a + 0 - 1) = ∅ by ext x; simp; omega]; simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      show Finset.Icc a (a + (n + 1) - 1) = insert (n + a) (Finset.Icc a (a + n - 1)) by
        ext x; simp; omega, Finset.sum_insert (by simp; omega), add_comm]; simp

private theorem evalBinaryLieList_mem_skewAdjoint [StarRing 𝒜] [TopologicalSpace 𝒜] [T2Space 𝒜]
    [ContinuousStar 𝒜] [ContinuousSMul ℝ 𝒜] (L : List (ℚ × BinaryLieExpr)) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    evalBinaryLieList L A B ∈ skewAdjoint 𝒜 := by
  induction L with
  | nil => simp [evalBinaryLieList_def]
  | cons hd tl ih =>
    rw [evalBinaryLieList_def] at ih ⊢
    exact add_mem (smul_mem_skewAdjoint (BinaryLieExpr.eval_mem_skewAdjoint hA hB hd.2)) ih

/-- Syntactic stage-`m`, degree-`(k + 1)` Lie polynomial list `f_{m, k}` in the Zassenhaus
recursion. -/
def zassFExpr : ℕ → ℕ → List (ℚ × BinaryLieExpr)
  | 0, _ => []
  | 1, k => ((List.range k).map (· + 1)).map fun j =>
      ((-1 : ℚ) ^ k / ((j ! : ℚ) * ((k - j)! : ℚ)),
        .adPowExpr (k - j) .genB (.adPowExpr j .genA .genB))
  | m + 2, k =>
    let cExpr := scaleLieList (1 / ((m + 2 : ℕ) : ℚ)) (zassFExpr (m + 1) (m + 1))
    (List.range (k / (m + 2))).flatMap fun j =>
      scaleLieList ((-1 : ℚ) ^ j / (j ! : ℚ))
        (adPowLieList cExpr j (zassFExpr (m + 1) (k - (m + 2) * j)))

/-- Syntactic Lie polynomial list for the degree-`n` Zassenhaus exponent `C_n(A, B)`. -/
def zassCExpr (n : ℕ) : List (ℚ × BinaryLieExpr) :=
  if n < 2 then [] else if n ≤ 4 then scaleLieList (1 / (n : ℚ)) (zassFExpr 1 (n - 1))
  else scaleLieList (1 / (n : ℚ)) (zassFExpr ((n - 1) / 2) (n - 1))

private theorem zassFExpr_add_eq {s d k : ℕ} (hs : 1 ≤ s) (hsk : s + d ≤ k)
    (hk : k < 2 * (s + 1)) : zassFExpr (s + d) k = zassFExpr s k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨r, hr⟩ : ∃ r, s + d = r + 1 := ⟨s + d - 1, by omega⟩
    have hdiv : k / (r + 2) = 1 := le_antisymm
      (by by_contra hgt; have := (Nat.mul_le_mul_right (r + 2) (by omega : 2 ≤ k / (r + 2))).trans
            (Nat.div_mul_le_self k (r + 2)); omega)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    have h1 (L : List (ℚ × BinaryLieExpr)) : scaleLieList 1 L = L := by
      induction L <;> simp [scaleLieList]
    change zassFExpr (s + d + 1) k = zassFExpr s k
    rw [show s + d + 1 = r + 2 by omega, zassFExpr, hdiv]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.mul_zero, Nat.sub_zero, adPowLieList, h1]
    rw [← hr]; exact ih (by omega)

private theorem zassCExpr_eq_scale_pred {n : ℕ} (hn : 2 ≤ n) :
    zassCExpr n = scaleLieList (1 / (n : ℚ)) (zassFExpr (n - 1) (n - 1)) := by
  rw [zassCExpr]; split_ifs with hlt hn4
  · omega
  · exact congrArg _ (by simpa [show 1 + (n - 2) = n - 1 by omega] using
      (zassFExpr_add_eq (s := 1) (d := n - 2) (k := n - 1) (by omega) (by omega) (by omega)).symm)
  · exact congrArg _ (by simpa [show (n - 1) / 2 + (n - 1 - (n - 1) / 2) = n - 1 by omega] using
      (zassFExpr_add_eq (s := (n - 1) / 2) (d := n - 1 - (n - 1) / 2) (k := n - 1)
        (by omega) (by omega) (by omega)).symm)

/-- Every Lie tree in `zassFExpr m k` has homogeneous degree `k + 1`. -/
theorem zassFExpr_deg (m : ℕ) : ∀ k, ∀ p ∈ zassFExpr m k, p.2.deg = k + 1 := by
  induction m with
  | zero => intro k p hp; simp [zassFExpr] at hp
  | succ m ih =>
    cases m with
    | zero =>
      intro k p hp; simp only [zassFExpr, List.map_map, List.mem_map, Function.comp_def,
        List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩; simp; omega
    | succ r =>
      intro k p hp; rw [zassFExpr] at hp; rcases List.mem_flatMap.mp hp with ⟨j, hj, hpj⟩
      rw [List.mem_range] at hj
      have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < r + 2)).mp (by omega : j + 1 ≤ k / (r + 2))
      have hm : (j + 1) * (r + 2) = (r + 2) * j + (r + 2) := by ring
      rw [deg_scaleLieList (deg_adPowLieList (deg_scaleLieList (ih (r + 1)))
        (ih (k - (r + 2) * j)) j) p hpj, Nat.mul_comm j (r + 2)]; omega

/-- Every Lie tree in `zassCExpr n` has homogeneous degree `n`. -/
theorem zassCExpr_deg {n : ℕ} {p : ℚ × BinaryLieExpr} (hp : p ∈ zassCExpr n) : p.2.deg = n := by
  by_cases hn : n < 2; · simp [zassCExpr, hn] at hp
  · rw [zassCExpr_eq_scale_pred (by omega)] at hp
    have := deg_scaleLieList (zassFExpr_deg (n - 1) (n - 1)) p hp; omega

/-- Evaluated stage-`m` auxiliary Zassenhaus Lie polynomial `f_{m, k}(A, B)`. -/
noncomputable def zassF (m k : ℕ) (A B : 𝒜) : 𝒜 := evalBinaryLieList (zassFExpr m k) A B

/-- Definitional equation for `zassF`. -/
theorem zassF_def (m k : ℕ) (A B : 𝒜) : zassF m k A B = evalBinaryLieList (zassFExpr m k) A B := by
  rw [zassF]

/-- Evaluated degree-`n` Zassenhaus exponent `C_n(A, B)`. -/
noncomputable def zassC (n : ℕ) (A B : 𝒜) : 𝒜 := evalBinaryLieList (zassCExpr n) A B

/-- Definitional equation for `zassC`. -/
theorem zassC_def (n : ℕ) (A B : 𝒜) : zassC n A B = evalBinaryLieList (zassCExpr n) A B := by
  rw [zassC]

/-- Stage-1 formula for `f_{1, k}(A, B)` as a linear combination of `ad_B^(k - j) ad_A^j B`. -/
theorem zassF_one (k : ℕ) (A B : 𝒜) : zassF 1 k A B = ∑ j ∈ Finset.Icc 1 k,
    ((-1 : ℝ) ^ k / ((j ! : ℝ) * ((k - j)! : ℝ))) • adPow B (k - j) (adPow A j B) := by
  rw [zassF_def, zassFExpr, evalBinaryLieList_def, List.map_map,
    show (fun p : ℚ × BinaryLieExpr => (p.1 : ℝ) • p.2.eval A B) ∘ _ = fun j =>
      ((-1 : ℝ) ^ k / ((j ! : ℝ) * ((k - j)! : ℝ))) • adPow B (k - j) (adPow A j B) by ext j; simp,
    list_sum_range_shift k (by omega), Nat.add_sub_cancel_left]

/-- For `2 ≤ n ≤ 4`, `C_n(A, B) = (1 / n) • f_{1, n - 1}(A, B)`. -/
theorem zassC_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (A B : 𝒜) :
    zassC n A B = (1 / (n : ℝ)) • zassF 1 (n - 1) A B := by
  simp [zassC_def, zassF_def, zassCExpr, show ¬ n < 2 by omega, hn4, eval_scaleLieList]

/-- For `n ≥ 5`, `C_n(A, B) = (1 / n) • f_{⌊(n - 1) / 2⌋, n - 1}(A, B)`. -/
theorem zassC_of_five_le {n : ℕ} (hn : 5 ≤ n) (A B : 𝒜) :
    zassC n A B = (1 / (n : ℝ)) • zassF ((n - 1) / 2) (n - 1) A B := by
  simp [zassC_def, zassF_def, zassCExpr, show ¬ n < 2 by omega, show ¬ n ≤ 4 by omega,
    eval_scaleLieList]

/-- Uniform stage identity `C_n(A, B) = (1 / n) • f_{n - 1, n - 1}(A, B)` for all `n ≥ 2`. -/
theorem zassC_eq_zassF_pred {n : ℕ} (hn : 2 ≤ n) (A B : 𝒜) :
    zassC n A B = (1 / (n : ℝ)) • zassF (n - 1) (n - 1) A B := by
  rw [zassC_def, zassCExpr_eq_scale_pred hn, eval_scaleLieList, ← zassF_def]; simp

/-- Recursive relation for `f_{m, k}(A, B)` at every stage `m ≥ 2`. -/
theorem zassF_rec {m k : ℕ} (hm : 2 ≤ m) (A B : 𝒜) : zassF m k A B = ∑ j ∈ Finset.range (k / m),
    ((-1 : ℝ) ^ j / (j ! : ℝ)) • adPow (zassC m A B) j (zassF (m - 1) (k - m * j) A B) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hc : scaleLieList (1 / ((r + 2 : ℕ) : ℚ)) (zassFExpr (r + 1) (r + 1)) =
      zassCExpr (r + 2) := (zassCExpr_eq_scale_pred (n := r + 2) (by omega)).symm
  rw [zassF_def, zassFExpr, eval_flatMap_range]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_scaleLieList, eval_adPowLieList, hc, ← zassC_def, ← zassF_def]; simp

/-- Skew-adjointness of `zassF m k A B` for skew-adjoint `A` and `B`. -/
theorem zassF_mem_skewAdjoint [StarRing 𝒜] [TopologicalSpace 𝒜] [T2Space 𝒜] [ContinuousStar 𝒜]
    [ContinuousSMul ℝ 𝒜] (m k : ℕ) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    zassF m k A B ∈ skewAdjoint 𝒜 := evalBinaryLieList_mem_skewAdjoint (zassFExpr m k) hA hB

/-- Skew-adjointness of `zassC n A B` for skew-adjoint `A` and `B`. -/
theorem zassC_mem_skewAdjoint [StarRing 𝒜] [TopologicalSpace 𝒜] [T2Space 𝒜] [ContinuousStar 𝒜]
    [ContinuousSMul ℝ 𝒜] (n : ℕ) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    zassC n A B ∈ skewAdjoint 𝒜 := evalBinaryLieList_mem_skewAdjoint (zassCExpr n) hA hB

/-- Explicit formula `C_2(A, B) = -(1 / 2) • [A, B]`. -/
theorem zassC_two (A B : 𝒜) : zassC 2 A B = -(1 / 2 : ℝ) • (A * B - B * A) := by
  rw [zassC_of_le_four (by omega) (by omega), zassF_one]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.factorial_one,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, adPow_zero, adPow_succ, smul_smul]; norm_num

/-- Explicit Hall-basis formula `C_3(A, B) = (1 / 6) • [A, [A, B]] + (1 / 3) • [B, [A, B]]`. -/
theorem zassC_three (A B : 𝒜) :
    zassC 3 A B = (1 / 6 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A) +
      (1 / 3 : ℝ) • (B * (A * B - B * A) - (A * B - B * A) * B) := by
  rw [zassC_of_le_four (by omega) (by omega), zassF_one,
    show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, even_two, Even.neg_pow, one_pow, Nat.factorial_one, Nat.factorial_two,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat, mul_one, div_one, adPow_zero, adPow_succ,
    smul_add, smul_smul]; norm_num; abel

/-- Explicit Hall-basis formula
`C_4(A, B) = -(1 / 24) • ad_A^3 B - (1 / 8) • [B, ad_A^2 B] - (1 / 8) • ad_B^2 [A, B]`. -/
theorem zassC_four (A B : 𝒜) :
    zassC 4 A B = -(1 / 24 : ℝ) • adPow A 3 B - (1 / 8 : ℝ) • (B * adPow A 2 B - adPow A 2 B * B) -
      (1 / 8 : ℝ) • adPow B 2 (A * B - B * A) := by
  rw [zassC_of_le_four (by omega) (by omega), zassF_one,
    show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.factorial_zero,
    show (2 ! : ℝ) = 2 by norm_num [Nat.factorial], show (3 ! : ℝ) = 6 by norm_num [Nat.factorial],
    Nat.cast_one, mul_one, one_mul, adPow_zero, smul_add, smul_smul,
    show adPow A 1 B = A * B - B * A by simp,
    show adPow B 1 (adPow A 2 B) = B * adPow A 2 B - adPow A 2 B * B by simp]; norm_num; module

end ZassenhausAlgorithm

section EvolutionAndBounds

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]

/-- Higher-order Zassenhaus factor product `exp (t^2 • C_2(A, B)) * ⋯ * exp (t^q • C_q(A, B))`. -/
noncomputable def zassCorrProd : ℕ → ℝ → 𝒜 → 𝒜 → 𝒜
  | 0, _, _, _ => 1
  | 1, _, _, _ => 1
  | q + 2, t, A, B => zassCorrProd (q + 1) t A B * exp (t ^ (q + 2) • zassC (q + 2) A B)

/-- Definitional step for `zassCorrProd` at `q + 2`. -/
theorem zassCorrProd_add_two (q : ℕ) (t : ℝ) (A B : 𝒜) : zassCorrProd (q + 2) t A B =
    zassCorrProd (q + 1) t A B * exp (t ^ (q + 2) • zassC (q + 2) A B) := by rw [zassCorrProd]
@[simp] theorem zassCorrProd_zero (t : ℝ) (A B : 𝒜) : zassCorrProd 0 t A B = 1 := by
  rw [zassCorrProd]
@[simp] theorem zassCorrProd_one (t : ℝ) (A B : 𝒜) : zassCorrProd 1 t A B = 1 := by
  rw [zassCorrProd]
@[simp] theorem zassCorrProd_two (t : ℝ) (A B : 𝒜) :
    zassCorrProd 2 t A B = exp (t ^ 2 • zassC 2 A B) := by
  rw [zassCorrProd_add_two, zassCorrProd_one, one_mul]
@[simp] theorem zassCorrProd_three (t : ℝ) (A B : 𝒜) :
    zassCorrProd 3 t A B = exp (t ^ 2 • zassC 2 A B) * exp (t ^ 3 • zassC 3 A B) := by
  rw [zassCorrProd_add_two, zassCorrProd_two]
@[simp] theorem zassCorrProd_at_zero (q : ℕ) (A B : 𝒜) : zassCorrProd q 0 A B = 1 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  induction q with | zero => simp | succ q ih => cases q <;> simp [zassCorrProd_add_two, ih]

/-- Truncated Zassenhaus product approximation
`exp (t • A) * exp (t • B) * exp (t^2 • C_2(A, B)) * ⋯ * exp (t^q • C_q(A, B))`. -/
noncomputable def zassApprox (q : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  exp (t • A) * exp (t • B) * zassCorrProd q t A B

/-- Definitional equation for `zassApprox`. -/
theorem zassApprox_def (q : ℕ) (t : ℝ) (A B : 𝒜) :
    zassApprox q t A B = exp (t • A) * exp (t • B) * zassCorrProd q t A B := by rw [zassApprox]

/-- Termwise degree-`< q` Taylor truncation order `n_{j, d} = ⌊(q - 1 - d) / j⌋ + 1`. -/
def zassOrder (q j d : ℕ) : ℕ := (q - 1 - d) / j + 1

/-- Definitional equation for `zassOrder`. -/
theorem zassOrder_def (q j d : ℕ) : zassOrder q j d = (q - 1 - d) / j + 1 := by rw [zassOrder]

/-- Syntactic Lie polynomial list for the degree-`r` (`t^r`) coefficient of `Z_{j, 0}(t)`. -/
def zassZ0Expr (q j r : ℕ) : List (ℚ × BinaryLieExpr) :=
  if j < 2 ∨ q < j ∨ r < j - 1 ∨ q ≤ r then []
  else if j = q then scaleLieList (q : ℚ) (zassCExpr q)
  else if r = j - 1 then scaleLieList (j : ℚ) (zassCExpr j)
  else (List.range (r / j)).flatMap fun k => scaleLieList (1 / (k ! : ℚ))
      (adPowLieList (zassCExpr j) k (zassZ0Expr q (j + 1) (r - j * k)))
termination_by q - j
decreasing_by omega

/-- Every Lie tree in `zassZ0Expr q j r` has homogeneous degree `r + 1`. -/
theorem zassZ0Expr_deg (q j r : ℕ) : ∀ p ∈ zassZ0Expr q j r, p.2.deg = r + 1 := by
  rw [zassZ0Expr]; split_ifs with hbad hjq hrj
  · intro _ hp; simp at hp
  · intro p hp; have := deg_scaleLieList (fun _ hq => zassCExpr_deg hq) p hp; omega
  · intro p hp; have := deg_scaleLieList (fun _ hq => zassCExpr_deg hq) p hp; omega
  · intro p hp; rcases List.mem_flatMap.mp hp with ⟨k, hk, hpk⟩; rw [List.mem_range] at hk
    have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < j)).mp (by omega : k + 1 ≤ r / j)
    have hm : (k + 1) * j = j * k + j := by ring
    rw [deg_scaleLieList (deg_adPowLieList (fun _ hc => zassCExpr_deg hc)
      (zassZ0Expr_deg q (j + 1) (r - j * k)) k) p hpk, Nat.mul_comm k j]; omega
termination_by q - j
decreasing_by omega

/-- Evaluated degree-`r` coefficient of `Z_{j, 0}(t)`. -/
noncomputable def zassZ0Coeff (q j r : ℕ) (A B : 𝒜) : 𝒜 := evalBinaryLieList (zassZ0Expr q j r) A B

/-- Definitional equation for `zassZ0Coeff`. -/
theorem zassZ0Coeff_def (q j r : ℕ) (A B : 𝒜) :
    zassZ0Coeff q j r A B = evalBinaryLieList (zassZ0Expr q j r) A B := by rw [zassZ0Coeff]

/-- Degree-`< q` truncated polynomial part `Z_{j, 0}(t) = ∑_{r=0}^{q-1} t^r • Z_{j, 0, r}`. -/
noncomputable def zassZ0 (q j : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ r ∈ Finset.range q, t ^ r • zassZ0Coeff q j r A B

/-- Definitional equation for `zassZ0`. -/
theorem zassZ0_def (q j : ℕ) (t : ℝ) (A B : 𝒜) :
    zassZ0 q j t A B = ∑ r ∈ Finset.range q, t ^ r • zassZ0Coeff q j r A B := by rw [zassZ0]

/-- Degree-`< q` polynomial part `M_{1,0}(t)` of `M_1(t)`. -/
noncomputable def zassM10 (q : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ n ∈ Finset.Icc 1 (q - 1), t ^ n • ∑ j ∈ Finset.range (n + 1),
    (1 / ((j ! : ℝ) * ((n - j)! : ℝ))) • adPow (-B) j (adPow (-A) (n - j) B)

/-- Definitional equation for `zassM10`. -/
theorem zassM10_def (q : ℕ) (t : ℝ) (A B : 𝒜) :
    zassM10 q t A B = ∑ n ∈ Finset.Icc 1 (q - 1), t ^ n • ∑ j ∈ Finset.range (n + 1),
      (1 / ((j ! : ℝ) * ((n - j)! : ℝ))) • adPow (-B) j (adPow (-A) (n - j) B) := by rw [zassM10]

private theorem adPow_neg_left_real (X Y : 𝒜) (k : ℕ) :
    adPow (-X) k Y = (-1 : ℝ) ^ k • adPow X k Y := by
  rw [show (-X : 𝒜) = (-1 : ℝ) • X from (neg_one_smul ℝ X).symm, adPow_smul_left]

private theorem zassM10_drop_top {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (A B : 𝒜) :
    t ^ n • (∑ j ∈ Finset.range (n + 1),
        (1 / ((j ! : ℝ) * ((n - j)! : ℝ))) • adPow (-B) j (adPow (-A) (n - j) B)) =
      ∑ j ∈ Finset.range n,
        (t ^ n / ((j ! : ℝ) * ((n - j)! : ℝ))) • adPow (-B) j (adPow (-A) (n - j) B) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ, Nat.sub_self, adPow_zero, adPow_neg_left_real B B (r + 1), adPow_self,
    smul_zero, smul_zero, add_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring

/-- Expression of `M_{1,0}(t)` in terms of `f_{1, n}(A, B)`. -/
theorem zassM10_eq_sum_zassF_one (q : ℕ) (t : ℝ) (A B : 𝒜) :
    zassM10 q t A B = ∑ n ∈ Finset.Icc 1 (q - 1), t ^ n • zassF 1 n A B := by
  rw [zassM10_def]; refine Finset.sum_congr rfl fun n hn => ?_
  rw [zassM10_drop_top (Finset.mem_Icc.mp hn).1, zassF_one, Finset.smul_sum]
  refine Finset.sum_bij (fun j _ => n - j)
    (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun j₁ hj₁ j₂ hj₂ _ => by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact ⟨n - k, Finset.mem_range.mpr (by omega),
      by omega⟩) fun j hj => ?_
  rw [Finset.mem_range] at hj; rw [show n - (n - j) = j by omega, adPow_neg_left_real B,
    adPow_neg_left_real A, adPow_smul_right, smul_smul, smul_smul, smul_smul]; congr 1
  rw [mul_assoc _ ((-1 : ℝ) ^ j), ← pow_add, show j + (n - j) = n by omega]; ring

private theorem zassZ0_eq_Icc {q j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q) (t : ℝ) (A B : 𝒜) :
    zassZ0 q j t A B = ∑ r ∈ Finset.Icc (j - 1) (q - 1), t ^ r • zassZ0Coeff q j r A B := by
  rw [zassZ0_def]
  refine (Finset.sum_subset (fun r hr => by rw [Finset.mem_Icc] at hr; simp; omega) ?_).symm
  intro r hr hnot; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hnot
  rw [zassZ0Coeff_def, zassZ0Expr, ite_eq_left_iff.mpr fun h =>
    (h (Or.inr (Or.inr (Or.inl (by omega))))).elim]; simp [evalBinaryLieList_def]

private theorem zassZ0Coeff_self {q : ℕ} (hq : 2 ≤ q) (A B : 𝒜) :
    zassZ0Coeff q q (q - 1) A B = (q : ℝ) • zassC q A B := by
  rw [zassZ0Coeff_def, zassZ0Expr, ite_eq_right_iff.mpr fun h => by omega,
    ite_eq_left_iff.mpr fun h => (h rfl).elim, eval_scaleLieList, ← zassC_def]; simp

private theorem zassZ0Coeff_lead {q j : ℕ} (hj2 : 2 ≤ j) (hjq : j < q) (A B : 𝒜) :
    zassZ0Coeff q j (j - 1) A B = (j : ℝ) • zassC j A B := by
  rw [zassZ0Coeff_def, zassZ0Expr, ite_eq_right_iff.mpr fun h => by omega,
    ite_eq_right_iff.mpr fun h => by omega, ite_eq_left_iff.mpr fun h => (h rfl).elim,
    eval_scaleLieList, ← zassC_def]; simp

private theorem zassZ0Coeff_rec {q j r : ℕ} (hj2 : 2 ≤ j) (hjq : j < q) (hjr : j ≤ r)
    (hrq : r < q) (A B : 𝒜) : zassZ0Coeff q j r A B = ∑ k ∈ Finset.range (r / j),
      (1 / (k ! : ℝ)) • adPow (zassC j A B) k (zassZ0Coeff q (j + 1) (r - j * k) A B) := by
  rw [zassZ0Coeff_def, zassZ0Expr, ite_eq_right_iff.mpr fun h => by omega,
    ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega,
    eval_flatMap_range]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_scaleLieList, eval_adPowLieList, ← zassC_def, ← zassZ0Coeff_def]; simp

private theorem zassZ0Coeff_eq_zassF (q j r : ℕ) (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (hjr : j - 1 ≤ r) (hrq : r < q) (A B : 𝒜) : zassZ0Coeff q j r A B = zassF (j - 1) r A B := by
  by_cases heq : j = q
  · subst heq; obtain rfl : r = j - 1 := by omega
    rw [zassZ0Coeff_self hj2, zassC_eq_zassF_pred hj2, smul_smul,
      mul_one_div_cancel (by positivity : (j : ℝ) ≠ 0), one_smul]
  · have hlt : j < q := by omega
    by_cases hrlead : r = j - 1
    · subst hrlead; rw [zassZ0Coeff_lead hj2 hlt, zassC_eq_zassF_pred hj2, smul_smul,
        mul_one_div_cancel (by positivity : (j : ℝ) ≠ 0), one_smul]
    · rw [zassZ0Coeff_rec hj2 hlt (by omega) hrq]
      have hadsum (k : ℕ) (s : Finset ℕ) (f : ℕ → 𝒜) :
          adPow (zassC j A B) k (∑ i ∈ s, f i) = ∑ i ∈ s, adPow (zassC j A B) k (f i) := by
        classical induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, adPow_add_right, ih, Finset.sum_insert ha]
      have hih : ∀ k ∈ Finset.range (r / j),
          (1 / (k ! : ℝ)) • adPow (zassC j A B) k (zassZ0Coeff q (j + 1) (r - j * k) A B) =
          ∑ i ∈ Finset.range (r / j - k), ((1 / (k ! : ℝ)) * ((-1 : ℝ) ^ i / (i ! : ℝ))) •
            adPow (zassC j A B) (k + i) (zassF (j - 1) (r - j * (k + i)) A B) := fun k hk => by
        rw [Finset.mem_range] at hk
        have hjk : (k + 1) * j ≤ r := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        have hmul : (k + 1) * j = j * k + j := by ring
        have hdiv : (r - j * k) / j = r / j - k := by
          have hadd := Nat.add_mul_div_right (r - j * k) k (by omega : 0 < j)
          rw [show r - j * k + k * j = r by rw [mul_comm k j]; omega] at hadd; omega
        rw [zassZ0Coeff_eq_zassF q (j + 1) (r - j * k) (by omega) (by omega) (by omega) (by omega),
          Nat.add_sub_cancel, zassF_rec hj2, hdiv, hadsum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [adPow_smul_right, smul_smul, ← adPow_add,
          show r - j * k - j * i = r - j * (k + i) by rw [Nat.mul_add]; omega]
      rw [Finset.sum_congr rfl hih, Finset.sum_sigma']
      trans ∑ s ∈ Finset.range (r / j), ∑ k ∈ Finset.range (s + 1),
          ((1 / (k ! : ℝ)) * ((-1 : ℝ) ^ (s - k) / ((s - k)! : ℝ))) •
            adPow (zassC j A B) s (zassF (j - 1) (r - j * s) A B)
      · rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
          (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
          (fun ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ heq' => by
            rcases Sigma.mk.inj_iff.mp heq' with ⟨h1, h2⟩
            change k₁ + i₁ = k₂ + i₂ at h1; have hk : k₁ = k₂ := eq_of_heq h2
            subst hk; exact Sigma.ext rfl (heq_of_eq (show i₁ = i₂ by omega)))
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            exact ⟨⟨p.2, p.1 - p.2⟩, by simp; omega, Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩)
          (fun p _ => by dsimp; rw [Nat.add_sub_cancel_left])
      · have halt (s : ℕ) : (∑ k ∈ Finset.range (s + 1),
            (1 / (k ! : ℝ)) * ((-1 : ℝ) ^ (s - k) / ((s - k)! : ℝ))) = if s = 0 then 1 else 0 := by
          by_cases hs : s = 0; · subst hs; simp
          · rw [ite_eq_right_iff.mpr fun h => (hs h).elim]
            have hterm : ∀ k ∈ Finset.range (s + 1),
                (1 / (k ! : ℝ)) * ((-1 : ℝ) ^ (s - k) / ((s - k)! : ℝ)) =
                (1 / (s ! : ℝ)) * ((1 : ℝ) ^ k * (-1 : ℝ) ^ (s - k) * (s.choose k : ℝ)) := by
              intro k hk; rw [Finset.mem_range] at hk
              have hch : ((s.choose k : ℝ) * (k ! : ℝ) * ((s - k)! : ℝ)) = (s ! : ℝ) := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ s)
              have hsf : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
              have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hskf : ((s - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [hsf, hkf, hskf]; rw [← hch]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, add_neg_cancel,
              zero_pow hs, mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs; rw [← Finset.sum_smul, halt]; simp only [hs, ↓reduceIte, zero_smul]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)))
termination_by q - j
decreasing_by omega

/-- Order-matching identity `M_{1,0}(t) = Z_{2,0}(t)` for all `q ≥ 2` and `t : ℝ`. -/
theorem zassM10_eq_zassZ0 {q : ℕ} (hq : 2 ≤ q) (t : ℝ) (A B : 𝒜) :
    zassM10 q t A B = zassZ0 q 2 t A B := by
  rw [zassM10_eq_sum_zassF_one, zassZ0_eq_Icc (by omega) hq]
  refine Finset.sum_congr rfl fun r hr => ?_; have hr' := Finset.mem_Icc.mp hr
  rw [zassZ0Coeff_eq_zassF q 2 r (by omega) hq hr'.1 (by omega) A B]

private def zassM11BoundList (q : ℕ) : List (ℚ × BinaryLieExpr) :=
  (((List.range (q - 1)).map (· + 1)).map fun n =>
      (1 / (((q + 1 : ℕ) : ℚ) * (n ! : ℚ) * ((q - n)! : ℚ)),
        .adPowExpr (q - n) .genB (.adPowExpr n .genA .genB))) ++
    [(1 / ((q + 1)! : ℚ), .adPowExpr q .genA .genB)]

private def zassPairBoundList (q j d : ℕ) : List (ℚ × BinaryLieExpr) :=
  let ord := zassOrder q j d
  flattenPolyNormComb [(1 / (((j * ord + d + 1 : ℕ) : ℚ) * (ord ! : ℚ)),
    adPowLieList (zassCExpr j) ord (zassZ0Expr q (j + 1) d))]

/-- Syntactic list of nonnegative rational weights and degree-`p` nested commutators forming
`D_p^{[q]}(A, B)` in the polynomial Zassenhaus error bound. -/
def zassBoundCoeffList (q p : ℕ) : List (ℚ × BinaryLieExpr) :=
  (if p = q + 1 then zassM11BoundList q else []) ++
    ((List.range (q - 2)).map (· + 2)).flatMap fun j =>
      ((List.range (q - j)).map (· + j)).flatMap fun d =>
        if j * zassOrder q j d + d + 1 = p then zassPairBoundList q j d else []

/-- Every entry in `zassBoundCoeffList q p` has nonnegative weight and homogeneous degree `p`. -/
theorem zassBoundCoeffList_mem {q p : ℕ} {x : ℚ × BinaryLieExpr}
    (hx : x ∈ zassBoundCoeffList q p) : 0 ≤ x.1 ∧ x.2.deg = p := by
  rw [zassBoundCoeffList, List.mem_append] at hx; rcases hx with hm | hz
  · split_ifs at hm with hp
    · subst hp; rw [zassM11BoundList, List.mem_append] at hm; rcases hm with hsum | htop
      · simp only [List.map_map, List.mem_map, Function.comp_def, List.mem_range] at hsum
        rcases hsum with ⟨n, hn, rfl⟩; exact ⟨by positivity, by simp; omega⟩
      · simp only [List.mem_singleton] at htop; subst htop; exact ⟨by positivity, by simp⟩
    · simp at hm
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨j, ⟨_, _, rfl⟩, d, ⟨_, _, rfl⟩, hmem⟩; split_ifs at hmem with hp
    · subst hp; refine flattenPolyNormComb_mem _ (fun b hb => ?_) x hmem
      simp only [List.mem_singleton] at hb; subst hb; refine ⟨by positivity, fun u hu => ?_⟩
      rw [deg_adPowLieList (fun _ hc => zassCExpr_deg hc) (zassZ0Expr_deg q _ _) _ u hu,
        Nat.mul_comm]; omega
    · simp at hmem

omit [NormedAlgebra ℝ 𝒜] in
/-- Evaluated homogeneous degree-`p` commutator-norm combination `D_p^{[q]}(A, B)`. -/
noncomputable def zassBoundCoeff (q p : ℕ) (A B : 𝒜) : ℝ :=
  evalBinaryNormComb (zassBoundCoeffList q p) A B

omit [NormedAlgebra ℝ 𝒜] in
/-- Definitional equation for `zassBoundCoeff`. -/
theorem zassBoundCoeff_def (q p : ℕ) (A B : 𝒜) :
    zassBoundCoeff q p A B = evalBinaryNormComb (zassBoundCoeffList q p) A B := by
  rw [zassBoundCoeff]

section CompleteSpaceBounds

variable [CompleteSpace 𝒜]

private theorem exp_neg_smul_mul_exp_smul (t : ℝ) (X : 𝒜) : exp (-(t • X)) * exp (t • X) = 1 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  rw [← exp_add_of_commute (Commute.refl (t • X)).neg_left, neg_add_cancel, exp_zero]

private theorem exp_smul_mul_exp_neg_smul (t : ℝ) (X : 𝒜) : exp (t • X) * exp (-(t • X)) = 1 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  rw [← exp_add_of_commute (Commute.refl (t • X)).neg_right, add_neg_cancel, exp_zero]

private theorem expAd_add (X Y Z : 𝒜) : expAd X (Y + Z) = expAd X Y + expAd X Z := by
  simp only [expAd_apply, mul_add, add_mul]

private theorem expAd_smul (r : ℝ) (X Y : 𝒜) : expAd X (r • Y) = r • expAd X Y := by
  simp only [expAd_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private theorem expAd_sum {ι : Type*} (s : Finset ι) (X : 𝒜) (f : ι → 𝒜) :
    expAd X (∑ i ∈ s, f i) = ∑ i ∈ s, expAd X (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [expAd_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, expAd_add, ih, Finset.sum_insert ha]

/-- Unitary invariance of the Zassenhaus truncation error for skew-adjoint `A, B`. -/
theorem zassApprox_error_eq_reduced [StarRing 𝒜] [CStarRing 𝒜] (q : ℕ) (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) - zassApprox q t A B‖ =
      ‖exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)) - zassCorrProd q t A B‖ := by
  have hu : exp (-(t • B)) * exp (-(t • A)) ∈ unitary 𝒜 := mul_mem
    (exp_mem_unitary_of_skewAdjoint (neg_mem (smul_mem_skewAdjoint hB)))
    (exp_mem_unitary_of_skewAdjoint (neg_mem (smul_mem_skewAdjoint hA)))
  rw [← CStarRing.norm_mem_unitary_mul (exp (t • (A + B)) - zassApprox q t A B) hu]
  congr 1; rw [mul_sub, zassApprox_def]; congr 1
  calc (exp (-(t • B)) * exp (-(t • A))) * (exp (t • A) * exp (t • B) * zassCorrProd q t A B)
      = exp (-(t • B)) * (exp (-(t • A)) * exp (t • A)) * exp (t • B) * zassCorrProd q t A B := by
        simp only [mul_assoc]
    _ = (exp (-(t • B)) * exp (t • B)) * zassCorrProd q t A B := by
        rw [exp_neg_smul_mul_exp_smul, mul_one, mul_assoc]
    _ = zassCorrProd q t A B := by rw [exp_neg_smul_mul_exp_smul, one_mul]

/-- Left-logarithmic ODE generator `M_1(t) = -B + exp (-t ad_B) (exp (-t ad_A) B)`. -/
noncomputable def zassGenM1 (t : ℝ) (A B : 𝒜) : 𝒜 :=
  -B + expAd (-(t • B)) (expAd (-(t • A)) B)

omit [CompleteSpace 𝒜] in
/-- Definitional equation for `zassGenM1`. -/
theorem zassGenM1_def (t : ℝ) (A B : 𝒜) :
    zassGenM1 t A B = -B + expAd (-(t • B)) (expAd (-(t • A)) B) := by rw [zassGenM1]

/-- Iterated operator-adjoint action `exp (t^2 ad_{C_2}) ⋯ exp (t^m ad_{C_m}) Y`. -/
noncomputable def iterExpAdZass : ℕ → ℝ → 𝒜 → 𝒜 → 𝒜 → 𝒜
  | 0, _, _, _, Y => Y
  | 1, _, _, _, Y => Y
  | m + 2, t, A, B, Y => iterExpAdZass (m + 1) t A B (expAd (t ^ (m + 2) • zassC (m + 2) A B) Y)

omit [CompleteSpace 𝒜] in
@[simp] theorem iterExpAdZass_zero (t : ℝ) (A B Y : 𝒜) : iterExpAdZass 0 t A B Y = Y := by
  rw [iterExpAdZass]
omit [CompleteSpace 𝒜] in
@[simp] theorem iterExpAdZass_one (t : ℝ) (A B Y : 𝒜) : iterExpAdZass 1 t A B Y = Y := by
  rw [iterExpAdZass]
omit [CompleteSpace 𝒜] in
theorem iterExpAdZass_add_two (m : ℕ) (t : ℝ) (A B Y : 𝒜) : iterExpAdZass (m + 2) t A B Y =
    iterExpAdZass (m + 1) t A B (expAd (t ^ (m + 2) • zassC (m + 2) A B) Y) := by
  rw [iterExpAdZass]

/-- Left-logarithmic ODE generator `M_2(t)` of `zassCorrProd q t A B`. -/
noncomputable def zassGenM2 (q : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 2 q, ((j : ℝ) * t ^ (j - 1)) • iterExpAdZass (j - 1) t A B (zassC j A B)

omit [CompleteSpace 𝒜] in
/-- Definitional equation for `zassGenM2`. -/
theorem zassGenM2_def (q : ℕ) (t : ℝ) (A B : 𝒜) : zassGenM2 q t A B = ∑ j ∈ Finset.Icc 2 q,
    ((j : ℝ) * t ^ (j - 1)) • iterExpAdZass (j - 1) t A B (zassC j A B) := by rw [zassGenM2]

omit [CompleteSpace 𝒜] in
/-- Explicit leading-term split of `zassGenM2` for `q ≥ 2`. -/
theorem zassGenM2_eq_two_add_sum {q : ℕ} (hq : 2 ≤ q) (t : ℝ) (A B : 𝒜) :
    zassGenM2 q t A B = ((2 : ℝ) * t) • zassC 2 A B + ∑ j ∈ Finset.Icc 3 q,
      ((j : ℝ) * t ^ (j - 1)) • iterExpAdZass (j - 1) t A B (zassC j A B) := by
  rw [zassGenM2_def, show Finset.Icc 2 q = insert 2 (Finset.Icc 3 q) by ext x; simp; omega,
    Finset.sum_insert (by simp)]; simp

private theorem expAd_mem_skewAdjoint [StarRing 𝒜] [CStarRing 𝒜] {X Y : 𝒜}
    (hX : X ∈ skewAdjoint 𝒜) (hY : Y ∈ skewAdjoint 𝒜) : expAd X Y ∈ skewAdjoint 𝒜 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hu : exp X ∈ unitary 𝒜 := exp_mem_unitary_of_skewAdjoint hX
  have hinv : exp X * exp (-X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have hstar1 : star (exp X) = exp (-X) := left_inv_eq_right_inv (Unitary.mem_iff.mp hu).1 hinv
  have hstar2 : star (exp (-X)) = exp X := by simpa using (congrArg star hstar1).symm
  rw [expAd_apply, skewAdjoint.mem_iff]
  simp only [star_mul, hstar1, hstar2, skewAdjoint.mem_iff.mp hY]; noncomm_ring

private theorem iterExpAdZass_smul (m : ℕ) (t r : ℝ) (A B Y : 𝒜) :
    iterExpAdZass m t A B (r • Y) = r • iterExpAdZass m t A B Y := by
  induction m generalizing Y with
  | zero => simp
  | succ m ih => cases m with
    | zero => simp
    | succ k => rw [iterExpAdZass_add_two, expAd_smul, ih, ← iterExpAdZass_add_two]

private theorem iterExpAdZass_add (m : ℕ) (t : ℝ) (A B Y Z : 𝒜) :
    iterExpAdZass m t A B (Y + Z) = iterExpAdZass m t A B Y + iterExpAdZass m t A B Z := by
  induction m generalizing Y Z with
  | zero => simp
  | succ m ih => cases m with
    | zero => simp
    | succ k => rw [iterExpAdZass_add_two, expAd_add, ih, ← iterExpAdZass_add_two,
        ← iterExpAdZass_add_two]

private theorem continuous_finset_sum_aux {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `t ↦ zassGenM1 t A B`. -/
theorem continuous_zassGenM1 (A B : 𝒜) : Continuous (fun t : ℝ => zassGenM1 t A B) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  simp_rw [zassGenM1_def, expAd_apply]; fun_prop

/-- Continuity of `t ↦ zassGenM2 q t A B`. -/
theorem continuous_zassGenM2 (q : ℕ) (A B : 𝒜) : Continuous (fun t : ℝ => zassGenM2 q t A B) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hiter (m : ℕ) {f : ℝ → 𝒜} (hf : Continuous f) :
      Continuous (fun t : ℝ => iterExpAdZass m t A B (f t)) := by
    induction m generalizing f with
    | zero => simpa using hf
    | succ m ih => cases m with
      | zero => simpa using hf
      | succ r => simp_rw [iterExpAdZass_add_two]; exact ih (by simp_rw [expAd_apply]; fun_prop)
  simp_rw [zassGenM2_def]; exact continuous_finset_sum_aux _ fun j _ =>
    (by fun_prop : Continuous fun t : ℝ => (j : ℝ) * t ^ (j - 1)).smul
      (hiter (j - 1) continuous_const)

/-- Skew-adjointness of `zassGenM1 t A B` when `A, B` are skew-adjoint. -/
theorem zassGenM1_mem_skewAdjoint [StarRing 𝒜] [CStarRing 𝒜] (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) : zassGenM1 t A B ∈ skewAdjoint 𝒜 := by
  rw [zassGenM1_def]; exact add_mem (neg_mem hB) (expAd_mem_skewAdjoint
    (neg_mem (smul_mem_skewAdjoint hB))
    (expAd_mem_skewAdjoint (neg_mem (smul_mem_skewAdjoint hA)) hB))

/-- Skew-adjointness of `zassGenM2 q t A B` when `A, B` are skew-adjoint. -/
theorem zassGenM2_mem_skewAdjoint [StarRing 𝒜] [CStarRing 𝒜] (q : ℕ) (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) : zassGenM2 q t A B ∈ skewAdjoint 𝒜 := by
  have hiter (m : ℕ) {Y : 𝒜} (hY : Y ∈ skewAdjoint 𝒜) :
      iterExpAdZass m t A B Y ∈ skewAdjoint 𝒜 := by
    induction m generalizing Y with
    | zero => exact hY
    | succ m ih => cases m with
      | zero => exact hY
      | succ r => rw [iterExpAdZass_add_two]; exact ih (expAd_mem_skewAdjoint
          (smul_mem_skewAdjoint (zassC_mem_skewAdjoint _ hA hB)) hY)
  rw [zassGenM2_def]
  exact sum_mem fun j _ => smul_mem_skewAdjoint (hiter (j - 1) (zassC_mem_skewAdjoint j hA hB))

/-- Differential equation `F_1'(t) = M_1(t) * F_1(t)` for the reduced exact evolution. -/
theorem hasDerivAt_reduced_evolution (A B : 𝒜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s • B)) * exp (-(s • A)) * exp (s • (A + B)))
      (zassGenM1 t A B * (exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)))) t := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hdNeg (X : 𝒜) : HasDerivAt (fun s : ℝ => exp (-(s • X))) ((-X) * exp (-(t • X))) t := by
    rw [show (fun s : ℝ => exp (-(s • X))) = fun s : ℝ => exp (s • (-X)) by ext s; rw [smul_neg],
      ← smul_neg t X]; exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t
  refine (((hdNeg B).mul (hdNeg A)).mul
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A + B) t)).congr_deriv ?_
  have hcommA : A * exp (-(t • A)) = exp (-(t • A)) * A :=
    (((Commute.refl A).smul_right t).neg_right.exp_right).eq
  rw [zassGenM1_def, expAd_apply, expAd_apply, neg_neg, neg_neg]
  have hcancel : exp (-(t • B)) * (exp (-(t • A)) * B * exp (t • A)) * exp (t • B) *
      (exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B))) =
      exp (-(t • B)) * exp (-(t • A)) * B * exp (t • (A + B)) := by
    calc exp (-(t • B)) * (exp (-(t • A)) * B * exp (t • A)) * exp (t • B) *
          (exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)))
        = exp (-(t • B)) * exp (-(t • A)) * B * exp (t • A) *
            (exp (t • B) * exp (-(t • B))) * exp (-(t • A)) * exp (t • (A + B)) := by
          simp only [mul_assoc]
      _ = exp (-(t • B)) * exp (-(t • A)) * B * (exp (t • A) * exp (-(t • A))) *
            exp (t • (A + B)) := by rw [exp_smul_mul_exp_neg_smul, mul_one]; simp only [mul_assoc]
      _ = exp (-(t • B)) * exp (-(t • A)) * B * exp (t • (A + B)) := by
          rw [exp_smul_mul_exp_neg_smul, mul_one]
  rw [add_mul (-B), hcancel]
  simp only [Pi.mul_apply, neg_mul, mul_neg, mul_add, add_mul, ← mul_assoc]
  have hAmid : exp (-(t • B)) * A * exp (-(t • A)) = exp (-(t • B)) * exp (-(t • A)) * A := by
    rw [mul_assoc, hcommA, ← mul_assoc]
  rw [hAmid]; abel

/-- Differential equation `F_2'(t) = M_2(t) * F_2(t)` for `zassCorrProd q t A B`. -/
theorem hasDerivAt_zassCorrProd (q : ℕ) (A B : 𝒜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => zassCorrProd q s A B)
      (zassGenM2 q t A B * zassCorrProd q t A B) t := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hconj (m : ℕ) (Y : 𝒜) :
      iterExpAdZass m t A B Y * zassCorrProd m t A B = zassCorrProd m t A B * Y := by
    induction m generalizing Y with
    | zero => simp
    | succ m ih => cases m with
      | zero => simp
      | succ k =>
        rw [iterExpAdZass_add_two, zassCorrProd_add_two, ← mul_assoc, ih]
        simp only [expAd_apply, mul_assoc]
        rw [exp_neg_smul_mul_exp_smul (t ^ (k + 2)) (zassC (k + 2) A B), mul_one]
  induction q with
  | zero => simp_rw [zassCorrProd_zero, zassGenM2_def, show Finset.Icc 2 0 = ∅ by decide,
      Finset.sum_empty, zero_mul]; exact hasDerivAt_const t (1 : 𝒜)
  | succ q ih => cases q with
    | zero =>
      change HasDerivAt (fun s => zassCorrProd 1 s A B) (zassGenM2 1 t A B * zassCorrProd 1 t A B) t
      simp_rw [zassCorrProd_one, zassGenM2_def, show Finset.Icc 2 1 = ∅ by decide,
        Finset.sum_empty, zero_mul]; exact hasDerivAt_const t (1 : 𝒜)
    | succ r =>
      change HasDerivAt (fun s => zassCorrProd (r + 2) s A B)
        (zassGenM2 (r + 2) t A B * zassCorrProd (r + 2) t A B) t
      simp_rw [zassCorrProd_add_two]
      have hdexp : HasDerivAt (fun s : ℝ => exp (s ^ (r + 2) • zassC (r + 2) A B))
          ((((r + 2 : ℕ) : ℝ) * t ^ (r + 1)) • zassC (r + 2) A B *
            exp (t ^ (r + 2) • zassC (r + 2) A B)) t :=
        (HasDerivAt.scomp (𝕜 := ℝ) (g₁ := fun x : ℝ => exp (x • zassC (r + 2) A B))
          (h := fun x : ℝ => x ^ (r + 2)) t
          (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (zassC (r + 2) A B) (t ^ (r + 2)))
          (hasDerivAt_pow (r + 2) t)).congr_deriv (by simp [Algebra.smul_mul_assoc])
      refine (ih.mul hdexp).congr_deriv ?_
      rw [zassGenM2_def (r + 2), show Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1))
        by ext x; simp; omega, Finset.sum_insert (by simp), ← zassGenM2_def, add_comm]
      simp only [show r + 2 - 1 = r + 1 from rfl, add_mul, ← iterExpAdZass_smul, ← mul_assoc]
      rw [hconj]

/-- Remainder part `M_{1,1}(t)` of `M_1(t)` starting at order `t^q`. -/
noncomputable def zassM11 (q : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  t ^ q • (∑ n ∈ Finset.Icc 1 (q - 1),
      (1 / (n ! : ℝ)) • taylorAdRemainder (q - n) t (-B) (adPow (-A) n B)) +
    t ^ q • expAd (t • (-B)) (taylorAdRemainder q t (-A) B)

omit [CompleteSpace 𝒜] in
/-- Definitional equation for `zassM11`. -/
theorem zassM11_def (q : ℕ) (t : ℝ) (A B : 𝒜) : zassM11 q t A B =
    t ^ q • (∑ n ∈ Finset.Icc 1 (q - 1), (1 / (n ! : ℝ)) •
        taylorAdRemainder (q - n) t (-B) (adPow (-A) n B)) +
      t ^ q • expAd (t • (-B)) (taylorAdRemainder q t (-A) B) := by rw [zassM11]

/-- Exact Taylor decomposition `M_1(t) = M_{1,0}(t) + M_{1,1}(t)` for all `q ≥ 2`. -/
theorem zassGenM1_eq_add {q : ℕ} (hq : 2 ≤ q) (t : ℝ) (A B : 𝒜) :
    zassGenM1 t A B = zassM10 q t A B + zassM11 q t A B := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hselfB : expAd (t • (-B)) B = B := by
    rw [expAd_apply, smul_neg, neg_neg, (((Commute.refl B).smul_left t).neg_left.exp_left).eq,
      mul_assoc, exp_neg_smul_mul_exp_smul, mul_one]
  rw [zassGenM1_def, ← smul_neg t B, ← smul_neg t A, expAd_smul_eq (by omega : 1 ≤ q) t (-A) B,
    expAd_add, expAd_smul, expAd_sum]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, adPow_zero, hselfB]
  have hexp : ∑ k ∈ Finset.range (m + 1),
      expAd (t • (-B)) ((t ^ (k + 1) / ((k + 1)! : ℝ)) • adPow (-A) (k + 1) B) =
      ∑ i ∈ Finset.Icc 1 (m + 1), (t ^ i / (i ! : ℝ)) • expAd (t • (-B)) (adPow (-A) i B) :=
    Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => by omega)
      (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega),
        by omega⟩) (fun _ _ => by rw [expAd_smul])
  have hinner : ∑ i ∈ Finset.Icc 1 (m + 1),
      (t ^ i / (i ! : ℝ)) • expAd (t • (-B)) (adPow (-A) i B) =
      (∑ i ∈ Finset.Icc 1 (m + 1), ∑ j ∈ Finset.range (m + 2 - i),
        (t ^ (i + j) / ((j ! : ℝ) * (i ! : ℝ))) • adPow (-B) j (adPow (-A) i B)) +
      t ^ (m + 2) • ∑ i ∈ Finset.Icc 1 (m + 1),
        (1 / (i ! : ℝ)) • taylorAdRemainder (m + 2 - i) t (-B) (adPow (-A) i B) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_Icc] at hi
    rw [expAd_smul_eq (by omega : 1 ≤ m + 2 - i) t (-B) (adPow (-A) i B), smul_add, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, pow_add]; congr 1; ring
    · rw [smul_smul, smul_smul]; congr 1
      rw [div_eq_mul_inv, one_div, mul_right_comm, ← pow_add, show i + (m + 2 - i) = m + 2 by omega]
  have hpoly : (∑ i ∈ Finset.Icc 1 (m + 1), ∑ j ∈ Finset.range (m + 2 - i),
      (t ^ (i + j) / ((j ! : ℝ) * (i ! : ℝ))) • adPow (-B) j (adPow (-A) i B)) =
      zassM10 (m + 2) t A B := by
    rw [zassM10_def, show m + 2 - 1 = m + 1 from rfl, Finset.sum_congr rfl fun n hn =>
      zassM10_drop_top (Finset.mem_Icc.mp hn).1 t A B, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      rcases Sigma.mk.inj_iff.mp heq with ⟨h1, h2⟩
      change i₁ + j₁ = i₂ + j₂ at h1; have hj : j₁ = j₂ := eq_of_heq h2
      subst hj; exact Sigma.ext (show i₁ = i₂ by omega) (heq_of_eq rfl)
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      exact ⟨⟨p.1 - p.2, p.2⟩,
        (by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega),
        Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
    · intro _ _; dsimp; rw [Nat.add_sub_cancel]
  rw [hexp, hinner, hpoly, zassM11_def, show m + 2 - 1 = m + 1 from rfl]; abel

/-- Norm bound on `M_{1,1}(t)` for `q ≥ 2` and skew-adjoint `A, B`. -/
theorem norm_zassM11_le [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q) (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) : ‖zassM11 q t A B‖ ≤
      |t| ^ q * (∑ n ∈ Finset.Icc 1 (q - 1),
          (1 / ((n ! : ℝ) * ((q - n)! : ℝ))) * ‖adPow B (q - n) (adPow A n B)‖) +
        (|t| ^ q / (q ! : ℝ)) * ‖adPow A q B‖ := by
  have hnorm_neg (m n : ℕ) : ‖adPow (-B) m (adPow (-A) n B)‖ = ‖adPow B m (adPow A n B)‖ := by
    simp [adPow_neg_left_real, norm_smul]
  rw [zassM11_def]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_pow]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_))
      (by positivity)
    rw [Finset.mem_Icc] at hn; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hrem := norm_taylorAdRemainder_le (by omega : 1 ≤ q - n) t (neg_mem hB) (adPow (-A) n B)
    rw [hnorm_neg] at hrem
    exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs, abs_pow, expAd_apply,
      norm_exp_mul_mul_exp_neg (smul_mem_skewAdjoint (neg_mem hB))]
    have hrem := norm_taylorAdRemainder_le (by omega : 1 ≤ q) t (neg_mem hA) B
    rw [show ‖adPow (-A) q B‖ = ‖adPow A q B‖ by simpa using hnorm_neg 0 q] at hrem
    exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by ring)

/-- Backward recursive operators `Z_j(t)` (`2 ≤ j ≤ q`) whose `j = 2` value equals `M_2(t)`. -/
noncomputable def zassZ (q j : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  if q < j then 0
  else if j = q then ((q : ℝ) * t ^ (q - 1)) • zassC q A B
  else ((j : ℝ) * t ^ (j - 1)) • zassC j A B + expAd (t ^ j • zassC j A B) (zassZ q (j + 1) t A B)
termination_by q - j
decreasing_by omega

omit [CompleteSpace 𝒜] in
@[simp] theorem zassZ_self (q : ℕ) (t : ℝ) (A B : 𝒜) :
    zassZ q q t A B = ((q : ℝ) * t ^ (q - 1)) • zassC q A B := by rw [zassZ]; simp

omit [CompleteSpace 𝒜] in
theorem zassZ_of_lt {q j : ℕ} (hj : j < q) (t : ℝ) (A B : 𝒜) : zassZ q j t A B =
    ((j : ℝ) * t ^ (j - 1)) • zassC j A B +
      expAd (t ^ j • zassC j A B) (zassZ q (j + 1) t A B) := by
  rw [zassZ, ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega]

/-- Identity `M_2(t) = Z_2(t)` for all `q ≥ 2`. -/
theorem zassGenM2_eq_zassZ {q : ℕ} (hq : 2 ≤ q) (t : ℝ) (A B : 𝒜) :
    zassGenM2 q t A B = zassZ q 2 t A B := by
  have htel (d : ℕ) (hd : 2 ≤ q - d) :
      iterExpAdZass (q - d - 1) t A B (zassZ q (q - d) t A B) = ∑ k ∈ Finset.Icc (q - d) q,
        ((k : ℝ) * t ^ (k - 1)) • iterExpAdZass (k - 1) t A B (zassC k A B) := by
    induction d with
    | zero => simp only [Nat.sub_zero, zassZ_self, Finset.Icc_self, Finset.sum_singleton,
        iterExpAdZass_smul]
    | succ d ih =>
      obtain ⟨m, hm⟩ : ∃ m, q - (d + 1) = m + 2 := ⟨q - (d + 1) - 2, by omega⟩
      have hexp : iterExpAdZass (q - (d + 1) - 1) t A B
          (expAd (t ^ (q - (d + 1)) • zassC (q - (d + 1)) A B) (zassZ q (q - d) t A B)) =
          iterExpAdZass (q - d - 1) t A B (zassZ q (q - d) t A B) := by
        rw [show q - d - 1 = m + 2 by omega, show q - (d + 1) - 1 = m + 1 by omega, hm,
          iterExpAdZass_add_two]
      rw [zassZ_of_lt (by omega), show q - (d + 1) + 1 = q - d by omega, iterExpAdZass_add,
        iterExpAdZass_smul, hexp, ih (by omega), show Finset.Icc (q - (d + 1)) q =
          insert (q - (d + 1)) (Finset.Icc (q - d) q) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega)]
  have h2 := htel (q - 2) (by omega)
  rw [show q - (q - 2) = 2 by omega, show 2 - 1 = 1 from rfl, iterExpAdZass_one, ← zassGenM2_def]
    at h2; exact h2.symm

/-- Remainder part `Z_{j, 1}(t)` associated with the degree-`< q` truncation `Z_{j, 0}(t)`. -/
noncomputable def zassZ1 (q j : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  if j < 2 ∨ q ≤ j then 0
  else (∑ d ∈ Finset.Icc j (q - 1), t ^ (j * zassOrder q j d + d) •
      taylorAdRemainder (zassOrder q j d) (t ^ j) (zassC j A B) (zassZ0Coeff q (j + 1) d A B)) +
    expAd (t ^ j • zassC j A B) (zassZ1 q (j + 1) t A B)
termination_by q - j
decreasing_by omega

omit [CompleteSpace 𝒜] in
@[simp] theorem zassZ1_self (q : ℕ) (t : ℝ) (A B : 𝒜) : zassZ1 q q t A B = 0 := by
  rw [zassZ1]; simp

omit [CompleteSpace 𝒜] in
theorem zassZ1_of_lt {q j : ℕ} (hj2 : 2 ≤ j) (hjq : j < q) (t : ℝ) (A B : 𝒜) : zassZ1 q j t A B =
    (∑ d ∈ Finset.Icc j (q - 1), t ^ (j * zassOrder q j d + d) •
        taylorAdRemainder (zassOrder q j d) (t ^ j) (zassC j A B) (zassZ0Coeff q (j + 1) d A B)) +
      expAd (t ^ j • zassC j A B) (zassZ1 q (j + 1) t A B) := by
  rw [zassZ1, ite_eq_right_iff.mpr fun h => by omega]

/-- Exact decomposition `Z_j(t) = Z_{j, 0}(t) + Z_{j, 1}(t)` for all `2 ≤ j ≤ q`. -/
theorem zassZ_eq_add (q j : ℕ) (hj2 : 2 ≤ j) (hjq : j ≤ q) (t : ℝ) (A B : 𝒜) :
    zassZ q j t A B = zassZ0 q j t A B + zassZ1 q j t A B := by
  by_cases heq : j = q
  · subst heq; rw [zassZ_self, zassZ1_self, add_zero, zassZ0_eq_Icc hj2 le_rfl, Finset.Icc_self,
      Finset.sum_singleton, zassZ0Coeff_self hj2, smul_smul, mul_comm]
  · have hlt : j < q := by omega
    rw [zassZ_of_lt hlt, zassZ_eq_add q (j + 1) (by omega) (by omega) t A B, expAd_add,
      zassZ0_eq_Icc (j := j + 1) (by omega) (by omega), Nat.add_sub_cancel, expAd_sum,
      zassZ0_eq_Icc hj2 hjq, zassZ1_of_lt hj2 hlt, show Finset.Icc (j - 1) (q - 1) =
        insert (j - 1) (Finset.Icc j (q - 1)) by ext x; simp; omega,
      Finset.sum_insert (by simp; omega), zassZ0Coeff_lead hj2 hlt, smul_smul, mul_comm]
    have hexp : ∑ d ∈ Finset.Icc j (q - 1),
        expAd (t ^ j • zassC j A B) (t ^ d • zassZ0Coeff q (j + 1) d A B) =
        (∑ d ∈ Finset.Icc j (q - 1), ∑ k ∈ Finset.range (zassOrder q j d),
          t ^ (j * k + d) • ((1 / (k ! : ℝ)) •
            adPow (zassC j A B) k (zassZ0Coeff q (j + 1) d A B))) +
        ∑ d ∈ Finset.Icc j (q - 1), t ^ (j * zassOrder q j d + d) •
          taylorAdRemainder (zassOrder q j d) (t ^ j) (zassC j A B)
            (zassZ0Coeff q (j + 1) d A B) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      have hord : 1 ≤ zassOrder q j d := by rw [zassOrder_def]; exact Nat.le_add_left 1 _
      rw [expAd_smul, expAd_smul_eq hord (t ^ j) (zassC j A B), smul_add, Finset.smul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by
          rw [smul_smul, smul_smul, ← pow_mul]; congr 1
          rw [div_eq_mul_inv, one_div, ← mul_assoc, mul_comm (t ^ d), ← pow_add]
      · rw [smul_smul, ← pow_mul, mul_comm (t ^ d), ← pow_add]
    have hbij : (∑ d ∈ Finset.Icc j (q - 1), ∑ k ∈ Finset.range (zassOrder q j d),
        t ^ (j * k + d) • ((1 / (k ! : ℝ)) •
          adPow (zassC j A B) k (zassZ0Coeff q (j + 1) d A B))) =
        ∑ r ∈ Finset.Icc j (q - 1), t ^ r • zassZ0Coeff q j r A B := by
      have hrhs : ∀ r ∈ Finset.Icc j (q - 1),
          t ^ r • zassZ0Coeff q j r A B = ∑ k ∈ Finset.range (r / j), t ^ r • ((1 / (k ! : ℝ)) •
            adPow (zassC j A B) k (zassZ0Coeff q (j + 1) (r - j * k) A B)) := fun r hr => by
        have hr' := Finset.mem_Icc.mp hr
        rw [zassZ0Coeff_rec hj2 hlt hr'.1 (by omega), Finset.smul_sum]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨j * p.2 + p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, zassOrder_def] at hp ⊢
        have hle := (Nat.mul_le_mul_right j (by omega : p.2 ≤ (q - 1 - p.1) / j)).trans
          (Nat.div_mul_le_self _ _)
        have hm1 : p.2 * j = j * p.2 := mul_comm _ _
        have hm2 : (p.2 + 1) * j = j * p.2 + j := by ring
        have hdiv : p.2 + 1 ≤ (j * p.2 + p.1) / j :=
          (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by omega)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ heq'
        rcases Sigma.mk.inj_iff.mp heq' with ⟨h1, h2⟩
        change j * k₁ + d₁ = j * k₂ + d₂ at h1; have hk : k₁ = k₂ := eq_of_heq h2
        subst hk; exact Sigma.ext (show d₁ = d₂ by omega) (heq_of_eq rfl)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
        have hjk : (p.2 + 1) * j ≤ p.1 := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        have hm1 : (p.2 + 1) * j = j * p.2 + j := by ring
        have hm2 : p.2 * j = j * p.2 := mul_comm _ _
        refine ⟨⟨p.1 - j * p.2, p.2⟩, ?_, Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, zassOrder_def]
        have hdiv : p.2 ≤ (q - 1 - (p.1 - j * p.2)) / j :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _; simp
    rw [hexp, hbij]; abel
termination_by q - j
decreasing_by omega

/-- Norm bound on `Z_{j, 1}(t)` for `2 ≤ j ≤ q` and skew-adjoint `A, B`. -/
theorem norm_zassZ1_le [StarRing 𝒜] [CStarRing 𝒜] (q j : ℕ) (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (t : ℝ) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) : ‖zassZ1 q j t A B‖ ≤
      ∑ m ∈ Finset.Icc j (q - 1), ∑ d ∈ Finset.Icc m (q - 1),
        (|t| ^ (m * zassOrder q m d + d) / ((zassOrder q m d)! : ℝ)) *
          ‖adPow (zassC m A B) (zassOrder q m d) (zassZ0Coeff q (m + 1) d A B)‖ := by
  by_cases heq : j = q
  · subst heq; simp [show Finset.Icc j (j - 1) = ∅ by ext x; simp; omega]
  · have hlt : j < q := by omega
    rw [zassZ1_of_lt hj2 hlt]
    conv_rhs => rw [show Finset.Icc j (q - 1) = insert j (Finset.Icc (j + 1) (q - 1)) by
      ext x; simp; omega, Finset.sum_insert (by simp)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      have hord : 1 ≤ zassOrder q j d := by rw [zassOrder_def]; exact Nat.le_add_left 1 _
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hrem := norm_taylorAdRemainder_le hord
        (t ^ j) (zassC_mem_skewAdjoint j hA hB) (zassZ0Coeff q (j + 1) d A B)
      exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by ring)
    · rw [expAd_apply, norm_exp_mul_mul_exp_neg
        (smul_mem_skewAdjoint (zassC_mem_skewAdjoint j hA hB))]
      exact norm_zassZ1_le q (j + 1) (by omega) (by omega) t hA hB
termination_by q - j
decreasing_by omega

private theorem abs_integral_le_of_le_even {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ s, 0 ≤ f s) (heven : ∀ s, g (-s) = g s) (hfg : ∀ s, f s ≤ g s) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, f s| ≤ ∫ s in (0 : ℝ)..|t|, g s := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht fun s _ => hf0 s), abs_of_nonneg ht]
    exact intervalIntegral.integral_mono_on ht (hf.intervalIntegrable 0 t)
      (hg.intervalIntegrable 0 t) fun s _ => hfg s
  · push Not at ht
    rw [intervalIntegral.integral_symm t 0, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg ht.le fun s _ => hf0 s), abs_of_neg ht]
    refine (intervalIntegral.integral_mono_on ht.le (hf.intervalIntegrable t 0)
      (hg.intervalIntegrable t 0) fun s _ => hfg s).trans_eq ?_
    simpa [heven] using intervalIntegral.integral_comp_neg (a := t) (b := 0) g

private theorem integral_abs_pow_to_abs (k : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..|t|, |s| ^ k) = |t| ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hcongr : (∫ s in (0 : ℝ)..|t|, |s| ^ k) = ∫ s in (0 : ℝ)..|t|, s ^ k :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le (abs_nonneg t)] at hs; rw [abs_of_nonneg hs.1]
  rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.cast_add, Nat.cast_one]

private theorem integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (b : ℝ) :
    (∫ u in (0 : ℝ)..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in (0 : ℝ)..b, f i u := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hca := hf a (Finset.mem_insert_self a s)
    have hcs := continuous_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hca.intervalIntegrable 0 b) (hcs.intervalIntegrable 0 b),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- General `q ≥ 2` error bound on the reduced evolution
`exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)) - zassCorrProd q t A B`. -/
theorem zassenhaus_reduced_bound [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q) (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)) - zassCorrProd q t A B‖ ≤
      (|t| ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (q - 1),
          (1 / ((n ! : ℝ) * ((q - n)! : ℝ))) * ‖adPow B (q - n) (adPow A n B)‖) +
        (|t| ^ (q + 1) / ((q + 1)! : ℝ)) * ‖adPow A q B‖ +
        ∑ j ∈ Finset.Icc 2 (q - 1), ∑ d ∈ Finset.Icc j (q - 1),
          (|t| ^ (j * zassOrder q j d + d + 1) /
            (((j * zassOrder q j d + d + 1 : ℕ) : ℝ) * ((zassOrder q j d)! : ℝ))) *
            ‖adPow (zassC j A B) (zassOrder q j d) (zassZ0Coeff q (j + 1) d A B)‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  refine (unitary_ivp_diff_norm_le_abs (continuous_zassGenM1 A B) (continuous_zassGenM2 q A B)
    (fun s => zassGenM1_mem_skewAdjoint s hA hB) (fun s => zassGenM2_mem_skewAdjoint q s hA hB)
    (hasDerivAt_reduced_evolution A B) (by simp) (hasDerivAt_zassCorrProd q A B)
    (zassCorrProd_at_zero q A B) t).trans ?_
  let S₁ : ℝ := ∑ n ∈ Finset.Icc 1 (q - 1),
    (1 / ((n ! : ℝ) * ((q - n)! : ℝ))) * ‖adPow B (q - n) (adPow A n B)‖
  let C₁ : ℝ := S₁ + (1 / (q ! : ℝ)) * ‖adPow A q B‖
  let w (j d : ℕ) : ℝ := (1 / ((zassOrder q j d)! : ℝ)) *
    ‖adPow (zassC j A B) (zassOrder q j d) (zassZ0Coeff q (j + 1) d A B)‖
  let g (s : ℝ) : ℝ := |s| ^ q * C₁ + ∑ j ∈ Finset.Icc 2 (q - 1),
    ∑ d ∈ Finset.Icc j (q - 1), |s| ^ (j * zassOrder q j d + d) * w j d
  have hc1 : Continuous fun s : ℝ => |s| ^ q * C₁ := by fun_prop
  have hc2 : Continuous fun s : ℝ => ∑ j ∈ Finset.Icc 2 (q - 1),
      ∑ d ∈ Finset.Icc j (q - 1), |s| ^ (j * zassOrder q j d + d) * w j d :=
    continuous_finset_sum_aux _ fun j _ => continuous_finset_sum_aux _ fun d _ => by fun_prop
  have hgen (s : ℝ) : ‖zassGenM1 s A B - zassGenM2 q s A B‖ ≤ g s := by
    rw [show zassGenM1 s A B - zassGenM2 q s A B = zassM11 q s A B - zassZ1 q 2 s A B by
      rw [zassGenM1_eq_add hq, zassGenM2_eq_zassZ hq, zassZ_eq_add q 2 (by omega) hq,
        zassM10_eq_zassZ0 hq]; abel]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_zassM11_le hq s hA hB).trans_eq (by dsimp [C₁, S₁]; ring))
      ((norm_zassZ1_le q 2 (by omega) hq s hA hB).trans_eq
        (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => by dsimp [w]; ring)))
  refine (abs_integral_le_of_le_even
    ((continuous_zassGenM1 A B).sub (continuous_zassGenM2 q A B)).norm (hc1.add hc2)
    (fun _ => norm_nonneg _) (fun s => by dsimp [g]; simp [abs_neg]) hgen t).trans_eq ?_
  change (∫ s in (0 : ℝ)..|t|, |s| ^ q * C₁ + ∑ j ∈ Finset.Icc 2 (q - 1),
      ∑ d ∈ Finset.Icc j (q - 1), |s| ^ (j * zassOrder q j d + d) * w j d) = _
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 |t|) (hc2.intervalIntegrable 0 |t|),
    intervalIntegral.integral_mul_const, integral_abs_pow_to_abs, integral_finset_sum_aux _ _
      fun j _ => continuous_finset_sum_aux _ fun d _ => by fun_prop]
  have hfac : ((q + 1 : ℕ) : ℝ) * (q ! : ℝ) = ((q + 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [show (|t| ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) * C₁ = (|t| ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) * S₁ +
      (|t| ^ (q + 1) / ((q + 1)! : ℝ)) * ‖adPow A q B‖ by dsimp [C₁]; rw [mul_add, ← hfac]; ring]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum_aux _ _ fun d _ => by fun_prop]
  exact Finset.sum_congr rfl fun d _ => by
    rw [intervalIntegral.integral_mul_const, integral_abs_pow_to_abs]; dsimp [w]; ring

/-- General `q ≥ 2` Zassenhaus truncation error bound for skew-adjoint `A, B` and all `t : ℝ`. -/
theorem zassenhaus_bound [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q) (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) : ‖exp (t • (A + B)) - zassApprox q t A B‖ ≤
      (|t| ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (q - 1),
          (1 / ((n ! : ℝ) * ((q - n)! : ℝ))) * ‖adPow B (q - n) (adPow A n B)‖) +
        (|t| ^ (q + 1) / ((q + 1)! : ℝ)) * ‖adPow A q B‖ +
        ∑ j ∈ Finset.Icc 2 (q - 1), ∑ d ∈ Finset.Icc j (q - 1),
          (|t| ^ (j * zassOrder q j d + d + 1) /
            (((j * zassOrder q j d + d + 1 : ℕ) : ℝ) * ((zassOrder q j d)! : ℝ))) *
            ‖adPow (zassC j A B) (zassOrder q j d) (zassZ0Coeff q (j + 1) d A B)‖ := by
  rw [zassApprox_error_eq_reduced q t hA hB]; exact zassenhaus_reduced_bound hq t hA hB

/-- Nonnegative-time specialization of `zassenhaus_bound`. -/
theorem zassenhaus_bound_nonneg [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q) {t : ℝ}
    (ht : 0 ≤ t) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) - zassApprox q t A B‖ ≤
      (t ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (q - 1),
          (1 / ((n ! : ℝ) * ((q - n)! : ℝ))) * ‖adPow B (q - n) (adPow A n B)‖) +
        (t ^ (q + 1) / ((q + 1)! : ℝ)) * ‖adPow A q B‖ +
        ∑ j ∈ Finset.Icc 2 (q - 1), ∑ d ∈ Finset.Icc j (q - 1),
          (t ^ (j * zassOrder q j d + d + 1) /
            (((j * zassOrder q j d + d + 1 : ℕ) : ℝ) * ((zassOrder q j d)! : ℝ))) *
            ‖adPow (zassC j A B) (zassOrder q j d) (zassZ0Coeff q (j + 1) d A B)‖ := by
  simpa [abs_of_nonneg ht] using zassenhaus_bound hq t hA hB

/-- Optimal `q = 2` error bound on the reduced evolution for all `t : ℝ`. -/
theorem zassenhaus_reduced_bound_two [StarRing 𝒜] [CStarRing 𝒜] (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (-(t • B)) * exp (-(t • A)) * exp (t • (A + B)) - exp (t ^ 2 • zassC 2 A B)‖ ≤
      (|t| ^ 3 / 3) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ +
        (|t| ^ 3 / 6) * ‖A * (A * B - B * A) - (A * B - B * A) * A‖ := by
  rw [← zassCorrProd_two]; refine (zassenhaus_reduced_bound (q := 2) (by omega) t hA hB).trans_eq ?_
  rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton,
    show Finset.Icc 2 (2 - 1) = ∅ by decide, Finset.sum_empty, add_zero]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.factorial_one,
    show (3 ! : ℝ) = 6 by norm_num [Nat.factorial], Nat.cast_one, Nat.cast_ofNat, mul_one,
    adPow_succ, adPow_zero]; ring

/-- Optimal `q = 2` error bound on the truncated Zassenhaus approximation for all `t : ℝ`. -/
theorem zassenhaus_bound_two [StarRing 𝒜] [CStarRing 𝒜] (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) - exp (t • A) * exp (t • B) * exp (-(t ^ 2 / 2) • (A * B - B * A))‖ ≤
      (|t| ^ 3 / 3) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ +
        (|t| ^ 3 / 6) * ‖A * (A * B - B * A) - (A * B - B * A) * A‖ := by
  rw [show exp (t • A) * exp (t • B) * exp (-(t ^ 2 / 2) • (A * B - B * A)) = zassApprox 2 t A B by
      rw [zassApprox_def, zassCorrProd_two, zassC_two, smul_smul]; congr 3; ring,
    zassApprox_error_eq_reduced 2 t hA hB, zassCorrProd_two]
  exact zassenhaus_reduced_bound_two t hA hB

/-- Unit-time optimal `q = 2` Zassenhaus error bound. -/
theorem zassenhaus_bound_two_unit [StarRing 𝒜] [CStarRing 𝒜] {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (A + B) - exp A * exp B * exp (-(1 / 2 : ℝ) • (A * B - B * A))‖ ≤
      (1 / 6 : ℝ) * ‖A * (A * B - B * A) - (A * B - B * A) * A‖ +
        (1 / 3 : ℝ) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ := by
  have h := zassenhaus_bound_two (1 : ℝ) hA hB
  simp only [one_smul, one_pow, abs_one] at h; linarith

/-- Explicit `q = 3` Zassenhaus truncation error bound for skew-adjoint `A, B` and all `t : ℝ`. -/
theorem zassenhaus_bound_three [StarRing 𝒜] [CStarRing 𝒜] (t : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) -
        exp (t • A) * exp (t • B) * exp (t ^ 2 • zassC 2 A B) * exp (t ^ 3 • zassC 3 A B)‖ ≤
      (|t| ^ 4 / 8) * ‖adPow B 2 (A * B - B * A)‖ +
        (|t| ^ 4 / 8) * ‖B * adPow A 2 B - adPow A 2 B * B‖ + (|t| ^ 4 / 24) * ‖adPow A 3 B‖ +
        (3 / 5 : ℝ) * |t| ^ 5 * ‖zassC 2 A B * zassC 3 A B - zassC 3 A B * zassC 2 A B‖ := by
  rw [show exp (t • A) * exp (t • B) * exp (t ^ 2 • zassC 2 A B) * exp (t ^ 3 • zassC 3 A B) =
    zassApprox 3 t A B by rw [zassApprox_def, zassCorrProd_three, mul_assoc] ]
  refine (zassenhaus_bound (q := 3) (by omega) t hA hB).trans_eq ?_
  simp only [show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    show Finset.Icc 2 (3 - 1) = {2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
  have hord : zassOrder 3 2 2 = 1 := by decide
  rw [hord, zassZ0Coeff_self (q := 3) (by omega) A B, adPow_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.factorial_one,
    show (2 ! : ℝ) = 2 by norm_num [Nat.factorial], show (4 ! : ℝ) = 24 by norm_num [Nat.factorial],
    Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, show adPow A 1 B = A * B - B * A by simp,
    show adPow B 1 (adPow A 2 B) = B * adPow A 2 B - adPow A 2 B * B by simp,
    show adPow (zassC 2 A B) 1 (zassC 3 A B) =
      zassC 2 A B * zassC 3 A B - zassC 3 A B * zassC 2 A B by simp]; ring

/-- Nonnegative-time specialization of `zassenhaus_bound_three`. -/
theorem zassenhaus_bound_three_nonneg [StarRing 𝒜] [CStarRing 𝒜] {t : ℝ} (ht : 0 ≤ t) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) -
        exp (t • A) * exp (t • B) * exp (t ^ 2 • zassC 2 A B) * exp (t ^ 3 • zassC 3 A B)‖ ≤
      (t ^ 4 / 8) * ‖adPow B 2 (A * B - B * A)‖ +
        (t ^ 4 / 8) * ‖B * adPow A 2 B - adPow A 2 B * B‖ + (t ^ 4 / 24) * ‖adPow A 3 B‖ +
        (3 / 5 : ℝ) * t ^ 5 * ‖zassC 2 A B * zassC 3 A B - zassC 3 A B * zassC 2 A B‖ := by
  simpa [abs_of_nonneg ht] using zassenhaus_bound_three t hA hB

/-- General polynomial Zassenhaus error bound in terms of homogeneous nested-commutator norms of
degrees `q + 1` through `2q - 1` for all `q ≥ 2` and `t : ℝ`. -/
theorem zassenhaus_polynomial_bound [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q) (t : ℝ)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) - zassApprox q t A B‖ ≤
      ∑ p ∈ Finset.Icc (q + 1) (2 * q - 1), |t| ^ p * zassBoundCoeff q p A B := by
  have hflatMap (L : List ℕ) (f : ℕ → List (ℚ × BinaryLieExpr)) :
      evalBinaryNormComb (L.flatMap f) A B = (L.map fun a => evalBinaryNormComb (f a) A B).sum := by
    induction L with
    | nil => simp [evalBinaryNormComb_def]
    | cons hd tl ih => simp only [List.flatMap_cons, evalBinaryNormComb_def, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  refine (zassenhaus_bound hq t hA hB).trans ?_
  have hsplit (p : ℕ) : zassBoundCoeff q p A B =
      (if p = q + 1 then evalBinaryNormComb (zassM11BoundList q) A B else 0) +
        ∑ j ∈ Finset.Icc 2 (q - 1), ∑ d ∈ Finset.Icc j (q - 1),
          if j * zassOrder q j d + d + 1 = p then evalBinaryNormComb (zassPairBoundList q j d) A B
          else 0 := by
    rw [zassBoundCoeff_def, zassBoundCoeffList, evalBinaryNormComb_def, List.map_append,
      List.sum_append, ← evalBinaryNormComb_def, ← evalBinaryNormComb_def]
    congr 1
    · split_ifs <;> simp [evalBinaryNormComb_def]
    · rw [hflatMap ((List.range (q - 2)).map (· + 2)), list_sum_range_shift _ (by omega),
        show 2 + (q - 2) - 1 = q - 1 by omega]
      refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_Icc] at hj
      rw [hflatMap ((List.range (q - j)).map (· + j)), list_sum_range_shift _ (by omega),
        show j + (q - j) - 1 = q - 1 by omega]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp [evalBinaryNormComb_def]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have hmem : q + 1 ∈ Finset.Icc (q + 1) (2 * q - 1) := by simp; omega
    rw [show (∑ p ∈ Finset.Icc (q + 1) (2 * q - 1),
          |t| ^ p * (if p = q + 1 then evalBinaryNormComb (zassM11BoundList q) A B else 0)) =
        |t| ^ (q + 1) * evalBinaryNormComb (zassM11BoundList q) A B by simp [mul_ite, hmem],
      zassM11BoundList, evalBinaryNormComb_def, List.map_append, List.sum_append, List.map_map]
    rw [show (((List.range (q - 1)).map (· + 1)).map
          ((fun p : ℚ × BinaryLieExpr => (p.1 : ℝ) * ‖p.2.eval A B‖) ∘ fun n =>
            (1 / (((q + 1 : ℕ) : ℚ) * (n ! : ℚ) * ((q - n)! : ℚ)),
              .adPowExpr (q - n) .genB (.adPowExpr n .genA .genB)))).sum =
          ∑ n ∈ Finset.Icc 1 (q - 1),
            (1 / (((q + 1 : ℕ) : ℝ) * (n ! : ℝ) * ((q - n)! : ℝ))) *
              ‖adPow B (q - n) (adPow A n B)‖ by
        rw [list_sum_range_shift _ (by omega), show 1 + (q - 1) - 1 = q - 1 by omega]
        exact Finset.sum_congr rfl fun _ _ => by simp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast, BinaryLieExpr.eval_adPowExpr, BinaryLieExpr.eval_genA,
      BinaryLieExpr.eval_genB, mul_add, Finset.mul_sum]
    exact le_of_eq (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (by ring))
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun d hd => ?_; rw [Finset.mem_Icc] at hj hd
    let ord := zassOrder q j d; let p₀ := j * ord + d + 1
    have hp₀ : p₀ ∈ Finset.Icc (q + 1) (2 * q - 1) := by
      rw [Finset.mem_Icc]
      have hdm := Nat.div_add_mod (q - 1 - d) j
      have hmod := Nat.mod_lt (q - 1 - d) (by omega : 0 < j)
      have hle := Nat.div_mul_le_self (q - 1 - d) j
      have hm1 : j * ord = j * ((q - 1 - d) / j) + j := by dsimp [ord]; rw [zassOrder_def]; ring
      have hm2 : (q - 1 - d) / j * j = j * ((q - 1 - d) / j) := mul_comm _ _
      exact ⟨by dsimp [p₀]; omega, by dsimp [p₀]; omega⟩
    have hsum_ite : (∑ p ∈ Finset.Icc (q + 1) (2 * q - 1),
          |t| ^ p * (if p₀ = p then evalBinaryNormComb (zassPairBoundList q j d) A B else 0)) =
        |t| ^ p₀ * evalBinaryNormComb (zassPairBoundList q j d) A B := by
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro p _ hp; simp only [Ne.symm hp, ↓reduceIte, mul_zero]
      · intro hp0; exact (hp0 hp₀).elim
    rw [hsum_ite]
    have hflat := evalBinaryPolyNormComb_le_flatten [(1 / ((p₀ : ℚ) * (ord ! : ℚ)),
      adPowLieList (zassCExpr j) ord (zassZ0Expr q (j + 1) d))]
      (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; positivity) A B
    rw [evalBinaryPolyNormComb_def] at hflat
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      eval_adPowLieList, ← zassC_def, ← zassZ0Coeff_def, Rat.cast_div, Rat.cast_one,
      Rat.cast_mul, Rat.cast_natCast] at hflat
    change |t| ^ p₀ / ((p₀ : ℝ) * (ord ! : ℝ)) * _ ≤ |t| ^ p₀ * evalBinaryNormComb
      (flattenPolyNormComb [(1 / ((p₀ : ℚ) * (ord ! : ℚ)),
        adPowLieList (zassCExpr j) ord (zassZ0Expr q (j + 1) d))]) A B
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hflat (by positivity))

/-- Nonnegative-time specialization of `zassenhaus_polynomial_bound`. -/
theorem zassenhaus_polynomial_bound_nonneg [StarRing 𝒜] [CStarRing 𝒜] {q : ℕ} (hq : 2 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp (t • (A + B)) - zassApprox q t A B‖ ≤
      ∑ p ∈ Finset.Icc (q + 1) (2 * q - 1), t ^ p * zassBoundCoeff q p A B := by
  simpa [abs_of_nonneg ht] using zassenhaus_polynomial_bound hq t hA hB

end CompleteSpaceBounds

end EvolutionAndBounds

end Papers.arxiv_2607_07692
