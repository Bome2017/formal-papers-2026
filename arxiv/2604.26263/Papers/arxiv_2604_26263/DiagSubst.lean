module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26263.NoncommFPS

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Substitution Automorphisms and Conjugated Derivation on `NoncommFPS`

Constructs the mutually inverse diagonal substitution automorphisms `Φ = substDiag cExp`
(`X_i ↦ e^{X_i} - 1`) and `Φ⁻¹ = substDiag cLog` (`X_i ↦ log(1 + X_i)`) on `NoncommFPS L`, proves
their exact mutual invertibility purely algebraically via formal differentiation, and establishes
the intertwining law `Δ ∘ Φ = Φ ∘ Δ̃` with `Δ̃(X_i) = 1 + X_i`.

## Main definitions

* `Papers.arxiv_2604_26263.cExp`, `cLog`: power series coefficients of `exp(x) - 1` and
  `log(1 + x)`.
* `Papers.arxiv_2604_26263.substWord`, `substDiag`: diagonal substitution endomorphisms.
* `Papers.arxiv_2604_26263.tildeDel`: conjugated derivation `Δ̃ = Φ⁻¹ ∘ Δ ∘ Φ`.

## Main results

* `Papers.arxiv_2604_26263.substDiag_cExp_cLog` and `substDiag_cLog_cExp`:
  exact mutual inverses `Φ(Φ⁻¹(f)) = f` and `Φ⁻¹(Φ(f)) = f`.
* `Papers.arxiv_2604_26263.substDiag_cExp_prod_one_add_single`:
  `Φ((1 + X_{s_1})⋯(1 + X_{s_r})) = exp(X_{s_1})⋯exp(X_{s_r})`.
* `Papers.arxiv_2604_26263.delDeriv_substDiag_cExp`: intertwining `Δ(Φ(f)) = Φ(Δ̃(f))`.
* `Papers.arxiv_2604_26263.eq_zero_le_of_tildeDel_eq_smul`: degree-reduction lemma for
  `r`-eigenfunctions of `Δ̃`.
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators

/-! ### Univariate formal power series composition (`exp ∘ log = id`, `log ∘ exp = id`) -/

private def uniOne : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0

private def uniMul (a b : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

private def uniPow (a : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => uniOne
  | m + 1 => uniMul a (uniPow a m)

private def uniDeriv (a : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ ((n + 1 : ℕ) : ℝ) * a (n + 1)

private def uniComp (a b : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ ∑ m ∈ Finset.range (n + 1), a m * uniPow b m n

/-- Coefficients of `exp(x) - 1 = ∑_{n ≥ 1} x^n / n!`. -/
noncomputable def cExp (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n.factorial : ℝ)⁻¹

theorem cExp_zero : cExp 0 = 0 := by
  simp [cExp]

theorem cExp_succ (n : ℕ) : cExp (n + 1) = ((n + 1).factorial : ℝ)⁻¹ := by
  simp [cExp]

/-- Coefficients of `log(1 + x) = ∑_{n ≥ 1} (-1)^{n-1} x^n / n`. -/
noncomputable def cLog (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) / (n : ℝ)

theorem cLog_zero : cLog 0 = 0 := by
  simp [cLog]

theorem cLog_succ (n : ℕ) : cLog (n + 1) = (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) := by
  simp [cLog]

private theorem uniMul_comm (a b : ℕ → ℝ) : uniMul a b = uniMul b a := by
  funext n
  simp only [uniMul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, mul_comm]

private theorem uniMul_one_left (a : ℕ → ℝ) : uniMul uniOne a = a := by
  funext n
  rw [uniMul, Finset.sum_eq_single 0]
  · simp [uniOne]
  · intro k _ hk; simp [uniOne, hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

private theorem uniMul_one_right (a : ℕ → ℝ) : uniMul a uniOne = a := by
  rw [uniMul_comm, uniMul_one_left]

private theorem uniMul_add_right (a b₁ b₂ : ℕ → ℝ) :
    uniMul a (b₁ + b₂) = uniMul a b₁ + uniMul a b₂ := by
  funext n
  simp [uniMul, mul_add, Finset.sum_add_distrib]

private theorem uniMul_smul_left (c : ℝ) (a b : ℕ → ℝ) :
    uniMul (c • a) b = c • uniMul a b := by
  funext n
  simp [uniMul, mul_assoc, Finset.mul_sum]

private theorem uniMul_smul_right (c : ℝ) (a b : ℕ → ℝ) :
    uniMul a (c • b) = c • uniMul a b := by
  rw [uniMul_comm, uniMul_smul_left, uniMul_comm]

private theorem uniMul_assoc (a b c : ℕ → ℝ) :
    uniMul (uniMul a b) c = uniMul a (uniMul b c) := by
  funext n
  simp only [uniMul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 - p.2⟩)
    (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · rcases p with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rcases q with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · rcases p with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rcases q with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rcases p with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : n - i = n - j - (i - j) := by omega
    dsimp only
    rw [h1, mul_assoc]

private theorem uniPow_eq_zero_of_lt {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    ∀ {m n : ℕ}, n < m → uniPow b m n = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    simp only [uniPow, uniMul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · simp [hk0, hb0]
    · rw [ih (by omega), mul_zero]

private theorem uniDeriv_uniMul (a b : ℕ → ℝ) :
    uniDeriv (uniMul a b) = uniMul (uniDeriv a) b + uniMul a (uniDeriv b) := by
  funext n
  simp only [uniDeriv, uniMul, Pi.add_apply]
  have h1 : ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) * a (k + 1)) * b (n - k) =
      ∑ k ∈ Finset.range (n + 2), (k : ℝ) * a k * b (n + 1 - k) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have h2 : ∑ k ∈ Finset.range (n + 1), a k * (((n - k + 1 : ℕ) : ℝ) * b (n - k + 1)) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℝ) * a k * b (n + 1 - k) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_sub_cancel' hkn
  calc
    ((n + 1 : ℕ) : ℝ) * (a k * b (n + 1 - k))
        = ((k : ℝ) + ((n + 1 - k : ℕ) : ℝ)) * (a k * b (n + 1 - k)) := by rw [hcast]
    _ = (k : ℝ) * a k * b (n + 1 - k) + ((n + 1 - k : ℕ) : ℝ) * a k * b (n + 1 - k) := by ring

private theorem uniDeriv_uniPow (b : ℕ → ℝ) (m : ℕ) :
    uniDeriv (uniPow b (m + 1)) = ((m + 1 : ℕ) : ℝ) • uniMul (uniPow b m) (uniDeriv b) := by
  induction m with
  | zero =>
    simp [uniPow, uniMul_one_right, uniMul_one_left]
  | succ m ih =>
    change uniDeriv (uniMul b (uniPow b (m + 1))) = _
    rw [uniDeriv_uniMul, ih, uniMul_smul_right, uniMul_comm b (uniMul _ _),
      uniMul_assoc, uniMul_comm (uniDeriv b) b, ← uniMul_assoc,
      uniMul_comm (uniPow b m) b]
    change uniMul (uniDeriv b) (uniPow b (m + 1)) +
        ((m + 1 : ℕ) : ℝ) • uniMul (uniPow b (m + 1)) (uniDeriv b) = _
    rw [uniMul_comm (uniDeriv b) (uniPow b (m + 1))]
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem uniDeriv_cExp : uniDeriv cExp = uniOne + cExp := by
  funext n
  cases n with
  | zero => simp [uniDeriv, cExp, uniOne]
  | succ k =>
    simp only [uniDeriv, cExp, uniOne, Pi.add_apply, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

private theorem uniMul_one_add_x_uniDeriv_cLog :
    uniMul (fun k ↦ if k ≤ 1 then 1 else 0) (uniDeriv cLog) = uniOne := by
  funext n
  have hdc : ∀ k, uniDeriv cLog k = (-1 : ℝ) ^ k := by
    intro k
    simp only [uniDeriv, cLog, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  simp only [uniMul, hdc, uniOne]
  cases n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, mul_one, ↓reduceIte]
    norm_num
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range m,
        (if k + 1 + 1 ≤ 1 then (1 : ℝ) else 0) * (-1 : ℝ) ^ (m + 1 - (k + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ k + 1 + 1 ≤ 1 := by omega
      simp only [hnot, ↓reduceIte, zero_mul]
    rw [hrest]
    simp only [zero_add, Nat.zero_le, le_refl, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel,
      one_mul, Nat.succ_ne_zero, pow_succ]
    ring

private theorem uniComp_cExp_cLog (n : ℕ) :
    uniComp cExp cLog n = if n = 1 then 1 else 0 := by
  set aFull : ℕ → ℝ := fun m ↦ (m.factorial : ℝ)⁻¹
  set A : ℕ → ℝ := uniComp aFull cLog
  have hlog0 : cLog 0 = 0 := by simp [cLog]
  have hode : uniDeriv A = uniMul A (uniDeriv cLog) := by
    funext k
    simp only [uniDeriv, A, uniComp, Finset.mul_sum]
    rw [Finset.sum_range_succ']
    have hm0 : ((k + 1 : ℕ) : ℝ) * (aFull 0 * uniPow cLog 0 (k + 1)) = 0 := by
      simp [uniPow, uniOne]
    rw [hm0, add_zero]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        ((k + 1 : ℕ) : ℝ) * (aFull (m + 1) * uniPow cLog (m + 1) (k + 1)) =
          aFull m * uniMul (uniPow cLog m) (uniDeriv cLog) k := by
      intro m _
      have hd := congr_fun (uniDeriv_uniPow cLog m) k
      simp only [uniDeriv, Pi.smul_apply, smul_eq_mul] at hd
      calc
        ((k + 1 : ℕ) : ℝ) * (aFull (m + 1) * uniPow cLog (m + 1) (k + 1))
            = aFull (m + 1) * (((k + 1 : ℕ) : ℝ) * uniPow cLog (m + 1) (k + 1)) := by ring
        _ = aFull (m + 1) * (((m + 1 : ℕ) : ℝ) * uniMul (uniPow cLog m) (uniDeriv cLog) k) := by
            rw [hd]
        _ = aFull m * uniMul (uniPow cLog m) (uniDeriv cLog) k := by
            simp only [aFull, Nat.factorial_succ, Nat.cast_mul, mul_inv]
            have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    rw [Finset.sum_congr rfl hterm]
    simp only [uniMul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : Finset.range (k + 1) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (k + 1) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega)]
    have hrest : ∑ m ∈ Finset.Ico (j + 1) (k + 1),
        aFull m * (uniPow cLog m j * uniDeriv cLog (k - j)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : j < m := (Finset.mem_Ico.mp hm).1
      rw [uniPow_eq_zero_of_lt hlog0 hmj, zero_mul, mul_zero]
    rw [hrest, add_zero]
    change _ = (∑ m ∈ Finset.range (j + 1), aFull m * uniPow cLog m j) * uniDeriv cLog (k - j)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hlin : uniMul (fun k ↦ if k ≤ 1 then 1 else 0) (uniDeriv A) = A := by
    rw [hode, ← uniMul_assoc, uniMul_comm (fun k ↦ if k ≤ 1 then 1 else 0) A, uniMul_assoc,
      uniMul_one_add_x_uniDeriv_cLog, uniMul_one_right]
  have hA0 : A 0 = 1 := by simp [A, uniComp, aFull, uniPow, uniOne]
  have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * A (k + 1) = (1 - (k : ℝ)) * A k := by
    intro k
    have hk := congr_fun hlin k
    cases k with
    | zero =>
      simp only [uniMul, uniDeriv, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
        Nat.cast_zero, sub_zero, Nat.cast_one, one_mul] at hk ⊢
      norm_num at hk
      exact hk
    | succ m =>
      have hsum : uniMul (fun j ↦ if j ≤ 1 then 1 else 0) (uniDeriv A) (m + 1) =
          uniDeriv A (m + 1) + uniDeriv A m := by
        simp only [uniMul]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ j ∈ Finset.range m,
            (if j + 1 + 1 ≤ 1 then (1 : ℝ) else 0) * uniDeriv A (m + 1 - (j + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬ j + 1 + 1 ≤ 1 := by omega
          simp only [hnot, ↓reduceIte, zero_mul]
        rw [hrest]
        simp only [zero_add, Nat.zero_le, le_refl, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel,
          one_mul]
        ring
      rw [hsum, uniDeriv, uniDeriv] at hk
      push_cast at hk ⊢
      linarith
  have hA_eq : ∀ k : ℕ, A k = if k ≤ 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => simp [hA0]
    | succ k ih =>
      have hr := hrec k
      rw [ih] at hr
      cases k with
      | zero => simp at hr ⊢; linarith
      | succ m =>
        cases m with
        | zero =>
          norm_num at hr ⊢
          linarith
        | succ m' =>
          have hnot1 : ¬ m' + 2 ≤ 1 := by omega
          have hnot2 : ¬ m' + 3 ≤ 1 := by omega
          simp only [hnot1, hnot2, ↓reduceIte, mul_zero, mul_eq_zero] at hr ⊢
          exact hr.resolve_left (by positivity)
  cases n with
  | zero => simp [uniComp, cExp]
  | succ m =>
    have hdiff : uniComp cExp cLog (m + 1) = A (m + 1) := by
      simp only [A, uniComp]
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ']
      have hc0 : cExp 0 * uniPow cLog 0 (m + 1) = 0 := by simp [cExp]
      have ha0 : aFull 0 * uniPow cLog 0 (m + 1) = 0 := by simp [uniPow, uniOne]
      rw [hc0, ha0, add_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [cExp, aFull]
    rw [hdiff, hA_eq (m + 1)]
    cases m <;> simp

private theorem uniComp_cLog_cExp (n : ℕ) :
    uniComp cLog cExp n = if n = 1 then 1 else 0 := by
  set B : ℕ → ℝ := uniComp cLog cExp
  have hexp0 : cExp 0 = 0 := by simp [cExp]
  cases n with
  | zero => simp [B, uniComp, cLog]
  | succ k =>
    have hstep : ((k + 1 : ℕ) : ℝ) * B (k + 1) = if k = 0 then 1 else 0 := by
      simp only [B, uniComp, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      have h0 : ((k + 1 : ℕ) : ℝ) * (cLog 0 * uniPow cExp 0 (k + 1)) = 0 := by simp [cLog]
      rw [h0, add_zero]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          ((k + 1 : ℕ) : ℝ) * (cLog (m + 1) * uniPow cExp (m + 1) (k + 1)) =
            (-1 : ℝ) ^ m * uniPow cExp m k - (-1 : ℝ) ^ (m + 1) * uniPow cExp (m + 1) k := by
        intro m _
        have hd := congr_fun (uniDeriv_uniPow cExp m) k
        simp only [uniDeriv, Pi.smul_apply, smul_eq_mul] at hd
        have hm1 : uniMul (uniPow cExp m) (uniDeriv cExp) k =
            uniPow cExp m k + uniPow cExp (m + 1) k := by
          rw [uniDeriv_cExp, uniMul_add_right, uniMul_one_right, uniMul_comm (uniPow cExp m) cExp]
          rfl
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        calc
          ((k + 1 : ℕ) : ℝ) * (cLog (m + 1) * uniPow cExp (m + 1) (k + 1))
              = cLog (m + 1) * (((k + 1 : ℕ) : ℝ) * uniPow cExp (m + 1) (k + 1)) := by ring
          _ = cLog (m + 1) * (((m + 1 : ℕ) : ℝ) * uniMul (uniPow cExp m) (uniDeriv cExp) k) := by
              rw [hd]
          _ = (-1 : ℝ) ^ m * (uniPow cExp m k + uniPow cExp (m + 1) k) := by
              rw [hm1]
              simp only [cLog, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              field_simp [hne]
          _ = (-1 : ℝ) ^ m * uniPow cExp m k - (-1 : ℝ) ^ (m + 1) * uniPow cExp (m + 1) k := by
              rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hterm]
      have htele :
          ∑ m ∈ Finset.range (k + 1),
              ((-1 : ℝ) ^ m * uniPow cExp m k - (-1 : ℝ) ^ (m + 1) * uniPow cExp (m + 1) k) =
            (-1 : ℝ) ^ 0 * uniPow cExp 0 k - (-1 : ℝ) ^ (k + 1) * uniPow cExp (k + 1) k :=
        Finset.sum_range_sub' (fun m ↦ (-1 : ℝ) ^ m * uniPow cExp m k) (k + 1)
      rw [htele, uniPow_eq_zero_of_lt hexp0 (Nat.lt_succ_self k)]
      simp [uniPow, uniOne]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    cases k with
    | zero =>
      norm_num at hstep ⊢
      exact hstep
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_eq_zero] at hstep ⊢
      exact hstep.resolve_left hne

/-! ### Diagonal substitution `substDiag` (`Φ` and `Φ⁻¹`) -/

/-- Substitution of `X_i ↦ ∑_{n ≥ 1} c_n X_i^n` on a single word `u`. -/
def substWord {L : ℕ} (c : ℕ → ℝ) (u : List (Fin L)) : NoncommFPS L :=
  fpsProd (u.map (fpsSeriesGen c))

theorem substWord_nil {L : ℕ} (c : ℕ → ℝ) :
    substWord c ([] : List (Fin L)) = fpsOne := by
  simp [substWord]

theorem substWord_cons {L : ℕ} (c : ℕ → ℝ) (i : Fin L) (u : List (Fin L)) :
    substWord c (i :: u) = fpsMul (fpsSeriesGen c i) (substWord c u) := by
  simp [substWord]

theorem substWord_append {L : ℕ} (c : ℕ → ℝ) (u₁ u₂ : List (Fin L)) :
    substWord c (u₁ ++ u₂) = fpsMul (substWord c u₁) (substWord c u₂) := by
  simp [substWord, fpsProd_append]

theorem substWord_eq_zero_of_lt {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) :
    ∀ (u w : List (Fin L)), w.length < u.length → substWord c u w = 0 := by
  intro u
  induction u with
  | nil => intro w hw; simp at hw
  | cons i u ih =>
    intro w hw
    simp only [List.length_cons] at hw
    rw [substWord_cons, fpsMul_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · simp [hk0, fpsSeriesGen_apply, hc0]
    · rw [ih (w.drop k) (by rw [List.length_drop]; omega), mul_zero]

theorem substWord_eq_of_length_eq {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) :
    ∀ (u w : List (Fin L)), u.length = w.length →
      substWord c u w = if w = u then (c 1) ^ u.length else 0 := by
  intro u
  induction u with
  | nil =>
    intro w hw
    cases w with
    | nil => simp [substWord_nil]
    | cons a t => simp at hw
  | cons i u ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons a t =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      rw [substWord_cons, fpsMul_apply, Finset.sum_eq_single 1]
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          fpsSeriesGen_apply, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq,
          List.length_cons, List.length_nil, ih t hw, List.cons.injEq, pow_succ']
        by_cases hai : a = i
        · by_cases htu : t = u
          · simp [hai, htu]
          · simp [hai, htu]
        · simp [hai]
      · intro k hk hk1
        have hk_le : k ≤ (a :: t).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · simp [hk0, fpsSeriesGen_apply, hc0]
        · have hlt : ((a :: t).drop k).length < u.length := by
            rw [List.length_drop, List.length_cons]
            rw [List.length_cons] at hk_le
            omega
          rw [substWord_eq_zero_of_lt hc0 u _ hlt, mul_zero]
      · intro h1; exact absurd (Finset.mem_range.mpr (by simp)) h1

/-- Diagonal substitution endomorphism `substDiag c f`, sending `X_i ↦ ∑_{k ≥ 1} c_k X_i^k`. -/
def substDiag {L : ℕ} (c : ℕ → ℝ) (f : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ ∑ m ∈ Finset.range (w.length + 1),
    ∑ u : Fin m → Fin L, f (List.ofFn u) * substWord c (List.ofFn u) w

theorem substDiag_apply {L : ℕ} (c : ℕ → ℝ) (f : NoncommFPS L) (w : List (Fin L)) :
    substDiag c f w = ∑ m ∈ Finset.range (w.length + 1),
      ∑ u : Fin m → Fin L, f (List.ofFn u) * substWord c (List.ofFn u) w := by
  rfl

theorem substDiag_zero {L : ℕ} (c : ℕ → ℝ) : substDiag c (0 : NoncommFPS L) = 0 := by
  funext w; simp [substDiag]

theorem substDiag_add {L : ℕ} (c : ℕ → ℝ) (f g : NoncommFPS L) :
    substDiag c (f + g) = substDiag c f + substDiag c g := by
  funext w
  simp only [substDiag, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem substDiag_sub {L : ℕ} (c : ℕ → ℝ) (f g : NoncommFPS L) :
    substDiag c (f - g) = substDiag c f - substDiag c g := by
  funext w
  simp only [substDiag, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem substDiag_smul {L : ℕ} (c : ℕ → ℝ) (a : ℝ) (f : NoncommFPS L) :
    substDiag c (a • f) = a • substDiag c f := by
  funext w
  simp only [substDiag, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem substDiag_sum {L : ℕ} {ι : Type*} (c : ℕ → ℝ) (s : Finset ι) (f : ι → NoncommFPS L) :
    substDiag c (∑ i ∈ s, f i) = ∑ i ∈ s, substDiag c (f i) := by
  funext w
  simp only [substDiag, Finset.sum_apply, Finset.sum_mul]
  have hinner : ∀ m ∈ Finset.range (w.length + 1),
      ∑ u : Fin m → Fin L, ∑ i ∈ s, f i (List.ofFn u) * substWord c (List.ofFn u) w =
        ∑ i ∈ s, ∑ u : Fin m → Fin L, f i (List.ofFn u) * substWord c (List.ofFn u) w :=
    fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl hinner]
  exact Finset.sum_comm

theorem substDiag_congr_le {L r : ℕ} (c : ℕ → ℝ) {f g : NoncommFPS L}
    (hfg : ∀ w, w.length ≤ r → f w = g w) :
    ∀ w, w.length ≤ r → substDiag c f w = substDiag c g w := by
  intro w hw
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hm_le : m ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hfg (List.ofFn u) (by simp; omega)]

theorem substDiag_eq_sum_of_le {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (f : NoncommFPS L)
    (w : List (Fin L)) {N : ℕ} (hN : w.length ≤ N) :
    substDiag c f w = ∑ m ∈ Finset.range (N + 1),
      ∑ u : Fin m → Fin L, f (List.ofFn u) * substWord c (List.ofFn u) w := by
  rw [substDiag]
  have hsub : Finset.range (w.length + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ hN)
  refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
  have hgt : w.length < m := by simp only [Finset.mem_range] at hm hnot; omega
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [substWord_eq_zero_of_lt hc0 (List.ofFn u) w (by simp [hgt]), mul_zero]

theorem substDiag_fpsOne {L : ℕ} (c : ℕ → ℝ) :
    substDiag c (fpsOne : NoncommFPS L) = fpsOne := by
  funext w
  rw [substDiag, Finset.sum_eq_single 0]
  · simp [substWord_nil]
  · intro m _ hm0
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : List.ofFn u ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    simp [fpsOne_apply, hne]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

theorem substDiag_fpsSingle_of_zero {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (i : Fin L) :
    substDiag c (fpsSingle i) = fpsSeriesGen c i := by
  funext w
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    simp [substDiag, fpsSingle_apply, fpsSeriesGen_apply, hc0]
  · rw [substDiag, Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
      · simp [fpsSingle_apply, substWord_cons, substWord_nil, fpsMul_one_right]
      · intro u _ hu
        have hne : List.ofFn u ≠ [i] := by
          intro h
          apply hu
          funext j
          fin_cases j
          have h0 := congr_arg (fun l ↦ l[0]?) h
          simpa using h0
        simp only [fpsSingle_apply, hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m _ hm1
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : List.ofFn u ≠ [i] := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp only [fpsSingle_apply, hne, ↓reduceIte, zero_mul]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem substDiag_fpsMul {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (f g : NoncommFPS L) :
    substDiag c (fpsMul f g) = fpsMul (substDiag c f) (substDiag c g) := by
  funext w
  have hlhs :
      substDiag c (fpsMul f g) w =
        ∑ m ∈ Finset.range (w.length + 1), ∑ k ∈ Finset.range (m + 1),
          ∑ u₁ : Fin k → Fin L, ∑ u₂ : Fin (m - k) → Fin L,
            f (List.ofFn u₁) * g (List.ofFn u₂) *
              fpsMul (substWord c (List.ofFn u₁)) (substWord c (List.ofFn u₂)) w := by
    rw [substDiag]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 :
        ∑ u : Fin m → Fin L, fpsMul f g (List.ofFn u) * substWord c (List.ofFn u) w =
          ∑ k ∈ Finset.range (m + 1), ∑ u : Fin m → Fin L,
            f ((List.ofFn u).take k) * g ((List.ofFn u).drop k) * substWord c (List.ofFn u) w := by
      simp_rw [fpsMul_apply, List.length_ofFn, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun u ↦ (fun j : Fin k ↦ u ⟨j.1, by omega⟩, fun j : Fin (m - k) ↦ u ⟨k + j.1, by omega⟩))
      (fun p i ↦ if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ by
        funext i
        by_cases hi : i.1 < k
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp; omega)
      (fun p _ ↦ by
        ext j
        · simp [j.2]
        · have hnot : ¬ k + j.1 < k := by omega
          simp only [hnot, ↓reduceDIte]
          exact congr_arg (fun x : Fin (m - k) ↦ (p.2 x).val) (Fin.ext (by simp)))
      (fun u _ ↦ ?_)
    have htake : (List.ofFn u).take k = List.ofFn (fun j : Fin k ↦ u ⟨j.1, by omega⟩) := by
      refine List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hkm]) fun i _ _ ↦ by simp
    have hdrop :
        (List.ofFn u).drop k = List.ofFn (fun j : Fin (m - k) ↦ u ⟨k + j.1, by omega⟩) := by
      refine List.ext_getElem (by simp [List.length_drop]) fun i _ _ ↦ by simp
    have happ : List.ofFn u =
        List.ofFn (fun j : Fin k ↦ u ⟨j.1, by omega⟩) ++
          List.ofFn (fun j : Fin (m - k) ↦ u ⟨k + j.1, by omega⟩) := by
      rw [← htake, ← hdrop, List.take_append_drop]
    rw [htake, hdrop, happ, substWord_append]
  have hrhs :
      fpsMul (substDiag c f) (substDiag c g) w =
        ∑ m₁ ∈ Finset.range (w.length + 1), ∑ m₂ ∈ Finset.range (w.length + 1),
          ∑ u₁ : Fin m₁ → Fin L, ∑ u₂ : Fin m₂ → Fin L,
            f (List.ofFn u₁) * g (List.ofFn u₂) *
              fpsMul (substWord c (List.ofFn u₁)) (substWord c (List.ofFn u₂)) w := by
    rw [fpsMul_apply]
    have hexp : ∀ s ∈ Finset.range (w.length + 1),
        substDiag c f (w.take s) * substDiag c g (w.drop s) =
          ∑ m₁ ∈ Finset.range (w.length + 1), ∑ m₂ ∈ Finset.range (w.length + 1),
            ∑ u₁ : Fin m₁ → Fin L, ∑ u₂ : Fin m₂ → Fin L,
              f (List.ofFn u₁) * g (List.ofFn u₂) *
                (substWord c (List.ofFn u₁) (w.take s) *
                  substWord c (List.ofFn u₂) (w.drop s)) := by
      intro s _
      have ht : (w.take s).length ≤ w.length := by rw [List.length_take]; omega
      have hd : (w.drop s).length ≤ w.length := by rw [List.length_drop]; omega
      rw [substDiag_eq_sum_of_le hc0 f (w.take s) ht, substDiag_eq_sum_of_le hc0 g (w.drop s) hd,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [← Finset.mul_sum, fpsMul_apply]
  rw [hlhs, hrhs]
  have hvanish :
      ∑ m₁ ∈ Finset.range (w.length + 1), ∑ m₂ ∈ Finset.range (w.length + 1),
          ∑ u₁ : Fin m₁ → Fin L, ∑ u₂ : Fin m₂ → Fin L,
            f (List.ofFn u₁) * g (List.ofFn u₂) *
              fpsMul (substWord c (List.ofFn u₁)) (substWord c (List.ofFn u₂)) w =
        ∑ m₁ ∈ Finset.range (w.length + 1), ∑ m₂ ∈ Finset.range (w.length - m₁ + 1),
          ∑ u₁ : Fin m₁ → Fin L, ∑ u₂ : Fin m₂ → Fin L,
            f (List.ofFn u₁) * g (List.ofFn u₂) *
              fpsMul (substWord c (List.ofFn u₁)) (substWord c (List.ofFn u₂)) w := by
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    have hm₁_le : m₁ ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m₂ hm₂ hnot ↦ ?_).symm
    have hgt : w.length < m₁ + m₂ := by simp only [Finset.mem_range] at hm₂ hnot; omega
    refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
    rw [← substWord_append, substWord_eq_zero_of_lt hc0 _ w (by simp [hgt]), mul_zero]
  rw [hvanish]
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 - p.2⟩)
    (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rcases q with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rcases q with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rfl

theorem substDiag_fpsProd {L : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (l : List (NoncommFPS L)) :
    substDiag c (fpsProd l) = fpsProd (l.map (substDiag c)) := by
  induction l with
  | nil => simp [substDiag_fpsOne]
  | cons f fs ih => simp [substDiag_fpsMul hc0, ih]

private theorem fpsSeriesGen_uniPow {L : ℕ} (c : ℕ → ℝ) (i : Fin L) (m : ℕ) :
    substWord c (List.replicate m i) = fpsSeriesGen (uniPow c m) i := by
  induction m with
  | zero =>
    funext w
    simp only [List.replicate_zero, substWord_nil, fpsOne_apply, fpsSeriesGen_apply, uniPow, uniOne]
    cases w <;> simp
  | succ m ih =>
    rw [List.replicate_succ, substWord_cons, ih, fpsMul_fpsSeriesGen]
    rfl

private theorem substDiag_fpsSeriesGen {L : ℕ} (c₁ c₂ : ℕ → ℝ) (i : Fin L) :
    substDiag c₁ (fpsSeriesGen c₂ i) = fpsSeriesGen (uniComp c₂ c₁) i := by
  funext w
  simp only [substDiag, fpsSeriesGen_apply, uniComp]
  by_cases hall : w.all (· == i) = true
  · simp only [hall, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ : Fin m ↦ i)]
    · have hrep : List.ofFn (fun _ : Fin m ↦ i) = List.replicate m i := by
        refine List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hrep, fpsSeriesGen_uniPow]
      have hall_rep : (List.replicate m i).all (· == i) = true := by simp
      simp [hall_rep, fpsSeriesGen_apply, hall]
    · intro u _ hu
      have hnotall : ((List.ofFn u).all (· == i)) = false := by
        cases h : (List.ofFn u).all (· == i) with
        | false => rfl
        | true =>
          exfalso
          apply hu
          funext j
          have hmem : u j ∈ List.ofFn u := List.mem_ofFn.mpr ⟨j, rfl⟩
          exact beq_iff_eq.mp (List.all_eq_true.mp h (u j) hmem)
      simp only [hnotall, Bool.false_eq_true, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : (List.ofFn u).all (· == i) = true
    · have hrep : List.ofFn u = List.replicate m i := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hmem : (List.ofFn u)[j] ∈ List.ofFn u := List.getElem_mem hj
        simpa using beq_iff_eq.mp (List.all_eq_true.mp hu _ hmem)
      rw [hrep, fpsSeriesGen_uniPow]
      simp [fpsSeriesGen_apply, hall]
    · have huf : (List.ofFn u).all (· == i) = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte, zero_mul]

private theorem substDiag_substDiag {L : ℕ} {c₁ c₂ : ℕ → ℝ} (hc₁ : c₁ 0 = 0) (hc₂ : c₂ 0 = 0)
    (f : NoncommFPS L) :
    substDiag c₁ (substDiag c₂ f) = substDiag (uniComp c₂ c₁) f := by
  funext w
  have hzero_comp : uniComp c₂ c₁ 0 = 0 := by simp [uniComp, hc₂]
  have hword : ∀ (u : List (Fin L)),
      substDiag c₁ (substWord c₂ u) = substWord (uniComp c₂ c₁) u := by
    intro u
    rw [substWord, substDiag_fpsProd hc₁, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ substDiag_fpsSeriesGen c₁ c₂ i
  have htrunc : ∀ v, v.length ≤ w.length →
      substDiag c₂ f v =
        (∑ m ∈ Finset.range (w.length + 1), ∑ u : Fin m → Fin L,
          f (List.ofFn u) • substWord c₂ (List.ofFn u)) v := by
    intro v hv
    rw [substDiag_eq_sum_of_le hc₂ f v hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [substDiag_congr_le c₁ htrunc w (le_refl w.length)]
  simp only [substDiag_sum, substDiag_smul, hword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (substDiag_eq_sum_of_le hzero_comp f w (le_refl w.length)).symm

theorem substDiag_id {L : ℕ} (f : NoncommFPS L) :
    substDiag (fun n ↦ if n = 1 then 1 else 0) f = f := by
  funext w
  have hc0 : (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) 0 = 0 := by simp
  rw [substDiag, Finset.sum_eq_single w.length]
  · rw [Finset.sum_eq_single (fun j : Fin w.length ↦ w[j.1])]
    · have hof : List.ofFn (fun j : Fin w.length ↦ w[j.1]) = w :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hof, substWord_eq_of_length_eq hc0 w w rfl]
      simp
    · intro u _ hu
      rw [substWord_eq_of_length_eq hc0 (List.ofFn u) w (by simp)]
      have hne : w ≠ List.ofFn u := by
        intro h
        apply hu
        funext j
        have := congr_arg (fun l ↦ l[j.1]?) h
        simpa using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m hm hmne
    have hlt : m < w.length := by have := Finset.mem_range.mp hm; omega
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hsub : substWord (fun n ↦ if n = 1 then 1 else 0) (List.ofFn u) w = 0 := by
      have h1 : ∀ (v z : List (Fin L)), v.length < z.length →
          substWord (fun n ↦ if n = 1 then 1 else 0) v z = 0 := by
        intro v
        induction v with
        | nil =>
          intro z hz
          cases z with
          | nil => simp at hz
          | cons a t => simp [substWord_nil]
        | cons a v ih =>
          intro z hz
          rw [substWord_cons, fpsMul_apply]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_le : k ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hk1 : k = 1
          · have hlt_drop : v.length < (z.drop 1).length := by
              simp only [List.length_drop, List.length_cons] at hz ⊢
              omega
            rw [hk1, ih (z.drop 1) hlt_drop, mul_zero]
          · simp [fpsSeriesGen_apply, List.length_take, Nat.min_eq_left hk_le, hk1]
      exact h1 (List.ofFn u) w (by simp [hlt])
    rw [hsub, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem substDiag_cExp_cLog {L : ℕ} (f : NoncommFPS L) :
    substDiag cExp (substDiag cLog f) = f := by
  rw [substDiag_substDiag (by simp [cExp]) (by simp [cLog])]
  have h : uniComp cLog cExp = fun n ↦ if n = 1 then 1 else 0 := funext uniComp_cLog_cExp
  rw [h, substDiag_id]

theorem substDiag_cLog_cExp {L : ℕ} (f : NoncommFPS L) :
    substDiag cLog (substDiag cExp f) = f := by
  rw [substDiag_substDiag (by simp [cLog]) (by simp [cExp])]
  have h : uniComp cExp cLog = fun n ↦ if n = 1 then 1 else 0 := funext uniComp_cExp_cLog
  rw [h, substDiag_id]

theorem substDiag_cExp_one_add_single {L : ℕ} (i : Fin L) :
    substDiag cExp (fpsOne + fpsSingle i) = expGen i := by
  rw [substDiag_add, substDiag_fpsOne, substDiag_fpsSingle_of_zero (by simp [cExp])]
  funext w
  simp only [Pi.add_apply, fpsOne_apply, fpsSeriesGen_apply, expGen_apply, cExp]
  cases w <;> simp

theorem substDiag_cExp_prod_one_add_single {L : ℕ} (s : List (Fin L)) :
    substDiag cExp (fpsProd (s.map (fun i ↦ fpsOne + fpsSingle i))) = expSeq s := by
  rw [substDiag_fpsProd (by simp [cExp]), List.map_map, expSeq_eq_fpsProd]
  congr 1
  refine List.map_congr_left fun i _ ↦ substDiag_cExp_one_add_single i

theorem prod_one_add_single_apply_of_length_eq {L : ℕ} :
    ∀ (s w : List (Fin L)), s.length = w.length →
      fpsProd (s.map (fun i ↦ fpsOne + fpsSingle i)) w = if w = s then 1 else 0 := by
  intro s
  induction s with
  | nil =>
    intro w hw
    cases w with
    | nil => simp
    | cons a t => simp at hw
  | cons i s ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons a t =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      have hgt0 : ∀ (u z : List (Fin L)), u.length < z.length →
          fpsProd (u.map (fun j ↦ fpsOne + fpsSingle j)) z = 0 := by
        intro u
        induction u with
        | nil =>
          intro z hz
          cases z with
          | nil => simp at hz
          | cons b zs => simp
        | cons b u ihu =>
          intro z hz
          simp only [List.map_cons, fpsProd_cons, fpsMul_apply]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_le : k ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hk0 : k = 0
          · rw [hk0, List.drop_zero, ihu z (by simp only [List.length_cons] at hz; omega),
              mul_zero]
          · by_cases hk1 : k = 1
            · have hlt_drop : u.length < (z.drop 1).length := by
                simp only [List.length_drop, List.length_cons] at hz ⊢
                omega
              rw [hk1, ihu (z.drop 1) hlt_drop, mul_zero]
            · have hne0 : z.take k ≠ [] := by
                intro h; have := congr_arg List.length h
                simp only [List.length_take, List.length_nil] at this; omega
              have hne1 : z.take k ≠ [b] := by
                intro h; have := congr_arg List.length h
                simp only [List.length_take, List.length_singleton] at this; omega
              simp [fpsOne_apply, fpsSingle_apply, hne0, hne1]
      simp only [List.map_cons, fpsProd_cons, fpsMul_apply]
      rw [Finset.sum_eq_single 1]
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          Pi.add_apply, fpsOne_cons, zero_add, fpsSingle_apply, List.cons.injEq, and_true, ih t hw]
        by_cases hai : a = i
        · by_cases hts : t = s <;> simp [hai, hts]
        · simp [hai]
      · intro k hk hk1
        have hk_le : k ≤ (a :: t).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · rw [hk0, List.drop_zero, hgt0 s (a :: t) (by simp; omega), mul_zero]
        · have hne0 : (a :: t).take k ≠ [] := by
            intro h; have := congr_arg List.length h
            simp only [List.length_take, List.length_nil] at this; omega
          have hne1 : (a :: t).take k ≠ [i] := by
            intro h; have := congr_arg List.length h
            simp only [List.length_take, List.length_singleton] at this; omega
          simp [fpsOne_apply, fpsSingle_apply, hne0, hne1]
      · intro h1; exact absurd (Finset.mem_range.mpr (by simp)) h1

theorem reverseFPS_substDiag {L : ℕ} (c : ℕ → ℝ) (f : NoncommFPS L) :
    reverseFPS (substDiag c f) = substDiag c (reverseFPS f) := by
  have hsw : ∀ u : List (Fin L), reverseFPS (substWord c u) = substWord c u.reverse := by
    intro u
    induction u with
    | nil =>
      funext w; simp only [substWord_nil, List.reverse_nil, reverseFPS_apply, fpsOne_apply]
      cases w <;> simp
    | cons i u ih =>
      have hgen : reverseFPS (fpsSeriesGen c i) = fpsSeriesGen c i := by
        funext w; simp [reverseFPS_apply, fpsSeriesGen_apply, List.all_reverse]
      rw [substWord_cons, reverseFPS_fpsMul, ih, hgen, List.reverse_cons, substWord_append,
        substWord_cons, substWord_nil, fpsMul_one_right]
  funext w
  simp only [reverseFPS_apply, substDiag, List.length_reverse]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_nbij'
    (fun u : Fin m → Fin L ↦ fun j ↦ u j.rev)
    (fun u : Fin m → Fin L ↦ fun j ↦ u j.rev)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ by funext j; simp)
    (fun u _ ↦ by funext j; simp)
    (fun u _ ↦ ?_)
  have hrev : List.ofFn (fun j : Fin m ↦ u j.rev) = (List.ofFn u).reverse := by
    refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  rw [hrev, ← hsw, reverseFPS_apply, List.reverse_reverse]

/-! ### Conjugated derivation `tildeDel` (`Δ̃(X_i) = 1 + X_i`) -/

/-- The derivation `Δ̃ = Φ⁻¹ ∘ Δ ∘ Φ`, satisfying `(Δ̃ f) w = (Δ f) w + |w| · f w`. -/
def tildeDel {L : ℕ} (f : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ delDeriv f w + (w.length : ℝ) * f w

theorem tildeDel_add {L : ℕ} (f g : NoncommFPS L) :
    tildeDel (f + g) = tildeDel f + tildeDel g := by
  funext w; simp only [tildeDel, delDeriv_add, Pi.add_apply]; ring

theorem tildeDel_sub {L : ℕ} (f g : NoncommFPS L) :
    tildeDel (f - g) = tildeDel f - tildeDel g := by
  funext w; simp only [tildeDel, delDeriv_sub, Pi.sub_apply]; ring

theorem tildeDel_smul {L : ℕ} (c : ℝ) (f : NoncommFPS L) :
    tildeDel (c • f) = c • tildeDel f := by
  funext w; simp only [tildeDel, delDeriv_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem tildeDel_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NoncommFPS L) :
    tildeDel (∑ i ∈ s, f i) = ∑ i ∈ s, tildeDel (f i) := by
  funext w
  simp only [tildeDel, delDeriv_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

theorem tildeDel_fpsOne {L : ℕ} : tildeDel (fpsOne : NoncommFPS L) = 0 := by
  funext w
  simp only [tildeDel, delDeriv_fpsOne, Pi.zero_apply, zero_add]
  cases w <;> simp

theorem tildeDel_fpsMul {L : ℕ} (f g : NoncommFPS L) :
    tildeDel (fpsMul f g) = fpsMul (tildeDel f) g + fpsMul f (tildeDel g) := by
  funext w
  simp only [tildeDel, delDeriv_fpsMul, fpsMul_apply, Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlen : ((w.take k).length : ℝ) + ((w.drop k).length : ℝ) = (w.length : ℝ) := by
    rw [List.length_take, Nat.min_eq_left hk_le, List.length_drop]
    exact_mod_cast Nat.add_sub_cancel' hk_le
  calc
    delDeriv f (w.take k) * g (w.drop k) + f (w.take k) * delDeriv g (w.drop k) +
        (w.length : ℝ) * (f (w.take k) * g (w.drop k))
        = delDeriv f (w.take k) * g (w.drop k) + f (w.take k) * delDeriv g (w.drop k) +
            (((w.take k).length : ℝ) + ((w.drop k).length : ℝ)) *
              (f (w.take k) * g (w.drop k)) := by rw [hlen]
    _ = (delDeriv f (w.take k) + ((w.take k).length : ℝ) * f (w.take k)) * g (w.drop k) +
          f (w.take k) * (delDeriv g (w.drop k) + ((w.drop k).length : ℝ) * g (w.drop k)) := by
      ring

private theorem delDeriv_substWord_cExp {L : ℕ} (u : List (Fin L)) :
    delDeriv (substWord cExp u) =
      substDiag cExp (tildeDel (fpsProd (u.map fpsSingle))) := by
  induction u with
  | nil =>
    simp [substWord_nil, delDeriv_fpsOne, tildeDel_fpsOne, substDiag_zero]
  | cons i u ih =>
    have heq : fpsSeriesGen cExp i = expGen i - fpsOne := by
      funext w
      simp only [Pi.sub_apply, fpsSeriesGen_apply, expGen_apply, fpsOne_apply, cExp]
      cases w <;> simp
    have hts : tildeDel (fpsSingle i) = fpsOne + fpsSingle i := by
      funext w
      simp only [tildeDel, delDeriv_fpsSingle, Pi.add_apply, fpsSingle_apply]
      by_cases hw : w = [i]
      · subst hw; simp
      · simp [hw]
    have hhead : delDeriv (fpsSeriesGen cExp i) = substDiag cExp (tildeDel (fpsSingle i)) := by
      rw [heq, delDeriv_sub, delDeriv_expGen, delDeriv_fpsOne, sub_zero, hts,
        substDiag_cExp_one_add_single]
    have hprod_sub : substWord cExp u = substDiag cExp (fpsProd (u.map fpsSingle)) := by
      rw [substDiag_fpsProd (by simp [cExp]), List.map_map, substWord]
      congr 1
      refine List.map_congr_left fun j _ ↦ (substDiag_fpsSingle_of_zero (by simp [cExp]) j).symm
    rw [substWord_cons, delDeriv_fpsMul, hhead, ih, hprod_sub, List.map_cons, fpsProd_cons,
      tildeDel_fpsMul, substDiag_add, substDiag_fpsMul (by simp [cExp]),
      substDiag_fpsMul (by simp [cExp]), substDiag_fpsSingle_of_zero (by simp [cExp])]

theorem delDeriv_substDiag_cExp {L : ℕ} (f : NoncommFPS L) :
    delDeriv (substDiag cExp f) = substDiag cExp (tildeDel f) := by
  funext w
  have hc0 : cExp 0 = 0 := by simp [cExp]
  set fTrunc : NoncommFPS L := ∑ m ∈ Finset.range (w.length + 2), ∑ u : Fin m → Fin L,
    f (List.ofFn u) • fpsProd ((List.ofFn u).map fpsSingle)
  have hfTrunc_eq : ∀ v, v.length ≤ w.length + 1 → fTrunc v = f v := by
    intro v hv
    have hmon : ∀ (u z : List (Fin L)), fpsProd (u.map fpsSingle) z = if z = u then 1 else 0 := by
      intro u
      induction u with
      | nil => intro z; cases z <;> simp
      | cons a u ih =>
        intro z
        simp only [List.map_cons, fpsProd_cons, fpsMul_apply]
        cases z with
        | nil => simp [fpsSingle_apply]
        | cons b t =>
          rw [Finset.sum_eq_single 1]
          · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              fpsSingle_apply, List.cons.injEq, and_true, ih t]
            by_cases hba : b = a
            · by_cases htu : t = u <;> simp [hba, htu]
            · simp [hba]
          · intro k hk hk1
            have hk_le : k ≤ (b :: t).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hne : (b :: t).take k ≠ [a] := by
              intro h; have := congr_arg List.length h
              simp only [List.length_take, List.length_singleton] at this; omega
            simp [fpsSingle_apply, hne]
          · intro h1; exact absurd (Finset.mem_range.mpr (by simp)) h1
    simp only [fTrunc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmon]
    rw [Finset.sum_eq_single v.length]
    · rw [Finset.sum_eq_single (fun j : Fin v.length ↦ v[j.1])]
      · have hof : List.ofFn (fun j : Fin v.length ↦ v[j.1]) = v :=
          List.ext_getElem (by simp) fun j _ _ ↦ by simp
        simp [hof]
      · intro u _ hu
        have hne : v ≠ List.ofFn u := by
          intro h; apply hu; funext j
          have := congr_arg (fun l ↦ l[j.1]?) h
          simpa using this.symm
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m _ hmv
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : v ≠ List.ofFn u := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hlhs : delDeriv (substDiag cExp f) w = delDeriv (substDiag cExp fTrunc) w := by
    rw [delDeriv_apply, delDeriv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlen : (w.take k ++ [j] ++ w.drop k).length ≤ w.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    exact (substDiag_congr_le cExp hfTrunc_eq _ hlen).symm
  have hrhs : substDiag cExp (tildeDel f) w = substDiag cExp (tildeDel fTrunc) w := by
    refine substDiag_congr_le cExp (fun v hv ↦ ?_) w (le_refl w.length)
    simp only [tildeDel]
    have h1 : delDeriv f v = delDeriv fTrunc v := by
      rw [delDeriv_apply, delDeriv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlen : (v.take k ++ [j] ++ v.drop k).length ≤ w.length + 1 := by
        simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
        omega
      exact (hfTrunc_eq _ hlen).symm
    rw [h1, hfTrunc_eq v (by omega)]
  rw [hlhs, hrhs]
  have htrunc_id : delDeriv (substDiag cExp fTrunc) = substDiag cExp (tildeDel fTrunc) := by
    simp only [fTrunc, substDiag_sum, substDiag_smul, delDeriv_sum, delDeriv_smul,
      tildeDel_sum, tildeDel_smul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    have hsw : substDiag cExp (fpsProd ((List.ofFn u).map fpsSingle)) =
        substWord cExp (List.ofFn u) := by
      rw [substDiag_fpsProd hc0, List.map_map, substWord]
      congr 1
      refine List.map_congr_left fun j _ ↦ substDiag_fpsSingle_of_zero hc0 j
    rw [hsw, delDeriv_substWord_cExp]
  exact congr_fun htrunc_id w

theorem eq_zero_le_of_tildeDel_eq_smul {L r : ℕ} {f : NoncommFPS L}
    (hf : tildeDel f = (r : ℝ) • f) (hr : ∀ w, w.length = r → f w = 0) :
    ∀ w, w.length ≤ r → f w = 0 := by
  intro w hw
  suffices ∀ d : ℕ, ∀ u : List (Fin L), u.length + d = r → f u = 0 by
    exact this (r - w.length) w (Nat.add_sub_of_le hw)
  intro d
  induction d with
  | zero => intro u hu; exact hr u (by omega)
  | succ d ih =>
    intro u hu
    have ht : delDeriv f u + (u.length : ℝ) * f u = (r : ℝ) * f u := by
      simpa [tildeDel, Pi.smul_apply, smul_eq_mul] using congr_fun hf u
    have hzero : delDeriv f u = 0 := by
      rw [delDeriv_apply]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ih (u.take k ++ [j] ++ u.drop k) ?_
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    rw [hzero, zero_add] at ht
    have hne : ((r : ℝ) - (u.length : ℝ)) ≠ 0 := by
      have hlt : (u.length : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : u.length < r)
      linarith
    have hmul : ((r : ℝ) - (u.length : ℝ)) * f u = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne

end Papers.arxiv_2604_26263
