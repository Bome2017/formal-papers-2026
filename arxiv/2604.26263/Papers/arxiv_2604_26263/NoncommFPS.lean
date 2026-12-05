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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noncommutative Formal Power Series Algebra

Implements the noncommutative formal power series ring `NoncommFPS L := List (Fin L) → ℝ` with
Cauchy convolution `fpsMul`, exponential generator series `expGen`/`expSeq`/`expTarget`, the
letter-deletion derivation `delDeriv` (`Δ(X_i) = 1`), and the reversal-sign antipode `antipode`.

## Main definitions

* `Papers.arxiv_2604_26263.NoncommFPS`: formal power series in `L` noncommuting indeterminates.
* `Papers.arxiv_2604_26263.fpsOne`, `fpsMul`, `fpsSingle`, `fpsProd`: algebraic operations.
* `Papers.arxiv_2604_26263.expGen`, `expNegGen`, `expSeq`, `expNegSeq`, `expTarget`:
  exponential series and exact inverses.
* `Papers.arxiv_2604_26263.delDeriv`: letter-deletion derivation `Δ` with `Δ(X_i) = 1`.
* `Papers.arxiv_2604_26263.antipode`, `reverseFPS`: anti-automorphisms on `NoncommFPS L`.

## Main results

* `Papers.arxiv_2604_26263.delDeriv_fpsMul`, `delDeriv_expSeq`, `delDeriv_expTarget`:
  derivation and eigenfunction properties of `Δ`.
* `Papers.arxiv_2604_26263.eq_zero_le_of_delDeriv_eq_smul`: degree-reduction lemma for
  eigenfunctions of `Δ`.
* `Papers.arxiv_2604_26263.antipode_fpsMul`, `antipode_expSeq`, `antipode_expTarget`:
  exact antipode inversion `S(expSeq s) = expNegSeq s`.
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators

/-! ### Noncommutative formal power series `NoncommFPS L` -/

/-- Formal power series in `L` noncommuting indeterminates indexed by words `List (Fin L)`. -/
abbrev NoncommFPS (L : ℕ) := List (Fin L) → ℝ

/-- Multiplicative identity `1` in `NoncommFPS L`. -/
def fpsOne {L : ℕ} : NoncommFPS L :=
  fun w ↦ if w = [] then 1 else 0

/-- Cauchy convolution product on `NoncommFPS L`. -/
def fpsMul {L : ℕ} (f g : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k)

/-- Single-letter monomial `X_i` in `NoncommFPS L`. -/
def fpsSingle {L : ℕ} (i : Fin L) : NoncommFPS L :=
  fun w ↦ if w = [i] then 1 else 0

@[simp]
theorem fpsOne_nil {L : ℕ} : (fpsOne : NoncommFPS L) [] = 1 := by
  rfl

@[simp]
theorem fpsOne_cons {L : ℕ} (i : Fin L) (w : List (Fin L)) :
    (fpsOne : NoncommFPS L) (i :: w) = 0 := by
  rfl

theorem fpsOne_apply {L : ℕ} (w : List (Fin L)) :
    (fpsOne : NoncommFPS L) w = if w = [] then 1 else 0 := by
  rfl

theorem fpsMul_apply {L : ℕ} (f g : NoncommFPS L) (w : List (Fin L)) :
    fpsMul f g w = ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k) := by
  rfl

theorem fpsSingle_apply {L : ℕ} (i : Fin L) (w : List (Fin L)) :
    fpsSingle i w = if w = [i] then 1 else 0 := by
  rfl

theorem fpsMul_zero_left {L : ℕ} (g : NoncommFPS L) : fpsMul 0 g = 0 := by
  funext w
  simp [fpsMul]

theorem fpsMul_zero_right {L : ℕ} (f : NoncommFPS L) : fpsMul f 0 = 0 := by
  funext w
  simp [fpsMul]

theorem fpsMul_add_left {L : ℕ} (f₁ f₂ g : NoncommFPS L) :
    fpsMul (f₁ + f₂) g = fpsMul f₁ g + fpsMul f₂ g := by
  funext w
  simp only [fpsMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem fpsMul_add_right {L : ℕ} (f g₁ g₂ : NoncommFPS L) :
    fpsMul f (g₁ + g₂) = fpsMul f g₁ + fpsMul f g₂ := by
  funext w
  simp only [fpsMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fpsMul_sub_left {L : ℕ} (f₁ f₂ g : NoncommFPS L) :
    fpsMul (f₁ - f₂) g = fpsMul f₁ g - fpsMul f₂ g := by
  funext w
  simp only [fpsMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem fpsMul_sub_right {L : ℕ} (f g₁ g₂ : NoncommFPS L) :
    fpsMul f (g₁ - g₂) = fpsMul f g₁ - fpsMul f g₂ := by
  funext w
  simp only [fpsMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem fpsMul_smul_left {L : ℕ} (c : ℝ) (f g : NoncommFPS L) :
    fpsMul (c • f) g = c • fpsMul f g := by
  funext w
  simp only [fpsMul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem fpsMul_smul_right {L : ℕ} (c : ℝ) (f g : NoncommFPS L) :
    fpsMul f (c • g) = c • fpsMul f g := by
  funext w
  simp only [fpsMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fpsMul_finset_sum_left {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NoncommFPS L)
    (g : NoncommFPS L) :
    fpsMul (∑ i ∈ s, f i) g = ∑ i ∈ s, fpsMul (f i) g := by
  funext w
  simp only [fpsMul, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem fpsMul_finset_sum_right {L : ℕ} {ι : Type*} (s : Finset ι) (f : NoncommFPS L)
    (g : ι → NoncommFPS L) :
    fpsMul f (∑ i ∈ s, g i) = ∑ i ∈ s, fpsMul f (g i) := by
  funext w
  simp only [fpsMul, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem fpsMul_one_left {L : ℕ} (f : NoncommFPS L) : fpsMul fpsOne f = f := by
  funext w
  rw [fpsMul, Finset.sum_eq_single 0]
  · simp
  · intro k hk hne
    have htake : w.take k ≠ [] := by
      intro h
      have hlen : (w.take k).length = 0 := by simp [h]
      rw [List.length_take] at hlen
      have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp [fpsOne, htake]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

theorem fpsMul_one_right {L : ℕ} (f : NoncommFPS L) : fpsMul f fpsOne = f := by
  funext w
  rw [fpsMul, Finset.sum_eq_single w.length]
  · simp
  · intro k hk hne
    have hdrop : w.drop k ≠ [] := by
      intro h
      have hlen : (w.drop k).length = 0 := by simp [h]
      rw [List.length_drop] at hlen
      have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp [fpsOne, hdrop]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h0

theorem fpsMul_assoc {L : ℕ} (f g h : NoncommFPS L) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext w
  simp only [fpsMul]
  have hlhs :
      ∑ k ∈ Finset.range (w.length + 1),
          (∑ j ∈ Finset.range ((w.take k).length + 1),
            f ((w.take k).take j) * g ((w.take k).drop j)) * h (w.drop k) =
        ∑ k ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (k + 1),
          f (w.take j) * g ((w.drop j).take (k - j)) * h (w.drop k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [List.length_take, Nat.min_eq_left hk_le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [List.take_take, Nat.min_eq_left hj_le, List.drop_take]
  have hrhs :
      ∑ j ∈ Finset.range (w.length + 1),
          f (w.take j) * ∑ m ∈ Finset.range ((w.drop j).length + 1),
            g ((w.drop j).take m) * h ((w.drop j).drop m) =
        ∑ j ∈ Finset.range (w.length + 1), ∑ m ∈ Finset.range (w.length - j + 1),
          f (w.take j) * g ((w.drop j).take m) * h (w.drop (j + m)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.length_drop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [List.drop_drop, mul_assoc]
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 - p.2⟩)
    (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rcases q with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rcases q with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : b + (a - b) = a := by omega
    dsimp only
    rw [hadd]

theorem fpsMul_congr_le {L r : ℕ} {f₁ f₂ g₁ g₂ : NoncommFPS L}
    (hf : ∀ w, w.length ≤ r → f₁ w = f₂ w)
    (hg : ∀ w, w.length ≤ r → g₁ w = g₂ w) :
    ∀ w, w.length ≤ r → fpsMul f₁ g₁ w = fpsMul f₂ g₂ w := by
  intro w hw
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (w.take k).length ≤ r := by rw [List.length_take]; omega
  have h2 : (w.drop k).length ≤ r := by rw [List.length_drop]; omega
  rw [hf (w.take k) h1, hg (w.drop k) h2]

/-- Product of a list of noncommutative formal power series. -/
def fpsProd {L : ℕ} : List (NoncommFPS L) → NoncommFPS L
  | [] => fpsOne
  | f :: fs => fpsMul f (fpsProd fs)

@[simp]
theorem fpsProd_nil {L : ℕ} : fpsProd ([] : List (NoncommFPS L)) = fpsOne := by
  rfl

@[simp]
theorem fpsProd_cons {L : ℕ} (f : NoncommFPS L) (fs : List (NoncommFPS L)) :
    fpsProd (f :: fs) = fpsMul f (fpsProd fs) := by
  rfl

theorem fpsProd_append {L : ℕ} (l₁ l₂ : List (NoncommFPS L)) :
    fpsProd (l₁ ++ l₂) = fpsMul (fpsProd l₁) (fpsProd l₂) := by
  induction l₁ with
  | nil => simp [fpsMul_one_left]
  | cons f fs ih => simp [ih, fpsMul_assoc]

/-! ### Univariate generator series, `expGen`, `expSeq`, and `expTarget` -/

/-- Univariate formal power series `∑_n c_n X_i^n` in a single generator `X_i`. -/
def fpsSeriesGen {L : ℕ} (c : ℕ → ℝ) (i : Fin L) : NoncommFPS L :=
  fun w ↦ if w.all (· == i) then c w.length else 0

theorem fpsSeriesGen_apply {L : ℕ} (c : ℕ → ℝ) (i : Fin L) (w : List (Fin L)) :
    fpsSeriesGen c i w = if w.all (· == i) then c w.length else 0 := by
  rfl

private theorem list_all_eq_iff_take_drop {L : ℕ} (w : List (Fin L)) (i : Fin L) (k : ℕ) :
    w.all (· == i) = ((w.take k).all (· == i) && (w.drop k).all (· == i)) := by
  rw [← List.all_append, List.take_append_drop]

theorem fpsMul_fpsSeriesGen {L : ℕ} (c₁ c₂ : ℕ → ℝ) (i : Fin L) :
    fpsMul (fpsSeriesGen c₁ i) (fpsSeriesGen c₂ i) =
      fpsSeriesGen (fun n ↦ ∑ k ∈ Finset.range (n + 1), c₁ k * c₂ (n - k)) i := by
  funext w
  simp only [fpsMul, fpsSeriesGen]
  by_cases hall : w.all (· == i) = true
  · simp only [hall, ↓reduceIte]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit := list_all_eq_iff_take_drop w i k
    rw [hall, eq_comm, Bool.and_eq_true] at hsplit
    simp only [hsplit.1, hsplit.2, ↓reduceIte, List.length_take, Nat.min_eq_left hk_le,
      List.length_drop]
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsplit := list_all_eq_iff_take_drop w i k
    by_cases h1 : (w.take k).all (· == i) = true
    · by_cases h2 : (w.drop k).all (· == i) = true
      · rw [h1, h2] at hsplit
        exact absurd hsplit hall
      · simp [h2]
    · simp [h1]

/-- Exponential series `exp(X_i) = ∑_{n ≥ 0} X_i^n / n!`. -/
noncomputable def expGen {L : ℕ} (i : Fin L) : NoncommFPS L :=
  fpsSeriesGen (fun n ↦ (n.factorial : ℝ)⁻¹) i

theorem expGen_apply {L : ℕ} (i : Fin L) (w : List (Fin L)) :
    expGen i w = if w.all (· == i) then (w.length.factorial : ℝ)⁻¹ else 0 := by
  rfl

/-- Inverse exponential series `exp(-X_i) = ∑_{n ≥ 0} (-1)^n X_i^n / n!`. -/
noncomputable def expNegGen {L : ℕ} (i : Fin L) : NoncommFPS L :=
  fpsSeriesGen (fun n ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ)⁻¹) i

private theorem cauchy_exp_expNeg (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ)⁻¹) =
      if n = 0 then 1 else 0 := by
  have hbinom := add_pow (1 : ℝ) (-1 : ℝ) n
  simp only [add_neg_cancel, one_pow, one_mul] at hbinom
  have hrew :
      ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ)⁻¹) =
        (n.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hne_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne_nk : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hne_n, hne_k, hne_nk]
    rw [← hch]
    ring
  rw [hrew, ← hbinom]
  cases n <;> simp

theorem fpsMul_expGen_expNegGen {L : ℕ} (i : Fin L) :
    fpsMul (expGen i) (expNegGen i) = fpsOne := by
  rw [expGen, expNegGen, fpsMul_fpsSeriesGen]
  funext w
  simp only [fpsSeriesGen, fpsOne, cauchy_exp_expNeg]
  cases w <;> simp

theorem fpsMul_expNegGen_expGen {L : ℕ} (i : Fin L) :
    fpsMul (expNegGen i) (expGen i) = fpsOne := by
  rw [expGen, expNegGen, fpsMul_fpsSeriesGen]
  funext w
  have hcomm :
      ∑ k ∈ Finset.range (w.length + 1),
          ((-1 : ℝ) ^ k * (k.factorial : ℝ)⁻¹) * ((w.length - k).factorial : ℝ)⁻¹ =
        ∑ k ∈ Finset.range (w.length + 1),
          (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (w.length - k) * ((w.length - k).factorial : ℝ)⁻¹) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : w.length + 1 - 1 - k = w.length - k := by omega
    have h2 : w.length - (w.length - k) = k := by omega
    rw [h1, h2]
    ring
  simp only [fpsSeriesGen, fpsOne, hcomm, cauchy_exp_expNeg]
  cases w <;> simp

/-- Ordered exponential product `exp(X_{s_1}) ⋯ exp(X_{s_m})` in `NoncommFPS L`. -/
noncomputable def expSeq {L : ℕ} (s : List (Fin L)) : NoncommFPS L :=
  fpsProd (s.map expGen)

/-- Exact inverse `exp(-X_{s_m}) ⋯ exp(-X_{s_1})` of `expSeq s`. -/
noncomputable def expNegSeq {L : ℕ} (s : List (Fin L)) : NoncommFPS L :=
  fpsProd (s.reverse.map expNegGen)

@[simp]
theorem expSeq_nil {L : ℕ} : expSeq ([] : List (Fin L)) = fpsOne := by
  rfl

@[simp]
theorem expSeq_cons {L : ℕ} (i : Fin L) (s : List (Fin L)) :
    expSeq (i :: s) = fpsMul (expGen i) (expSeq s) := by
  rfl

theorem expSeq_eq_fpsProd {L : ℕ} (s : List (Fin L)) :
    expSeq s = fpsProd (s.map expGen) := by
  rfl

@[simp]
theorem expSeq_apply_nil {L : ℕ} (s : List (Fin L)) : expSeq s [] = 1 := by
  induction s with
  | nil => simp
  | cons a s ih => simp [expSeq_cons, fpsMul, expGen, fpsSeriesGen, ih]

@[simp]
theorem expNegSeq_nil {L : ℕ} : expNegSeq ([] : List (Fin L)) = fpsOne := by
  rfl

theorem expSeq_append {L : ℕ} (s₁ s₂ : List (Fin L)) :
    expSeq (s₁ ++ s₂) = fpsMul (expSeq s₁) (expSeq s₂) := by
  simp [expSeq, fpsProd_append]

theorem expNegSeq_append {L : ℕ} (s₁ s₂ : List (Fin L)) :
    expNegSeq (s₁ ++ s₂) = fpsMul (expNegSeq s₂) (expNegSeq s₁) := by
  simp [expNegSeq, fpsProd_append]

theorem fpsMul_expSeq_expNegSeq {L : ℕ} (s : List (Fin L)) :
    fpsMul (expSeq s) (expNegSeq s) = fpsOne := by
  induction s with
  | nil => simp [expSeq, expNegSeq, fpsMul_one_left]
  | cons i s ih =>
    rw [expSeq_cons, expNegSeq, List.reverse_cons, List.map_append, List.map_singleton,
      fpsProd_append, fpsProd_cons, fpsProd_nil, fpsMul_one_right, ← expNegSeq,
      fpsMul_assoc, ← fpsMul_assoc (expSeq s), ih, fpsMul_one_left, fpsMul_expGen_expNegGen]

theorem fpsMul_expNegSeq_expSeq {L : ℕ} (s : List (Fin L)) :
    fpsMul (expNegSeq s) (expSeq s) = fpsOne := by
  induction s with
  | nil => simp [expSeq, expNegSeq, fpsMul_one_left]
  | cons i s ih =>
    rw [expSeq_cons, expNegSeq, List.reverse_cons, List.map_append, List.map_singleton,
      fpsProd_append, fpsProd_cons, fpsProd_nil, fpsMul_one_right, ← expNegSeq,
      fpsMul_assoc, ← fpsMul_assoc (expNegGen i), fpsMul_expNegGen_expGen, fpsMul_one_left, ih]

/-- Target ideal exponential series `exp(∑_i x_i X_i)` in `NoncommFPS L`. -/
noncomputable def expTarget {L : ℕ} (x : Fin L → ℝ) : NoncommFPS L :=
  fun w ↦ (w.length.factorial : ℝ)⁻¹ * (w.map x).prod

@[simp]
theorem expTarget_nil {L : ℕ} (x : Fin L → ℝ) : expTarget x [] = 1 := by
  simp [expTarget]

theorem expTarget_apply {L : ℕ} (x : Fin L → ℝ) (w : List (Fin L)) :
    expTarget x w = (w.length.factorial : ℝ)⁻¹ * (w.map x).prod := by
  rfl

theorem fpsMul_expTarget_smul {L : ℕ} (a b : ℝ) (y : Fin L → ℝ) :
    fpsMul (expTarget (a • y)) (expTarget (b • y)) = expTarget ((a + b) • y) := by
  funext w
  simp only [fpsMul, expTarget]
  have hprod : ∀ (c : ℝ) (u : List (Fin L)),
      (u.map (c • y)).prod = c ^ u.length * (u.map y).prod := by
    intro c u
    induction u with
    | nil => simp
    | cons i u ih =>
      simp only [List.map_cons, List.prod_cons, Pi.smul_apply, smul_eq_mul, ih,
        List.length_cons, pow_succ']
      ring
  have hsplit : ∀ k ≤ w.length,
      ((w.take k).map y).prod * ((w.drop k).map y).prod = (w.map y).prod := by
    intro k _
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  have hterm :
      ∑ k ∈ Finset.range (w.length + 1),
          ((w.take k).length.factorial : ℝ)⁻¹ * ((w.take k).map (a • y)).prod *
            (((w.drop k).length.factorial : ℝ)⁻¹ * ((w.drop k).map (b • y)).prod) =
        ((w.length.factorial : ℝ)⁻¹ * (∑ k ∈ Finset.range (w.length + 1),
          a ^ k * b ^ (w.length - k) * (w.length.choose k : ℝ))) * (w.map y).prod := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hprod a, hprod b, List.length_take, Nat.min_eq_left hk_le, List.length_drop]
    have hsp := hsplit k hk_le
    have hch : (w.length.choose k : ℝ) * (k.factorial : ℝ) * ((w.length - k).factorial : ℝ) =
        (w.length.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hne_n : (w.length.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_nk : ((w.length - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      (k.factorial : ℝ)⁻¹ * (a ^ k * ((w.take k).map y).prod) *
          (((w.length - k).factorial : ℝ)⁻¹ * (b ^ (w.length - k) * ((w.drop k).map y).prod))
          = ((k.factorial : ℝ)⁻¹ * ((w.length - k).factorial : ℝ)⁻¹ *
              (a ^ k * b ^ (w.length - k))) *
            (((w.take k).map y).prod * ((w.drop k).map y).prod) := by ring
      _ = ((w.length.factorial : ℝ)⁻¹ * (a ^ k * b ^ (w.length - k) * (w.length.choose k : ℝ))) *
            (w.map y).prod := by
        rw [hsp]
        congr 1
        field_simp [hne_n, hne_k, hne_nk]
        rw [← hch]
        ring
  rw [hterm, ← add_pow a b w.length, hprod (a + b) w]
  ring

/-! ### The letter-deletion derivation `delDeriv` (`Δ(X_i) = 1`) -/

/-- The unique derivation `Δ` on `NoncommFPS L` with `Δ(X_i) = 1` for every `i : Fin L`. -/
def delDeriv {L : ℕ} (f : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ ∑ j : Fin L, ∑ k ∈ Finset.range (w.length + 1), f (w.take k ++ [j] ++ w.drop k)

theorem delDeriv_apply {L : ℕ} (f : NoncommFPS L) (w : List (Fin L)) :
    delDeriv f w =
      ∑ j : Fin L, ∑ k ∈ Finset.range (w.length + 1), f (w.take k ++ [j] ++ w.drop k) := by
  rfl

theorem delDeriv_zero {L : ℕ} : delDeriv (0 : NoncommFPS L) = 0 := by
  funext w
  simp [delDeriv]

theorem delDeriv_add {L : ℕ} (f g : NoncommFPS L) :
    delDeriv (f + g) = delDeriv f + delDeriv g := by
  funext w
  simp [delDeriv, Finset.sum_add_distrib]

theorem delDeriv_sub {L : ℕ} (f g : NoncommFPS L) :
    delDeriv (f - g) = delDeriv f - delDeriv g := by
  funext w
  simp [delDeriv, Finset.sum_sub_distrib]

theorem delDeriv_smul {L : ℕ} (c : ℝ) (f : NoncommFPS L) :
    delDeriv (c • f) = c • delDeriv f := by
  funext w
  simp [delDeriv, Finset.mul_sum]

theorem delDeriv_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NoncommFPS L) :
    delDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, delDeriv (f i) := by
  funext w
  simp only [delDeriv, Finset.sum_apply]
  have hinner : ∀ j : Fin L,
      ∑ k ∈ Finset.range (w.length + 1), ∑ i ∈ s, f i (w.take k ++ [j] ++ w.drop k) =
        ∑ i ∈ s, ∑ k ∈ Finset.range (w.length + 1), f i (w.take k ++ [j] ++ w.drop k) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  exact Finset.sum_comm

theorem delDeriv_fpsOne {L : ℕ} : delDeriv (fpsOne : NoncommFPS L) = 0 := by
  funext w
  simp only [delDeriv, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : w.take k ++ [j] ++ w.drop k ≠ [] := by simp
  simp only [fpsOne, hne, ↓reduceIte]

theorem delDeriv_fpsSingle {L : ℕ} (i : Fin L) : delDeriv (fpsSingle i) = fpsOne := by
  funext w
  simp only [delDeriv, fpsSingle, fpsOne]
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Finset.sum_range_one, List.take_nil, List.nil_append,
      List.drop_nil, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | cons a t =>
    simp only [List.cons_ne_nil, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ (a :: t).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : ((a :: t).take k ++ [j] ++ (a :: t).drop k) ≠ [i] := by
      intro h
      have hlen := congr_arg List.length h
      simp only [List.length_append, List.length_take, List.length_drop, List.length_cons] at hlen
      omega
    simp only [hne, ↓reduceIte]

theorem delDeriv_fpsMul {L : ℕ} (f g : NoncommFPS L) :
    delDeriv (fpsMul f g) = fpsMul (delDeriv f) g + fpsMul f (delDeriv g) := by
  funext w
  simp only [delDeriv, fpsMul, Pi.add_apply]
  have hrhs :
      (∑ m ∈ Finset.range (w.length + 1),
          (∑ j : Fin L, ∑ p ∈ Finset.range ((w.take m).length + 1),
            f ((w.take m).take p ++ [j] ++ (w.take m).drop p)) * g (w.drop m)) +
        (∑ m ∈ Finset.range (w.length + 1),
          f (w.take m) * (∑ j : Fin L, ∑ q ∈ Finset.range ((w.drop m).length + 1),
            g ((w.drop m).take q ++ [j] ++ (w.drop m).drop q))) =
      ∑ j : Fin L,
        ((∑ m ∈ Finset.range (w.length + 1), ∑ p ∈ Finset.range (m + 1),
            f (w.take p ++ [j] ++ (w.take m).drop p) * g (w.drop m)) +
          (∑ m ∈ Finset.range (w.length + 1), ∑ q ∈ Finset.range (w.length - m + 1),
            f (w.take m) * g ((w.drop m).take q ++ [j] ++ w.drop (m + q)))) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [List.length_take, Nat.min_eq_left hm_le]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [List.take_take, Nat.min_eq_left hp_le]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [List.length_drop]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [List.drop_drop]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlhs_len : ∀ p ∈ Finset.range (w.length + 1),
      (w.take p ++ [j] ++ w.drop p).length = w.length + 1 := by
    intro p hp
    have hp_le : p ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
    omega
  have hlhs_split :
      ∑ p ∈ Finset.range (w.length + 1),
          ∑ s ∈ Finset.range ((w.take p ++ [j] ++ w.drop p).length + 1),
            f ((w.take p ++ [j] ++ w.drop p).take s) *
              g ((w.take p ++ [j] ++ w.drop p).drop s) =
        (∑ p ∈ Finset.range (w.length + 1), ∑ s ∈ Finset.Ico (p + 1) (w.length + 2),
            f ((w.take p ++ [j] ++ w.drop p).take s) *
              g ((w.take p ++ [j] ++ w.drop p).drop s)) +
          (∑ p ∈ Finset.range (w.length + 1), ∑ s ∈ Finset.range (p + 1),
            f ((w.take p ++ [j] ++ w.drop p).take s) *
              g ((w.take p ++ [j] ++ w.drop p).drop s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p + 1 ≤ w.length + 2 := by have := Finset.mem_range.mp hp; omega
    rw [hlhs_len p hp, ← Finset.sum_range_add_sum_Ico _ hp1, add_comm]
  rw [hlhs_split]
  congr 1
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ ⟨x.2 - 1, x.1⟩)
      (fun y ↦ ⟨y.2, y.1 + 1⟩)
      (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
      omega
    · rcases y with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
      omega
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rcases y with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hy
      exact Sigma.ext (by dsimp) (heq_of_eq rfl)
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
      have hlen1 : (w.take a ++ [j]).length = a + 1 := by
        simp only [List.length_append, List.length_take, List.length_singleton]; omega
      have htake_eq : (w.take a ++ [j] ++ w.drop a).take b =
          w.take a ++ [j] ++ (w.take (b - 1)).drop a := by
        rw [List.take_append, List.take_of_length_le (by omega), hlen1, List.drop_take]
        congr 1
        have hsub : b - (a + 1) = b - 1 - a := by omega
        rw [hsub]
      have hdrop_eq : (w.take a ++ [j] ++ w.drop a).drop b = w.drop (b - 1) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen1,
          List.drop_drop]
        congr 1
        omega
      dsimp only
      rw [htake_eq, hdrop_eq]
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ ⟨x.2, x.1 - x.2⟩)
      (fun y ↦ ⟨y.1 + y.2, y.1⟩)
      (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
    · rcases y with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rcases y with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hy
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rcases x with ⟨a, b⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hba : b ≤ a := by omega
      have htake_eq : (w.take a ++ [j] ++ w.drop a).take b = w.take b := by
        rw [List.append_assoc, List.take_append_of_le_length
          (by simp only [List.length_take]; omega),
          List.take_take, Nat.min_eq_left hba]
      have hdrop_eq : (w.take a ++ [j] ++ w.drop a).drop b =
          (w.drop b).take (a - b) ++ [j] ++ w.drop (b + (a - b)) := by
        have hadd : b + (a - b) = a := by omega
        rw [hadd, List.append_assoc, List.drop_append_of_le_length
          (by simp only [List.length_take]; omega),
          ← List.append_assoc, List.drop_take]
      dsimp only
      rw [htake_eq, hdrop_eq]

theorem delDeriv_expGen {L : ℕ} (i : Fin L) :
    delDeriv (expGen i) = expGen i := by
  funext w
  simp only [delDeriv, expGen, fpsSeriesGen]
  rw [Finset.sum_eq_single i]
  · by_cases hall : w.all (· == i) = true
    · simp only [hall, ↓reduceIte]
      have hterm : ∀ k ∈ Finset.range (w.length + 1),
          (if (w.take k ++ [i] ++ w.drop k).all (· == i) = true then
            ((w.take k ++ [i] ++ w.drop k).length.factorial : ℝ)⁻¹ else 0) =
          ((w.length + 1).factorial : ℝ)⁻¹ := by
        intro k hk
        have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsplit := list_all_eq_iff_take_drop w i k
        rw [hall, eq_comm, Bool.and_eq_true] at hsplit
        have hall' : (w.take k ++ [i] ++ w.drop k).all (· == i) = true := by
          simp [List.all_append, hsplit.1, hsplit.2]
        have hlen' : (w.take k ++ [i] ++ w.drop k).length = w.length + 1 := by
          simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
          omega
        simp only [hall', hlen', ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hne : ((w.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfalse : ((w.take k ++ [i] ++ w.drop k).all (· == i)) = false := by
        cases hc : (w.take k ++ [i] ++ w.drop k).all (· == i) with
        | false => rfl
        | true =>
          exfalso
          simp only [List.all_append, Bool.and_eq_true] at hc
          have hsplit := list_all_eq_iff_take_drop w i k
          rw [hc.1.1, hc.2] at hsplit
          exact hall hsplit
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  · intro j _ hji
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfalse : ((w.take k ++ [j] ++ w.drop k).all (· == i)) = false := by
      cases hc : (w.take k ++ [j] ++ w.drop k).all (· == i) with
      | false => rfl
      | true =>
        exfalso
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hc
        exact hji hc.1.2
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem delDeriv_expNegGen {L : ℕ} (i : Fin L) :
    delDeriv (expNegGen i) = -expNegGen i := by
  funext w
  simp only [delDeriv, expNegGen, fpsSeriesGen, Pi.neg_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hall : w.all (· == i) = true
    · simp only [hall, ↓reduceIte]
      have hterm : ∀ k ∈ Finset.range (w.length + 1),
          (if (w.take k ++ [i] ++ w.drop k).all (· == i) = true then
            (-1 : ℝ) ^ (w.take k ++ [i] ++ w.drop k).length *
              ((w.take k ++ [i] ++ w.drop k).length.factorial : ℝ)⁻¹ else 0) =
          (-1 : ℝ) ^ (w.length + 1) * ((w.length + 1).factorial : ℝ)⁻¹ := by
        intro k hk
        have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsplit := list_all_eq_iff_take_drop w i k
        rw [hall, eq_comm, Bool.and_eq_true] at hsplit
        have hall' : (w.take k ++ [i] ++ w.drop k).all (· == i) = true := by
          simp [List.all_append, hsplit.1, hsplit.2]
        have hlen' : (w.take k ++ [i] ++ w.drop k).length = w.length + 1 := by
          simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
          omega
        simp only [hall', hlen', ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hne : ((w.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfalse : ((w.take k ++ [i] ++ w.drop k).all (· == i)) = false := by
        cases hc : (w.take k ++ [i] ++ w.drop k).all (· == i) with
        | false => rfl
        | true =>
          exfalso
          simp only [List.all_append, Bool.and_eq_true] at hc
          have hsplit := list_all_eq_iff_take_drop w i k
          rw [hc.1.1, hc.2] at hsplit
          exact hall hsplit
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  · intro j _ hji
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfalse : ((w.take k ++ [j] ++ w.drop k).all (· == i)) = false := by
      cases hc : (w.take k ++ [j] ++ w.drop k).all (· == i) with
      | false => rfl
      | true =>
        exfalso
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hc
        exact hji hc.1.2
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem delDeriv_expSeq {L : ℕ} (s : List (Fin L)) :
    delDeriv (expSeq s) = (s.length : ℝ) • expSeq s := by
  induction s with
  | nil => simp [expSeq_nil, delDeriv_fpsOne]
  | cons i s ih =>
    rw [expSeq_cons, delDeriv_fpsMul, delDeriv_expGen, ih, fpsMul_smul_right, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

theorem delDeriv_expNegSeq {L : ℕ} (s : List (Fin L)) :
    delDeriv (expNegSeq s) = -(s.length : ℝ) • expNegSeq s := by
  induction s with
  | nil => simp [expNegSeq, delDeriv_fpsOne]
  | cons i s ih =>
    rw [expNegSeq, List.reverse_cons, List.map_append, List.map_singleton, fpsProd_append,
      fpsProd_cons, fpsProd_nil, fpsMul_one_right, ← expNegSeq, delDeriv_fpsMul, ih,
      delDeriv_expNegGen]
    have hneg : fpsMul (expNegSeq s) (-expNegGen i) = -fpsMul (expNegSeq s) (expNegGen i) := by
      funext w; simp [fpsMul]
    rw [fpsMul_smul_left, hneg, List.length_cons, Nat.cast_add, Nat.cast_one]
    funext w
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem delDeriv_expTarget {L : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1) (m : ℝ) :
    delDeriv (expTarget (m • y)) = m • expTarget (m • y) := by
  funext w
  simp only [delDeriv, expTarget, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ (j : Fin L), ∀ k ∈ Finset.range (w.length + 1),
      (((w.take k ++ [j] ++ w.drop k).length.factorial : ℝ)⁻¹ *
          ((w.take k ++ [j] ++ w.drop k).map (m • y)).prod) =
        (((w.length + 1).factorial : ℝ)⁻¹ * (m * y j)) * (w.map (m • y)).prod := by
    intro j k hk
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlen' : (w.take k ++ [j] ++ w.drop k).length = w.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    have hprod' : ((w.take k ++ [j] ++ w.drop k).map (m • y)).prod =
        (m * y j) * (w.map (m • y)).prod := by
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Pi.smul_apply, smul_eq_mul]
      have hre : ((w.take k).map (m • y)).prod * ((w.drop k).map (m • y)).prod =
          (w.map (m • y)).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      rw [← hre]
      ring
    rw [hlen', hprod']
    ring
  have hinner : ∀ j : Fin L,
      ∑ k ∈ Finset.range (w.length + 1),
          (((w.take k ++ [j] ++ w.drop k).length.factorial : ℝ)⁻¹ *
            ((w.take k ++ [j] ++ w.drop k).map (m • y)).prod) =
        y j * (m * ((w.length.factorial : ℝ)⁻¹ * (w.map (m • y)).prod)) := by
    intro j
    rw [Finset.sum_congr rfl (hterm j), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : ((w.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  simp_rw [hinner, ← Finset.sum_mul, hy, one_mul]

/-- Key degree-reduction principle: any eigenfunction `Δ f = m • f` (`m ≠ 0`) that vanishes at
degree `r` automatically vanishes at all degrees `0, 1, …, r`. -/
theorem eq_zero_le_of_delDeriv_eq_smul {L : ℕ} {f : NoncommFPS L} {m : ℝ} (hm : m ≠ 0)
    (hf : delDeriv f = m • f) {r : ℕ} (hr : ∀ w, w.length = r → f w = 0) :
    ∀ w, w.length ≤ r → f w = 0 := by
  intro w hw
  suffices ∀ d : ℕ, ∀ u : List (Fin L), u.length + d = r → f u = 0 by
    exact this (r - w.length) w (Nat.add_sub_of_le hw)
  intro d
  induction d with
  | zero =>
    intro u hu
    exact hr u (by omega)
  | succ d ih =>
    intro u hu
    have hdel : delDeriv f u = m * f u := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hf u
    have hzero : delDeriv f u = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ih (u.take k ++ [j] ++ u.drop k) ?_
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    have hmf : m * f u = 0 := hdel.symm.trans hzero
    exact (mul_eq_zero.mp hmf).resolve_left hm

/-! ### Antipode and reversal anti-automorphisms -/

/-- Reversal-sign anti-automorphism `S(X_{w_1}⋯X_{w_d}) = (-1)^d X_{w_d}⋯X_{w_1}`. -/
def antipode {L : ℕ} (f : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ (-1 : ℝ) ^ w.length * f w.reverse

theorem antipode_apply {L : ℕ} (f : NoncommFPS L) (w : List (Fin L)) :
    antipode f w = (-1 : ℝ) ^ w.length * f w.reverse := by
  rfl

theorem antipode_add {L : ℕ} (f g : NoncommFPS L) :
    antipode (f + g) = antipode f + antipode g := by
  funext w; simp only [antipode, Pi.add_apply]; ring

theorem antipode_smul {L : ℕ} (c : ℝ) (f : NoncommFPS L) :
    antipode (c • f) = c • antipode f := by
  funext w; simp only [antipode, Pi.smul_apply, smul_eq_mul]; ring

theorem antipode_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NoncommFPS L) :
    antipode (∑ i ∈ s, f i) = ∑ i ∈ s, antipode (f i) := by
  funext w; simp only [antipode, Finset.sum_apply, Finset.mul_sum]

private theorem list_reverse_take_eq {α : Type*} (w : List α) {k : ℕ} (hkn : k ≤ w.length) :
    w.reverse.take (w.length - k) = (w.drop k).reverse := by
  refine List.ext_getElem ?_ fun j hj _ ↦ ?_
  · simp only [List.length_take, List.length_reverse, List.length_drop]
    omega
  · simp only [List.length_take, List.length_reverse] at hj
    simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop]
    congr 1
    omega

private theorem list_reverse_drop_eq {α : Type*} (w : List α) {k : ℕ} (hkn : k ≤ w.length) :
    w.reverse.drop (w.length - k) = (w.take k).reverse := by
  refine List.ext_getElem ?_ fun j hj _ ↦ ?_
  · simp only [List.length_drop, List.length_reverse, List.length_take]
    omega
  · simp only [List.length_drop, List.length_reverse] at hj
    simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.length_take,
      Nat.min_eq_left hkn]
    congr 1
    omega

theorem antipode_fpsMul {L : ℕ} (f g : NoncommFPS L) :
    antipode (fpsMul f g) = fpsMul (antipode g) (antipode f) := by
  funext w
  simp only [antipode, fpsMul]
  rw [List.length_reverse, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : w.length + 1 - 1 - k = w.length - k := by omega
  rw [h1, list_reverse_take_eq w hkn, list_reverse_drop_eq w hkn,
    List.length_take, Nat.min_eq_left hkn, List.length_drop]
  have hpow : (-1 : ℝ) ^ w.length = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (w.length - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hpow]
  ring

theorem antipode_expGen {L : ℕ} (i : Fin L) : antipode (expGen i) = expNegGen i := by
  funext w
  simp only [antipode, expGen, expNegGen, fpsSeriesGen, List.length_reverse, List.all_reverse]
  by_cases h : w.all (· == i) = true <;> simp [h]

theorem antipode_expSeq {L : ℕ} (s : List (Fin L)) : antipode (expSeq s) = expNegSeq s := by
  induction s with
  | nil =>
    funext w
    simp only [expSeq_nil, expNegSeq, List.reverse_nil, List.map_nil, fpsProd_nil, antipode, fpsOne]
    cases w <;> simp
  | cons i s ih =>
    rw [expSeq_cons, antipode_fpsMul, ih, antipode_expGen]
    simp [expNegSeq, fpsProd_append, fpsMul_one_right]

theorem antipode_expTarget {L : ℕ} (x : Fin L → ℝ) : antipode (expTarget x) = expTarget (-x) := by
  funext w
  simp only [antipode, expTarget, List.length_reverse]
  have hprod : (w.map (-x)).prod = (-1 : ℝ) ^ w.length * (w.reverse.map x).prod := by
    induction w with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, Pi.neg_apply, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, List.length_cons, pow_succ', ih]
      ring
  rw [hprod]
  ring

/-- Reversal anti-automorphism on `NoncommFPS L`. -/
def reverseFPS {L : ℕ} (f : NoncommFPS L) : NoncommFPS L :=
  fun w ↦ f w.reverse

theorem reverseFPS_apply {L : ℕ} (f : NoncommFPS L) (w : List (Fin L)) :
    reverseFPS f w = f w.reverse := by
  rfl

theorem reverseFPS_fpsMul {L : ℕ} (f g : NoncommFPS L) :
    reverseFPS (fpsMul f g) = fpsMul (reverseFPS g) (reverseFPS f) := by
  funext w
  simp only [reverseFPS, fpsMul]
  rw [List.length_reverse, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : w.length + 1 - 1 - k = w.length - k := by omega
  rw [h1, list_reverse_take_eq w hkn, list_reverse_drop_eq w hkn, mul_comm]

theorem reverseFPS_expSeq {L : ℕ} (s : List (Fin L)) :
    reverseFPS (expSeq s) = expSeq s.reverse := by
  induction s with
  | nil =>
    funext w
    simp only [expSeq_nil, List.reverse_nil, reverseFPS, fpsOne]
    cases w <;> simp
  | cons i s ih =>
    have hgen : reverseFPS (expGen i) = expGen i := by
      funext w; simp [reverseFPS, expGen, fpsSeriesGen, List.all_reverse]
    rw [expSeq_cons, reverseFPS_fpsMul, ih, hgen, List.reverse_cons, expSeq_append, expSeq_cons,
      expSeq_nil, fpsMul_one_right]

end Papers.arxiv_2604_26263
