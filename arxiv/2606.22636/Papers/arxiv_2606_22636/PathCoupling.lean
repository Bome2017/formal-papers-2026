module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-State Geodesic Path Coupling and Spectral Gap Bounds

This module provides a self-contained Bubley–Dyer path coupling interface for finite-state Markov
chains over an integer-valued geodesic graph metric `d : S → S → ℕ`.

## Main Results

- `IsStepCoupling`: one-step coupling of rows `P x` and `P y` of a transition matrix `P`.
- `isStepCoupling_of_equiv`, `isStepCoupling_diag_of_row_eq`, `isStepCoupling_add_smul`,
  `isStepCoupling_finset_sum`, `isStepCoupling_convex_sum`, `isStepCoupling_lazyChain`:
  constructors and convex-combination closure for one-step couplings.
- `abs_mulVec_sub_le_of_isStepCoupling`: Lipschitz-type difference bound from a one-step coupling.
- `lipschitz_contraction_of_natPathCoupling`: one-step Lipschitz contraction from adjacent
  path coupling over an integer-valued geodesic distance.
- `abs_eigenvalue_le_of_natPathCoupling`: every eigenvalue of a nonconstant eigenfunction has
  modulus at most `κ`.
- `secondEigenvalueAbs_le_of_natPathCoupling`, `one_sub_le_absSpectralGap_of_natPathCoupling`,
  `one_sub_le_spectralGap_of_natPathCoupling`, and
  `one_sub_mul_l2Var_le_dirichletEnergy_of_natPathCoupling`: eigenvalue modulus, absolute spectral
  gap, algebraic spectral gap, and Dirichlet-form Poincaré bounds for reversible chains.

## Source Correspondence

Supports the Bubley–Dyer path coupling arguments used in Lemma 3.1 (conditional lazy swap chain)
and Lemma 5.3 (scalar three-coordinate Bessel chain) of Weibo Fu, Qian Qin, and Guanyang Wang,
*Spectral Gap for the Binary Fixed-Margin Swap Chain*, `arXiv:2606.22636`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

section StepCoupling

variable {S : Type*} [Fintype S]

/-- A joint weight matrix `μ : S → S → ℝ` is a one-step coupling of the rows `P x` and `P y`
if all entries are nonnegative and its left and right marginals equal `P x` and `P y`. -/
def IsStepCoupling (P : Matrix S S ℝ) (x y : S) (μ : S → S → ℝ) : Prop :=
  (∀ a b, 0 ≤ μ a b) ∧ (∀ a, ∑ b, μ a b = P x a) ∧ (∀ b, ∑ a, μ a b = P y b)

/-- Definitional equality for `IsStepCoupling`. -/
theorem isStepCoupling_def (P : Matrix S S ℝ) (x y : S) (μ : S → S → ℝ) :
    IsStepCoupling P x y μ =
      ((∀ a b, 0 ≤ μ a b) ∧ (∀ a, ∑ b, μ a b = P x a) ∧ (∀ b, ∑ a, μ a b = P y b)) := by
  rfl

/-- Characterization of `IsStepCoupling` in terms of nonnegativity and row/column marginals. -/
@[simp]
theorem isStepCoupling_iff (P : Matrix S S ℝ) (x y : S) (μ : S → S → ℝ) :
    IsStepCoupling P x y μ ↔
      (∀ a b, 0 ≤ μ a b) ∧ (∀ a, ∑ b, μ a b = P x a) ∧ (∀ b, ∑ a, μ a b = P y b) := Iff.rfl

/-- Every entry of a one-step coupling is nonnegative. -/
theorem IsStepCoupling.nonneg {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    (h : IsStepCoupling P x y μ) (a b : S) : 0 ≤ μ a b :=
  h.1 a b

/-- Summing a one-step coupling over the second coordinate recovers the transition row `P x`. -/
theorem IsStepCoupling.sum_right {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    (h : IsStepCoupling P x y μ) (a : S) : ∑ b : S, μ a b = P x a :=
  h.2.1 a

/-- Summing a one-step coupling over the first coordinate recovers the transition row `P y`. -/
theorem IsStepCoupling.sum_left {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    (h : IsStepCoupling P x y μ) (b : S) : ∑ a : S, μ a b = P y b :=
  h.2.2 b

/-- Transposing a one-step coupling of `(x, y)` yields a one-step coupling of `(y, x)`. -/
theorem IsStepCoupling.symm {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    (h : IsStepCoupling P x y μ) : IsStepCoupling P y x (fun a b ↦ μ b a) :=
  ⟨fun a b ↦ h.nonneg b a, fun a ↦ h.sum_left a, fun b ↦ h.sum_right b⟩

/-- Bijection-induced coupling between rows `P x` and `P y` satisfying `P x a = P y (e a)`. -/
theorem isStepCoupling_of_equiv [DecidableEq S] {P : Matrix S S ℝ} {x y : S} (e : S ≃ S)
    (hP : ∀ a, 0 ≤ P x a) (he : ∀ a, P x a = P y (e a)) :
    IsStepCoupling P x y (fun a b ↦ if b = e a then P x a else 0) := by
  refine ⟨fun a b ↦ by dsimp only; split_ifs <;> [exact hP a; exact le_rfl], fun a ↦ ?_, fun b ↦ ?_⟩
  · simp
  · have hsum :
        (∑ a : S, if b = e a then P x a else 0) =
          ∑ a : S, if a = e.symm b then P x a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hiff : b = e a ↔ a = e.symm b := by
        constructor
        · intro h; simp [h]
        · intro h; simp [h]
      simp only [hiff]
    rw [hsum]
    simp [he]

/-- Expected value of `d` under a bijection-induced coupling collapses to a single sum. -/
theorem sum_equiv_mul_eq [DecidableEq S] (w : S → ℝ) (e : S ≃ S) (d : S → S → ℝ) :
    ∑ a : S, ∑ b : S, (if b = e a then w a else 0) * d a b = ∑ a : S, w a * d a (e a) := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-- Diagonal (coalescing) coupling of two states with identical transition rows `P x = P y`. -/
theorem isStepCoupling_diag_of_row_eq [DecidableEq S] {P : Matrix S S ℝ} {x y : S}
    (hP : ∀ a, 0 ≤ P x a) (hrow : ∀ a, P x a = P y a) :
    IsStepCoupling P x y (fun a b ↦ if a = b then P x a else 0) := by
  have h := isStepCoupling_of_equiv (Equiv.refl S) hP hrow
  have hfun :
      (fun a b ↦ if b = Equiv.refl S a then P x a else 0) =
        (fun a b ↦ if a = b then P x a else 0) := by
    funext a b
    simp only [Equiv.refl_apply]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  rwa [hfun] at h

/-- The expected distance under a diagonal weight vanishes whenever `d a a = 0`. -/
theorem sum_diag_mul_eq_zero [DecidableEq S] (w : S → ℝ) {d : S → S → ℝ}
    (hd : ∀ a, d a a = 0) :
    ∑ a : S, ∑ b : S, (if a = b then w a else 0) * d a b = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hinner :
      (∑ b : S, (if a = b then w a else 0) * d a b) =
        ∑ b : S, if b = a then w a * d a b else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  rw [hinner]
  simp [hd a]

/-- The independent (product) coupling of rows `P x` and `P y` of a stochastic matrix. -/
theorem isStepCoupling_prod {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x y : S) :
    IsStepCoupling P x y (fun a b ↦ P x a * P y b) := by
  refine ⟨fun a b ↦ mul_nonneg (hP.nonneg x a) (hP.nonneg y b), fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [← Finset.mul_sum, hP.row_sum y, mul_one]
  · rw [← Finset.sum_mul, hP.row_sum x, one_mul]

/-- Nonnegative linear combination of two one-step couplings. -/
theorem isStepCoupling_add_smul {Q₁ Q₂ : Matrix S S ℝ} {x y : S} {w₁ w₂ : ℝ}
    {μ₁ μ₂ : S → S → ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : IsStepCoupling Q₁ x y μ₁) (h₂ : IsStepCoupling Q₂ x y μ₂) :
    IsStepCoupling (w₁ • Q₁ + w₂ • Q₂) x y (w₁ • μ₁ + w₂ • μ₂) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hw₁ (h₁.nonneg a b)) (mul_nonneg hw₂ (h₂.nonneg a b))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.sum_right a,
      h₂.sum_right a]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.sum_left b,
      h₂.sum_left b]

/-- A nonnegative `Finset`-indexed linear combination of one-step couplings is a one-step
coupling of the corresponding mixture of transition matrices. -/
theorem isStepCoupling_finset_sum {ι : Type*} (s : Finset ι) {P : Matrix S S ℝ}
    {w : ι → ℝ} {Q : ι → Matrix S S ℝ} {x y : S} {μ : ι → S → S → ℝ}
    (hP : P = ∑ i ∈ s, w i • Q i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, IsStepCoupling (Q i) x y (μ i)) :
    IsStepCoupling P x y (∑ i ∈ s, w i • μ i) := by
  subst hP
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((hμ i hi).nonneg a b)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, (hμ i hi).sum_right a]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, (hμ i hi).sum_left b]

/-- Nonnegative mixture of couplings over a finite index type, preserving both the coupling
property and the weighted expected-distance upper bound. -/
theorem isStepCoupling_convex_sum {ι : Type*} [Fintype ι] {P : Matrix S S ℝ}
    {w : ι → ℝ} {Q : ι → Matrix S S ℝ} {x y : S} {μ : ι → S → S → ℝ}
    {d : S → S → ℝ} {κ : ι → ℝ}
    (hP : P = ∑ i : ι, w i • Q i) (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ i, IsStepCoupling (Q i) x y (μ i))
    (hdist : ∀ i, ∑ a : S, ∑ b : S, μ i a b * d a b ≤ κ i) :
    IsStepCoupling P x y (∑ i : ι, w i • μ i) ∧
      ∑ a : S, ∑ b : S, (∑ i : ι, w i • μ i) a b * d a b ≤ ∑ i : ι, w i * κ i := by
  refine ⟨isStepCoupling_finset_sum Finset.univ hP (fun i _ ↦ hw i) (fun i _ ↦ hμ i), ?_⟩
  have hexp :
      (∑ a : S, ∑ b : S, (∑ i : ι, w i • μ i) a b * d a b) =
        ∑ i : ι, w i * ∑ a : S, ∑ b : S, μ i a b * d a b := by
    calc
      (∑ a : S, ∑ b : S, (∑ i : ι, w i • μ i) a b * d a b)
          = ∑ a : S, ∑ b : S, ∑ i : ι, w i * (μ i a b * d a b) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      _ = ∑ a : S, ∑ i : ι, ∑ b : S, w i * (μ i a b * d a b) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ a : S, ∑ b : S, w i * (μ i a b * d a b) := Finset.sum_comm
      _ = ∑ i : ι, w i * ∑ a : S, ∑ b : S, μ i a b * d a b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
  rw [hexp]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdist i) (hw i)

/-- Coupling the lazy chain `P.lazyChain = (1/2) • (1 + P)` by keeping both states fixed with
probability `1/2` and following a one-step coupling `μ` of `P` with probability `1/2`. -/
theorem isStepCoupling_lazyChain [DecidableEq S] {P : Matrix S S ℝ} {x y : S}
    {μ : S → S → ℝ} (hμ : IsStepCoupling P x y μ) :
    IsStepCoupling P.lazyChain x y
      ((1 / 2 : ℝ) • (fun a b ↦ if a = x ∧ b = y then (1 : ℝ) else 0) + (1 / 2 : ℝ) • μ) := by
  have hid : IsStepCoupling (1 : Matrix S S ℝ) x y
      (fun a b ↦ if a = x ∧ b = y then (1 : ℝ) else 0) := by
    refine ⟨fun a b ↦ by dsimp only; split_ifs <;> norm_num, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases hax : a = x
      · subst hax
        simp
      · simp [hax, Ne.symm hax]
    · by_cases hby : b = y
      · subst hby
        simp
      · simp [hby, Ne.symm hby]
  have hlazy : P.lazyChain = (1 / 2 : ℝ) • (1 : Matrix S S ℝ) + (1 / 2 : ℝ) • P := by
    rw [Matrix.lazyChain_def, smul_add]
  rw [hlazy]
  exact isStepCoupling_add_smul (by norm_num) (by norm_num) hid hμ

/-- Difference of `P *ᵥ f` at `x` and `y` expressed as the coupled expectation of `f a - f b`. -/
theorem mulVec_sub_eq_sum_of_isStepCoupling {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    (hμ : IsStepCoupling P x y μ) (f : S → ℝ) :
    (P *ᵥ f) x - (P *ᵥ f) y = ∑ a : S, ∑ b : S, μ a b * (f a - f b) := by
  simp only [Matrix.mulVec, dotProduct]
  have hleft : (∑ a : S, P x a * f a) = ∑ a : S, ∑ b : S, μ a b * f a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hμ.sum_right a, Finset.sum_mul]
  have hright : (∑ b : S, P y b * f b) = ∑ a : S, ∑ b : S, μ a b * f b := by
    calc
      (∑ b : S, P y b * f b) = ∑ b : S, ∑ a : S, μ a b * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hμ.sum_left b, Finset.sum_mul]
      _ = ∑ a : S, ∑ b : S, μ a b * f b := Finset.sum_comm
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- A one-step coupling bounds `|(P *ᵥ f) x - (P *ᵥ f) y|` by `L` times the expected distance
whenever `f` is `L`-Lipschitz with respect to `d`. -/
theorem abs_mulVec_sub_le_of_isStepCoupling {P : Matrix S S ℝ} {x y : S} {μ : S → S → ℝ}
    {f : S → ℝ} {d : S → S → ℝ} {L : ℝ}
    (hμ : IsStepCoupling P x y μ) (hf : ∀ a b, |f a - f b| ≤ L * d a b) :
    |(P *ᵥ f) x - (P *ᵥ f) y| ≤ L * ∑ a : S, ∑ b : S, μ a b * d a b := by
  rw [mulVec_sub_eq_sum_of_isStepCoupling hμ f]
  calc
    |∑ a : S, ∑ b : S, μ a b * (f a - f b)|
        ≤ ∑ a : S, |∑ b : S, μ a b * (f a - f b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : S, ∑ b : S, |μ a b * (f a - f b)| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : S, ∑ b : S, μ a b * |f a - f b| := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hμ.nonneg a b)]
    _ ≤ ∑ a : S, ∑ b : S, μ a b * (L * d a b) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (hf a b) (hμ.nonneg a b)
    _ = L * ∑ a : S, ∑ b : S, μ a b * d a b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring

end StepCoupling

section NatPathCoupling

variable {S : Type*} [Fintype S]

/-- Bubley–Dyer path coupling for an integer-valued geodesic distance: if every adjacent pair
`d x y = 1` admits a one-step coupling with expected distance at most `κ`, then `P` contracts
every `L`-Lipschitz observable to a `(κ * L)`-Lipschitz observable. -/
theorem lipschitz_contraction_of_natPathCoupling
    {P : Matrix S S ℝ} {d : S → S → ℕ} {κ L : ℝ}
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ)
    (hL : 0 ≤ L) {f : S → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * (d x y : ℝ)) :
    ∀ x y, |(P *ᵥ f) x - (P *ᵥ f) y| ≤ (κ * L) * (d x y : ℝ) := by
  have hmain : ∀ k : ℕ, ∀ x y : S, d x y = k →
      |(P *ᵥ f) x - (P *ᵥ f) y| ≤ (κ * L) * (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      have heq : x = y := by
        by_contra hne
        exact Nat.ne_of_gt (hd_pos hne) hxy
      subst heq
      simp
    | succ k ih =>
      intro x y hxy
      have hne : x ≠ y := by
        intro heq
        subst heq
        rw [hd_self] at hxy
        exact Nat.zero_ne_add_one k hxy
      obtain ⟨z, hxz, hzy⟩ := hd_step hne
      obtain ⟨μ, hμ, hdist⟩ := hcouple x z hxz
      have hstep1 : |(P *ᵥ f) x - (P *ᵥ f) z| ≤ κ * L := by
        calc
          |(P *ᵥ f) x - (P *ᵥ f) z|
              ≤ L * ∑ a : S, ∑ b : S, μ a b * (d a b : ℝ) :=
                abs_mulVec_sub_le_of_isStepCoupling hμ hf
          _ ≤ L * κ := mul_le_mul_of_nonneg_left hdist hL
          _ = κ * L := mul_comm L κ
      have hzy' : d z y = k := by omega
      have hstep2 : |(P *ᵥ f) z - (P *ᵥ f) y| ≤ (κ * L) * (k : ℝ) := ih z y hzy'
      have htri :
          |(P *ᵥ f) x - (P *ᵥ f) y| ≤
            |(P *ᵥ f) x - (P *ᵥ f) z| + |(P *ᵥ f) z - (P *ᵥ f) y| := by
        have hsub : (P *ᵥ f) x - (P *ᵥ f) y =
            ((P *ᵥ f) x - (P *ᵥ f) z) + ((P *ᵥ f) z - (P *ᵥ f) y) := by ring
        rw [hsub]
        exact abs_add_le _ _
      push_cast
      linarith
  intro x y
  exact hmain (d x y) x y rfl

/-- Iterated `t`-step Lipschitz contraction under integer-valued geodesic path coupling. -/
theorem lipschitz_contraction_pow_of_natPathCoupling [DecidableEq S]
    {P : Matrix S S ℝ} {d : S → S → ℕ} {κ L : ℝ}
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hκ0 : 0 ≤ κ)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ)
    (hL : 0 ≤ L) {f : S → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * (d x y : ℝ)) (t : ℕ) :
    ∀ x y, |((P ^ t) *ᵥ f) x - ((P ^ t) *ᵥ f) y| ≤ (κ ^ t * L) * (d x y : ℝ) := by
  induction t with
  | zero =>
    intro x y
    simpa using hf x y
  | succ t ih =>
    intro x y
    have hpow : (P ^ (t + 1)) *ᵥ f = P *ᵥ ((P ^ t) *ᵥ f) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    have hstep := lipschitz_contraction_of_natPathCoupling hd_self hd_pos hd_step hcouple
      (mul_nonneg (pow_nonneg hκ0 t) hL) ih x y
    simpa [pow_succ', mul_assoc] using hstep

/-- Every real eigenvalue associated with a nonconstant eigenfunction of `P` satisfies `|r| ≤ κ`
under integer-valued geodesic path coupling with contraction rate `κ`. -/
theorem abs_eigenvalue_le_of_natPathCoupling
    {P : Matrix S S ℝ} {d : S → S → ℕ} {κ r : ℝ} {f : S → ℝ}
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ)
    (heig : P *ᵥ f = r • f) (hnonconst : ∃ x y, f x ≠ f y) :
    |r| ≤ κ := by
  classical
  obtain ⟨x₁, y₁, hne₁⟩ := hnonconst
  have hxy₁ : x₁ ≠ y₁ := fun h ↦ hne₁ (congrArg f h)
  let φ : S × S → ℝ := fun p ↦ if p.1 = p.2 then 0 else |f p.1 - f p.2| / (d p.1 p.2 : ℝ)
  have hne_univ : (Finset.univ : Finset (S × S)).Nonempty := ⟨(x₁, y₁), Finset.mem_univ _⟩
  let L : ℝ := Finset.univ.sup' hne_univ φ
  have hL_pos : 0 < L := by
    have hφ_pos : 0 < φ (x₁, y₁) := by
      dsimp only [φ]
      simp only [hxy₁, ↓reduceIte]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne₁)) (Nat.cast_pos.mpr (hd_pos hxy₁))
    exact lt_of_lt_of_le hφ_pos (Finset.le_sup' φ (Finset.mem_univ (x₁, y₁)))
  have hLip : ∀ a b : S, |f a - f b| ≤ L * (d a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [hd_self]
    · have hle : φ (a, b) ≤ L := Finset.le_sup' φ (Finset.mem_univ (a, b))
      dsimp only [φ] at hle
      simp only [hab, ↓reduceIte] at hle
      exact (div_le_iff₀ (Nat.cast_pos.mpr (hd_pos hab))).mp hle
  obtain ⟨⟨x₀, y₀⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' hne_univ φ
  have hxy₀ : x₀ ≠ y₀ := by
    intro heq
    dsimp only [φ] at hmax
    simp only [heq, ↓reduceIte] at hmax
    linarith [hL_pos]
  have hd₀_pos : (0 : ℝ) < (d x₀ y₀ : ℝ) := Nat.cast_pos.mpr (hd_pos hxy₀)
  have hdiff₀ : |f x₀ - f y₀| = L * (d x₀ y₀ : ℝ) := by
    dsimp only [φ] at hmax
    simp only [hxy₀, ↓reduceIte] at hmax
    exact (div_eq_iff hd₀_pos.ne').mp hmax.symm
  have hcontract :=
    lipschitz_contraction_of_natPathCoupling hd_self hd_pos hd_step hcouple hL_pos.le hLip x₀ y₀
  have hlhs : |(P *ᵥ f) x₀ - (P *ᵥ f) y₀| = |r| * (L * (d x₀ y₀ : ℝ)) := by
    rw [heig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, hdiff₀]
  rw [hlhs, mul_assoc] at hcontract
  exact le_of_mul_le_mul_right hcontract (mul_pos hL_pos hd₀_pos)

/-- For a reversible finite Markov chain with strictly positive stationary distribution `π`,
integer-valued geodesic path coupling with rate `κ ≥ 0` bounds the second-largest eigenvalue
modulus by `P.secondEigenvalueAbs ≤ κ`. -/
theorem secondEigenvalueAbs_le_of_natPathCoupling [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {d : S → S → ℕ} {κ : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hκ0 : 0 ≤ κ)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ) :
    P.secondEigenvalueAbs ≤ κ := by
  rcases subsingleton_or_nontrivial S with _ | hnt
  · rw [Matrix.secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ_prob hπ]
    exact hκ0
  · obtain ⟨f, r, hf_ne, hf_mean, hf_eig, hr_abs⟩ :=
      Matrix.exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hP hrev hπ_prob hπ
    have hnonconst : ∃ x y : S, f x ≠ f y := by
      by_contra hconst
      push Not at hconst
      obtain ⟨x₀⟩ := hnt.to_nonempty
      have hf_eq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
      have hmean0 : f x₀ = 0 := by
        have h1 := hf_mean
        rw [hf_eq, l2Inner_def] at h1
        simp only [mul_one] at h1
        rw [← Finset.sum_mul, (isProbDist_iff.mp hπ_prob).2, one_mul] at h1
        exact h1
      exact hf_ne (by rw [hf_eq, hmean0]; rfl)
    rw [← hr_abs]
    exact abs_eigenvalue_le_of_natPathCoupling hd_self hd_pos hd_step hcouple hf_eig hnonconst

/-- For a reversible finite Markov chain with strictly positive stationary distribution `π`,
integer-valued geodesic path coupling with rate `κ ≥ 0` implies the absolute spectral gap bound
`1 - κ ≤ P.absSpectralGap`. -/
theorem one_sub_le_absSpectralGap_of_natPathCoupling [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {d : S → S → ℕ} {κ : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hκ0 : 0 ≤ κ)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ) :
    1 - κ ≤ P.absSpectralGap := by
  rw [Matrix.absSpectralGap_def]
  linarith [secondEigenvalueAbs_le_of_natPathCoupling hP hrev hπ_prob hπ
    hd_self hd_pos hd_step hκ0 hcouple]

/-- For a reversible finite Markov chain with strictly positive stationary distribution `π`,
integer-valued geodesic path coupling with rate `κ ≥ 0` implies the algebraic spectral gap bound
`1 - κ ≤ P.spectralGap`. -/
theorem one_sub_le_spectralGap_of_natPathCoupling [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {d : S → S → ℕ} {κ : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hκ0 : 0 ≤ κ)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ) :
    1 - κ ≤ P.spectralGap :=
  (one_sub_le_absSpectralGap_of_natPathCoupling hP hrev hπ_prob hπ
    hd_self hd_pos hd_step hκ0 hcouple).trans (Matrix.absSpectralGap_le_spectralGap P)

/-- Dirichlet-form Poincaré inequality implied by integer-valued geodesic path coupling. -/
theorem one_sub_mul_l2Var_le_dirichletEnergy_of_natPathCoupling
    {P : Matrix S S ℝ} {π : S → ℝ} {d : S → S → ℕ} {κ : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ {x y}, x ≠ y → 0 < d x y)
    (hd_step : ∀ {x y}, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y)
    (hκ0 : 0 ≤ κ)
    (hcouple : ∀ x y, d x y = 1 →
      ∃ μ : S → S → ℝ, IsStepCoupling P x y μ ∧ ∑ a, ∑ b, μ a b * (d a b : ℝ) ≤ κ)
    (f : S → ℝ) :
    (1 - κ) * l2Var π f ≤ P.dirichletEnergy π f := by
  classical
  have hgap := one_sub_le_spectralGap_of_natPathCoupling hP hrev hπ_prob hπ
    hd_self hd_pos hd_step hκ0 hcouple
  exact (mul_le_mul_of_nonneg_right hgap (l2Var_nonneg hπ_prob f)).trans
    (Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ f)

end NatPathCoupling

end Papers.arxiv_2606_22636
