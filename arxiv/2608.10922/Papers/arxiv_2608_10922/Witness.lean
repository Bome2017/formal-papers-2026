module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.LocalKL
public import Papers.arxiv_2608_10922.SLWeightEnumerators

import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate $[[4,2,2]]_2^{\otimes 2}$ Pure Disjoint $(3, 2)$-qLRC Witness

This module constructs and verifies a concrete non-degenerate $[[8, 4, 2]]_2$ pure disjoint
$(r = 3, \delta = 2)$-quantum locally recoverable code with parameters
$q = 2, s = 2, N = 4, r = 3, \delta = 2, d = 2, K = 16$, formed as the tensor product of two
$[[4, 2, 2]]_2$ stabilizer codes, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_10922.fourQubitEvenParity`: even-parity predicate on `Fin 4 → ZMod 2`.
* `Papers.arxiv_2608_10922.fourQubitAllOnes`: the all-ones string `1111 : Fin 4 → ZMod 2`.
* `Papers.arxiv_2608_10922.fourQubitCodeProjector`: the rank-4 orthogonal projector of the
  $[[4, 2, 2]]_2$ stabilizer code $\langle X^{\otimes 4}, Z^{\otimes 4}\rangle$.
* `Papers.arxiv_2608_10922.weightTwoLogicalOp`: the weight-2 logical operator $X_0 X_1$ on
  4 qubits.
* `Papers.arxiv_2608_10922.fourQubitCodeTensorProjector`: the rank-16 tensor-product code
  projector $P = P_{[[4,2,2]]} \otimes P_{[[4,2,2]]}$ on `BlockCfg 2 4 2`.

## Main theorems

* `Papers.arxiv_2608_10922.isCodeProjector_fourQubitCodeProjector`,
  `Papers.arxiv_2608_10922.fourQubitCodeProjector_mul_blockBasisOp_mul_eq_zero`,
  `Papers.arxiv_2608_10922.not_isDetectable_fourQubitCodeProjector_weightTwo`:
  single-block $[[4, 2, 2]]_2$ projector and distance properties.
* `Papers.arxiv_2608_10922.isCodeProjector_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.localProjector_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.hasLocalDistanceAtLeast_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.isDisjointQuantumLRC_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.hasGlobalDistanceAtLeast_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.not_hasGlobalDistanceAtLeast_three_fourQubitCodeTensorProjector`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorA_fourQubitCodeTensorProjector_eq_zero`,
  `Papers.arxiv_2608_10922.exists_nonzero_mem_correctablePatterns_two_four`:
  full joint verification of the pure disjoint $(3, 2)$-qLRC witness.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Definitions for the $[[4,2,2]]_2$ code and its two-block tensor product -/

/-- Even-parity predicate on 4-qubit computational basis strings `Fin 4 → ZMod 2`. -/
def fourQubitEvenParity (x : Fin 4 → ZMod 2) : Prop :=
  (∑ j : Fin 4, x j) = 0

/-- Definitional characterization of `fourQubitEvenParity`. -/
theorem fourQubitEvenParity_def (x : Fin 4 → ZMod 2) :
    fourQubitEvenParity x ↔ (∑ j : Fin 4, x j) = 0 := by rfl

/-- Decidability of `fourQubitEvenParity`. -/
instance instDecidablePredFourQubitEvenParity : DecidablePred fourQubitEvenParity :=
  fun x ↦ inferInstanceAs (Decidable ((∑ j : Fin 4, x j) = 0))

/-- The all-ones string `1111 : Fin 4 → ZMod 2`. -/
def fourQubitAllOnes : Fin 4 → ZMod 2 :=
  fun _ ↦ 1

/-- Definitional expansion of `fourQubitAllOnes`. -/
theorem fourQubitAllOnes_def : fourQubitAllOnes = fun _ : Fin 4 ↦ (1 : ZMod 2) := by rfl

/-- Entrywise evaluation of `fourQubitAllOnes`. -/
@[simp]
theorem fourQubitAllOnes_apply (j : Fin 4) : fourQubitAllOnes j = 1 := by rfl

/-- Orthogonal projector onto the 4-dimensional $[[4,2,2]]_2$ stabilizer code
$\langle X^{\otimes 4}, Z^{\otimes 4}\rangle$:
its code space is spanned by $\frac{1}{\sqrt{2}}(\ket{x} + \ket{x + 1111})$ over even-parity
strings $x \in \mathbb{F}_2^4$. -/
def fourQubitCodeProjector : Matrix (Fin 4 → ZMod 2) (Fin 4 → ZMod 2) ℂ :=
  Matrix.of fun x y ↦
    if (∑ j : Fin 4, x j) = 0 ∧ (y = x ∨ y = x + fourQubitAllOnes) then (2 : ℂ)⁻¹ else 0

/-- Definitional expansion of `fourQubitCodeProjector`. -/
theorem fourQubitCodeProjector_def :
    fourQubitCodeProjector =
      Matrix.of fun x y ↦
        if (∑ j : Fin 4, x j) = 0 ∧ (y = x ∨ y = x + fourQubitAllOnes) then
          (2 : ℂ)⁻¹
        else 0 := by rfl

/-- Entrywise evaluation of `fourQubitCodeProjector`. -/
@[simp]
theorem fourQubitCodeProjector_apply (x y : Fin 4 → ZMod 2) :
    fourQubitCodeProjector x y =
      if (∑ j : Fin 4, x j) = 0 ∧ (y = x ∨ y = x + fourQubitAllOnes) then
        (2 : ℂ)⁻¹
      else 0 := by rfl

/-- Weight-2 logical $X_0 X_1$ operator on 4 qubits. -/
def weightTwoLogicalOp : Fin 4 → ZMod 2 × ZMod 2 :=
  fun j ↦ if j = 0 ∨ j = 1 then (1, 0) else (0, 0)

/-- Definitional expansion of `weightTwoLogicalOp`. -/
theorem weightTwoLogicalOp_def :
    weightTwoLogicalOp = fun j : Fin 4 ↦ if j = 0 ∨ j = 1 then (1, 0) else (0, 0) := by rfl

/-- Entrywise evaluation of `weightTwoLogicalOp`. -/
@[simp]
theorem weightTwoLogicalOp_apply (j : Fin 4) :
    weightTwoLogicalOp j = if j = 0 ∨ j = 1 then (1, 0) else (0, 0) := by rfl

/-- Two-block tensor-product code projector $P_{[[4,2,2]]} \otimes P_{[[4,2,2]]}$ on
`BlockCfg 2 4 2`, realizing an $[[8, 4, 2]]_2$ pure disjoint $(3, 2)$-qLRC. -/
def fourQubitCodeTensorProjector : Matrix (BlockCfg 2 4 2) (BlockCfg 2 4 2) ℂ :=
  piKronecker (fun _ : Fin 2 ↦ fourQubitCodeProjector)

/-- Definitional expansion of `fourQubitCodeTensorProjector`. -/
theorem fourQubitCodeTensorProjector_def :
    fourQubitCodeTensorProjector = piKronecker (fun _ : Fin 2 ↦ fourQubitCodeProjector) := by rfl

/-- Entrywise evaluation of `fourQubitCodeTensorProjector`. -/
@[simp]
theorem fourQubitCodeTensorProjector_apply (σ τ : BlockCfg 2 4 2) :
    fourQubitCodeTensorProjector σ τ =
      ∏ ℓ : Fin 2, fourQubitCodeProjector (σ ℓ) (τ ℓ) := by
  rw [fourQubitCodeTensorProjector_def, piKronecker_apply]

/-! ### 2. Private arithmetic helpers on `ZMod 2` and `Fin 4 → ZMod 2` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fourQubitAllOnes_add_self (x : Fin 4 → ZMod 2) :
    x + fourQubitAllOnes + fourQubitAllOnes = x := by
  funext j
  simp only [Pi.add_apply, fourQubitAllOnes_apply, add_assoc]
  rw [zmod2_add_self, add_zero]

private lemma sum_fourQubitAllOnes : (∑ j : Fin 4, fourQubitAllOnes j) = 0 := by
  decide

private lemma sum_add_fourQubitAllOnes (x : Fin 4 → ZMod 2) :
    (∑ j : Fin 4, (x + fourQubitAllOnes) j) = ∑ j : Fin 4, x j := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_fourQubitAllOnes, add_zero]

private lemma ne_add_fourQubitAllOnes (x : Fin 4 → ZMod 2) : x ≠ x + fourQubitAllOnes := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.add_apply, fourQubitAllOnes_apply] at h0
  have := congrArg (fun t ↦ x 0 + t) h0
  simp [← add_assoc, zmod2_add_self] at this

private lemma fourQubitCodeProjector_cond_symm {x y : Fin 4 → ZMod 2}
    (h : (∑ j : Fin 4, x j) = 0 ∧ (y = x ∨ y = x + fourQubitAllOnes)) :
    (∑ j : Fin 4, y j) = 0 ∧ (x = y ∨ x = y + fourQubitAllOnes) := by
  rcases h with ⟨hx, rfl | rfl⟩
  · exact ⟨hx, Or.inl rfl⟩
  · exact ⟨by rw [sum_add_fourQubitAllOnes, hx], Or.inr (fourQubitAllOnes_add_self x).symm⟩

private lemma fourQubitCodeProjector_symm (x y : Fin 4 → ZMod 2) :
    fourQubitCodeProjector x y = fourQubitCodeProjector y x := by
  rw [fourQubitCodeProjector_apply, fourQubitCodeProjector_apply]
  by_cases h : (∑ j : Fin 4, x j) = 0 ∧ (y = x ∨ y = x + fourQubitAllOnes)
  · simp [h, fourQubitCodeProjector_cond_symm h]
  · have h' : ¬ ((∑ j : Fin 4, y j) = 0 ∧ (x = y ∨ x = y + fourQubitAllOnes)) :=
      fun hy ↦ h (fourQubitCodeProjector_cond_symm hy)
    simp [h, h']

private lemma fourQubitCodeProjector_add_allOnes_left (x y : Fin 4 → ZMod 2) :
    fourQubitCodeProjector (x + fourQubitAllOnes) y = fourQubitCodeProjector x y := by
  simp only [fourQubitCodeProjector_apply, sum_add_fourQubitAllOnes, fourQubitAllOnes_add_self,
    or_comm]

private lemma sum_fourQubitCodeProjector_mul {a : Fin 4 → ZMod 2}
    (ha : (∑ j : Fin 4, a j) = 0) (f : (Fin 4 → ZMod 2) → ℂ) :
    ∑ x : Fin 4 → ZMod 2, fourQubitCodeProjector a x * f x =
      (2 : ℂ)⁻¹ * (f a + f (a + fourQubitAllOnes)) := by
  have hsupp : ∑ x : Fin 4 → ZMod 2, fourQubitCodeProjector a x * f x =
      ∑ x ∈ ({a, a + fourQubitAllOnes} : Finset (Fin 4 → ZMod 2)),
        fourQubitCodeProjector a x * f x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp [fourQubitCodeProjector_apply, hx.1, hx.2]
  rw [hsupp, Finset.sum_pair (ne_add_fourQubitAllOnes a)]
  simp only [fourQubitCodeProjector_apply, ha, true_or, or_true, and_self, ↓reduceIte]
  ring

private lemma rootOfUnity_zmod2_one : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I := by push_cast; ring
  rw [harg]
  exact Complex.exp_pi_mul_I

private lemma rootOfUnity_zmod2_add_one (a : ZMod 2) :
    WeylHeisenberg.rootOfUnity a + WeylHeisenberg.rootOfUnity (a + 1) = 0 := by
  rw [WeylHeisenberg.rootOfUnity_add, rootOfUnity_zmod2_one]
  ring

private lemma card_evenParity_fourQubit :
    (univ.filter fun x : Fin 4 → ZMod 2 ↦ (∑ j : Fin 4, x j) = 0).card = 8 := by
  have hbij :
      (univ.filter fun x : Fin 4 → ZMod 2 ↦ (∑ j : Fin 4, x j) = 0).card =
        (univ : Finset (Fin 3 → ZMod 2)).card := by
    refine Finset.card_bij (fun x _ (i : Fin 3) ↦ x i.succ) (fun _ _ ↦ mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      rw [Fin.sum_univ_succ] at hx₁ hx₂
      funext j
      refine Fin.cases ?_ (fun i ↦ congrFun heq i) j
      have h1 : x₁ 0 = ∑ i : Fin 3, x₁ i.succ := by
        have := congrArg (fun t ↦ x₁ 0 + t) hx₁
        simpa [← add_assoc, zmod2_add_self] using this.symm
      have h2 : x₂ 0 = ∑ i : Fin 3, x₂ i.succ := by
        have := congrArg (fun t ↦ x₂ 0 + t) hx₂
        simpa [← add_assoc, zmod2_add_self] using this.symm
      rw [h1, h2]
      exact Finset.sum_congr rfl fun i _ ↦ congrFun heq i
    · intro y _
      refine ⟨Fin.cons (∑ i : Fin 3, y i) y, ?_, funext fun i ↦ by simp⟩
      simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact zmod2_add_self _
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

private lemma piKronecker_eq_zero_of_exists_zero {ι : Type*} [Fintype ι]
    {α : ι → Type*} (M : ∀ i, Matrix (α i) (α i) ℂ) {i₀ : ι} (hi₀ : M i₀ = 0) :
    piKronecker M = 0 := by
  ext σ τ
  rw [piKronecker_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])

/-! ### 3. Single-block $[[4,2,2]]_2$ code properties -/

/-- The matrix `fourQubitCodeProjector` is an orthogonal projector onto a 4-dimensional code
space (Hermitian, idempotent, and of trace $4$). -/
theorem isCodeProjector_fourQubitCodeProjector :
    IsCodeProjector fourQubitCodeProjector 4 := by
  rw [isCodeProjector_def]
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    rw [conjTranspose_apply, fourQubitCodeProjector_symm y x, fourQubitCodeProjector_apply]
    split_ifs <;> simp
  · ext x z
    rw [Matrix.mul_apply]
    by_cases hx : (∑ j : Fin 4, x j) = 0
    · rw [sum_fourQubitCodeProjector_mul hx, fourQubitCodeProjector_add_allOnes_left,
        fourQubitCodeProjector_apply]
      by_cases hxz : z = x ∨ z = x + fourQubitAllOnes
      · simp [hx, hxz]; norm_num
      · simp [hx, hxz]
    · rw [fourQubitCodeProjector_apply]
      simp only [hx, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [fourQubitCodeProjector_apply, hx]
  · simp only [trace, diag_apply, fourQubitCodeProjector_apply, true_or, and_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_evenParity_fourQubit]
    norm_num

private lemma fourQubitCodeProjector_isHermitian : fourQubitCodeProjector.IsHermitian :=
  ((isCodeProjector_def _ _).mp isCodeProjector_fourQubitCodeProjector).1

private lemma fourQubitCodeProjector_mul_self :
    fourQubitCodeProjector * fourQubitCodeProjector = fourQubitCodeProjector :=
  ((isCodeProjector_def _ _).mp isCodeProjector_fourQubitCodeProjector).2.1

private lemma fourQubitCodeProjector_trace : fourQubitCodeProjector.trace = 4 :=
  ((isCodeProjector_def _ _).mp isCodeProjector_fourQubitCodeProjector).2.2

/-- Every weight-1 single-block Weyl–Heisenberg operator on 4 qubits is annihilated by
`fourQubitCodeProjector`: $P_1 E_u P_1 = 0$. -/
theorem fourQubitCodeProjector_mul_blockBasisOp_mul_eq_zero
    (u : Fin 4 → ZMod 2 × ZMod 2) (hu : blockOpWeight u = 1) :
    fourQubitCodeProjector * blockBasisOp u * fourQubitCodeProjector = 0 := by
  rw [blockOpWeight_def] at hu
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hu
  have hu_ne : u j₀ ≠ 0 :=
    (mem_blockOpSupport_iff u j₀).mp (by rw [hj₀]; exact mem_singleton_self _)
  have hu_zero : ∀ j : Fin 4, j ≠ j₀ → u j = 0 := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ blockOpSupport u := (mem_blockOpSupport_iff u j).mpr hne
    rw [hj₀, mem_singleton] at hmem
    exact hj hmem
  rcases zmod2_eq_zero_or_one (u j₀).1 with h1 | h1
  · have h2 : (u j₀).2 = 1 :=
      (zmod2_eq_zero_or_one (u j₀).2).resolve_left fun h2 ↦ hu_ne (Prod.ext h1 h2)
    have hdiag : ∀ x y : Fin 4 → ZMod 2,
        blockBasisOp u x y = if x = y then WeylHeisenberg.rootOfUnity (x j₀) else 0 := by
      intro x y
      rw [blockBasisOp_def, piKronecker_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        rw [Fintype.prod_eq_single j₀]
        · rw [quditBasisOp_def, weylHeisenberg_apply, h1, h2]; simp
        · intro j hj; rw [hu_zero j hj, quditBasisOp_zero, Matrix.one_apply_eq]
      · simp only [hxy, ↓reduceIte]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
        refine Finset.prod_eq_zero (mem_univ j) ?_
        by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [quditBasisOp_def, weylHeisenberg_apply, h1, add_zero]; simp [hj]
        · rw [hu_zero j hjj₀, quditBasisOp_zero, Matrix.one_apply_ne hj]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hinner : ∀ x : Fin 4 → ZMod 2,
        (fourQubitCodeProjector * blockBasisOp u) a x =
          fourQubitCodeProjector a x * WeylHeisenberg.rootOfUnity (x j₀) := fun x ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [hdiag]
      · intro y _ hyx; simp [hdiag, hyx]
      · intro h; exact (h (mem_univ x)).elim
    simp_rw [hinner, mul_assoc]
    by_cases ha : (∑ j : Fin 4, a j) = 0
    · rw [sum_fourQubitCodeProjector_mul ha, fourQubitCodeProjector_add_allOnes_left]
      have hsum0 :
          WeylHeisenberg.rootOfUnity (a j₀) +
            WeylHeisenberg.rootOfUnity ((a + fourQubitAllOnes) j₀) = 0 := by
        simpa [Pi.add_apply, fourQubitAllOnes_apply] using rootOfUnity_zmod2_add_one (a j₀)
      calc (2 : ℂ)⁻¹ *
            (WeylHeisenberg.rootOfUnity (a j₀) * fourQubitCodeProjector a b +
              WeylHeisenberg.rootOfUnity ((a + fourQubitAllOnes) j₀) *
                fourQubitCodeProjector a b)
          = (2 : ℂ)⁻¹ * fourQubitCodeProjector a b *
              (WeylHeisenberg.rootOfUnity (a j₀) +
                WeylHeisenberg.rootOfUnity ((a + fourQubitAllOnes) j₀)) := by ring
        _ = 0 := by rw [hsum0, mul_zero]
    · exact Finset.sum_eq_zero fun x _ ↦ by simp [fourQubitCodeProjector_apply, ha]
  · have hflip : ∀ x y : Fin 4 → ZMod 2,
        (∑ j : Fin 4, x j) = 0 → (∑ j : Fin 4, y j) = 0 → blockBasisOp u x y = 0 := by
      intro x y hx hy
      rw [blockBasisOp_def, piKronecker_apply]
      by_contra hne
      have hfac : ∀ j : Fin 4, quditBasisOp (u j) (x j) (y j) ≠ 0 := fun j hj ↦
        hne (Finset.prod_eq_zero (mem_univ j) hj)
      have hcoord : ∀ j : Fin 4, j ≠ j₀ → x j = y j := fun j hj ↦ by
        have hfj := hfac j
        rw [hu_zero j hj, quditBasisOp_zero, Matrix.one_apply] at hfj
        by_contra hne'; exact hfj (by simp [hne'])
      have hcoord0 : x j₀ = y j₀ + 1 := by
        have hfj := hfac j₀
        rw [quditBasisOp_def, weylHeisenberg_apply, h1] at hfj
        by_contra hne'; exact hfj (by simp [hne'])
      have hsumx : ∑ j : Fin 4, x j = x j₀ + ∑ j ∈ univ.erase j₀, x j :=
        (Finset.add_sum_erase univ x (mem_univ j₀)).symm
      have hsumy : ∑ j : Fin 4, y j = y j₀ + ∑ j ∈ univ.erase j₀, y j :=
        (Finset.add_sum_erase univ y (mem_univ j₀)).symm
      have herase : ∑ j ∈ univ.erase j₀, x j = ∑ j ∈ univ.erase j₀, y j :=
        Finset.sum_congr rfl fun j hj ↦ hcoord j (Finset.ne_of_mem_erase hj)
      rw [hsumx, hcoord0, herase] at hx
      have hzero : (0 : ZMod 2) = 1 := by
        have : (∑ j : Fin 4, y j) + 1 = 0 := by
          rw [hsumy]
          calc y j₀ + ∑ j ∈ univ.erase j₀, y j + 1
              = y j₀ + 1 + ∑ j ∈ univ.erase j₀, y j := by ring
            _ = 0 := hx
        rw [hy, zero_add] at this
        exact this.symm
      exact absurd hzero (by decide)
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : (∑ j : Fin 4, x j) = 0
    · have hinner : (fourQubitCodeProjector * blockBasisOp u) a x = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : (∑ j : Fin 4, y j) = 0
        · rw [hflip y x hy hx, mul_zero]
        · have hPay : fourQubitCodeProjector a y = 0 := by
            rw [fourQubitCodeProjector_apply]
            split_ifs with hcond
            · exfalso; exact hy (fourQubitCodeProjector_cond_symm hcond).1
            · rfl
          rw [hPay, zero_mul]
      rw [hinner, zero_mul]
    · simp [fourQubitCodeProjector_apply, hx]

/-- The weight of `weightTwoLogicalOp` is $2$. -/
theorem blockOpWeight_weightTwoLogicalOp : blockOpWeight weightTwoLogicalOp = 2 := by
  rw [blockOpWeight_def]
  have hsupp : blockOpSupport weightTwoLogicalOp = {0, 1} := by
    ext j
    rw [mem_blockOpSupport_iff]
    fin_cases j <;> simp [weightTwoLogicalOp_apply]
  rw [hsupp]
  decide

/-- The weight-2 logical operator $X_0 X_1$ is not detectable on `fourQubitCodeProjector`. -/
theorem not_isDetectable_fourQubitCodeProjector_weightTwo :
    ¬ IsDetectable fourQubitCodeProjector (blockBasisOp weightTwoLogicalOp) := by
  rw [isDetectable_def]
  rintro ⟨c, hc⟩
  let x₁ : Fin 4 → ZMod 2 := fun j ↦ if j = 0 ∨ j = 1 then 1 else 0
  have hE : ∀ x y : Fin 4 → ZMod 2,
      blockBasisOp weightTwoLogicalOp x y = if x = y + x₁ then 1 else 0 := by
    intro x y
    rw [blockBasisOp_def, piKronecker_apply]
    by_cases hxy : x = y + x₁
    · subst hxy
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [quditBasisOp_def, weightTwoLogicalOp_apply, weylHeisenberg_apply]
      by_cases hj : j = 0 ∨ j = 1 <;> simp [hj, x₁]
    · simp only [hxy, ↓reduceIte]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      refine Finset.prod_eq_zero (mem_univ j) ?_
      rw [quditBasisOp_def, weightTwoLogicalOp_apply, weylHeisenberg_apply]
      by_cases hj01 : j = 0 ∨ j = 1
      · simp only [hj01, ↓reduceIte]
        have hne : x j ≠ y j + 1 := by simpa [Pi.add_apply, x₁, hj01] using hj
        simp [hne]
      · simp only [hj01, ↓reduceIte]
        have hne : x j ≠ y j := by simpa [Pi.add_apply, x₁, hj01] using hj
        simp [hne]
  have hPEP_zero : ∀ a : Fin 4 → ZMod 2,
      (fourQubitCodeProjector * blockBasisOp weightTwoLogicalOp * fourQubitCodeProjector) a 0 =
        (2 : ℂ)⁻¹ *
          (fourQubitCodeProjector a x₁ + fourQubitCodeProjector a (fourQubitAllOnes + x₁)) := by
    intro a
    have hinner : ∀ x : Fin 4 → ZMod 2,
        (fourQubitCodeProjector * blockBasisOp weightTwoLogicalOp) a x =
          fourQubitCodeProjector a (x + x₁) := fun x ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (x + x₁)]
      · simp [hE]
      · intro y _ hy; simp [hE, hy]
      · intro h; exact (h (mem_univ _)).elim
    have hsymm : ∀ x : Fin 4 → ZMod 2,
        fourQubitCodeProjector x 0 = fourQubitCodeProjector 0 x := fun x ↦ by
      have hH := congrFun (congrFun fourQubitCodeProjector_isHermitian.eq 0) x
      simpa [conjTranspose_apply, fourQubitCodeProjector_apply, apply_ite] using hH
    rw [Matrix.mul_apply]
    simp_rw [hinner, hsymm, mul_comm (fourQubitCodeProjector a _)]
    rw [sum_fourQubitCodeProjector_mul (by simp : (∑ j : Fin 4, (0 : Fin 4 → ZMod 2) j) = 0)]
    simp only [zero_add]
  have hP00 : fourQubitCodeProjector 0 0 = (2 : ℂ)⁻¹ := by simp [fourQubitCodeProjector_apply]
  have hx1_ne0 : x₁ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [x₁] at this
  have hx1_ne1 : x₁ ≠ fourQubitAllOnes := fun h ↦ by have := congrFun h 2; simp [x₁] at this
  have h1x1_ne0 : fourQubitAllOnes + x₁ ≠ 0 := fun h ↦ by have := congrFun h 2; simp [x₁] at this
  have h1x1_ne1 : fourQubitAllOnes + x₁ ≠ fourQubitAllOnes := fun h ↦ by
    have := congrFun h 0
    simp [x₁] at this
  have hc0 : c = 0 := by
    have h00 := congrFun (congrFun hc 0) 0
    rw [hPEP_zero, Matrix.smul_apply, smul_eq_mul, hP00] at h00
    have ha1 : fourQubitCodeProjector 0 x₁ = 0 := by
      simp [fourQubitCodeProjector_apply, hx1_ne0, hx1_ne1]
    have ha2 : fourQubitCodeProjector 0 (fourQubitAllOnes + x₁) = 0 := by
      simp [fourQubitCodeProjector_apply, h1x1_ne0, h1x1_ne1]
    rw [ha1, ha2] at h00
    simp only [add_zero, mul_zero] at h00
    have h2ne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h00.symm).resolve_right h2ne
  have hsum_x1 : (∑ j : Fin 4, x₁ j) = 0 := by decide
  have h10 := congrFun (congrFun hc x₁) 0
  rw [hc0, zero_smul, Matrix.zero_apply, hPEP_zero] at h10
  have hb1 : fourQubitCodeProjector x₁ x₁ = (2 : ℂ)⁻¹ := by
    simp [fourQubitCodeProjector_apply, hsum_x1]
  have hb2 : fourQubitCodeProjector x₁ (fourQubitAllOnes + x₁) = (2 : ℂ)⁻¹ := by
    rw [add_comm fourQubitAllOnes x₁]
    simp [fourQubitCodeProjector_apply, hsum_x1]
  rw [hb1, hb2] at h10
  norm_num at h10

/-! ### 4. Two-block $[[4,2,2]]_2^{\otimes 2}$ tensor-product witness properties -/

/-- The tensor product `fourQubitCodeTensorProjector` is a 16-dimensional code projector on
`BlockCfg 2 4 2`. -/
theorem isCodeProjector_fourQubitCodeTensorProjector :
    IsCodeProjector fourQubitCodeTensorProjector 16 := by
  rw [isCodeProjector_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [fourQubitCodeTensorProjector_def]
    exact IsHermitian.piKronecker fun _ ↦ fourQubitCodeProjector_isHermitian
  · rw [fourQubitCodeTensorProjector_def, piKronecker_mul]
    congr 1; funext _; exact fourQubitCodeProjector_mul_self
  · rw [fourQubitCodeTensorProjector_def, trace_piKronecker]
    simp only [fourQubitCodeProjector_trace, Finset.prod_const, card_univ, Fintype.card_fin]
    norm_num

private lemma fourQubitCodeTensorProjector_isHermitian :
    fourQubitCodeTensorProjector.IsHermitian :=
  ((isCodeProjector_def _ _).mp isCodeProjector_fourQubitCodeTensorProjector).1

private lemma fourQubitCodeTensorProjector_mul_self :
    fourQubitCodeTensorProjector * fourQubitCodeTensorProjector = fourQubitCodeTensorProjector :=
  ((isCodeProjector_def _ _).mp isCodeProjector_fourQubitCodeTensorProjector).2.1

/-- Each local block projector $P_\ell$ of `fourQubitCodeTensorProjector` equals the single-block
$[[4,2,2]]_2$ projector `fourQubitCodeProjector`. -/
theorem localProjector_fourQubitCodeTensorProjector (ℓ : Fin 2) :
    localProjector isCodeProjector_fourQubitCodeTensorProjector.posSemidef ℓ =
      fourQubitCodeProjector := by
  set hP := isCodeProjector_fourQubitCodeTensorProjector.posSemidef
  set Pℓ := localProjector hP ℓ
  set P₁ := fourQubitCodeProjector
  have hmarg : marginal ℓ fourQubitCodeTensorProjector = (4 : ℂ) • P₁ := by
    rw [fourQubitCodeTensorProjector_def, marginal_piKronecker]
    have hcard : Fintype.card {j : Fin 2 // j ≠ ℓ} = 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    simp [P₁, fourQubitCodeProjector_trace, hcard]
  have hL : Pℓ * P₁ = P₁ := by
    have hmul := localProjector_mul_marginal hP ℓ
    rw [hmarg, Matrix.mul_smul] at hmul
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hscaled := congrArg (fun M ↦ (4 : ℂ)⁻¹ • M) hmul
    simpa [smul_smul, inv_mul_cancel₀ h4] using hscaled
  have hR : P₁ * Pℓ = P₁ := by
    have hconj := congrArg conjTranspose hL
    rw [conjTranspose_mul, fourQubitCodeProjector_isHermitian.eq,
      (isHermitian_localProjector hP ℓ).eq] at hconj
    exact hconj
  obtain ⟨M, hM⟩ := exists_marginal_mul_eq_localProjector hP ℓ
  rw [hmarg, Matrix.smul_mul] at hM
  change (4 : ℂ) • (P₁ * M) = Pℓ at hM
  have habsorb : P₁ * Pℓ = Pℓ := by
    calc P₁ * Pℓ
        = P₁ * ((4 : ℂ) • (P₁ * M)) := by rw [← hM]
      _ = (4 : ℂ) • ((P₁ * P₁) * M) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (4 : ℂ) • (P₁ * M) := by rw [fourQubitCodeProjector_mul_self]
      _ = Pℓ := hM
  exact habsorb.symm.trans hR

/-- Every recovery block of `fourQubitCodeTensorProjector` has local minimum distance at least
$\delta = 2$. -/
theorem hasLocalDistanceAtLeast_fourQubitCodeTensorProjector :
    HasLocalDistanceAtLeast isCodeProjector_fourQubitCodeTensorProjector.posSemidef 2 := by
  rw [hasLocalDistanceAtLeast_def]
  intro ℓ
  rw [hasLocalBlockDistanceAtLeast_def]
  intro uℓ huℓ
  rw [localProjector_fourQubitCodeTensorProjector, isDetectable_def]
  rcases (by omega : blockOpWeight uℓ = 0 ∨ blockOpWeight uℓ = 1) with h0 | h1
  · refine ⟨1, ?_⟩
    rw [(blockOpWeight_eq_zero_iff uℓ).mp h0, blockBasisOp_zero, Matrix.mul_one,
      fourQubitCodeProjector_mul_self, one_smul]
  · refine ⟨0, ?_⟩
    rw [fourQubitCodeProjector_mul_blockBasisOp_mul_eq_zero uℓ h1, zero_smul]

/-- The flattened $[[4,2,2]]_2^{\otimes 2}$ code is a disjoint $(r = 3, \delta = 2)$-qLRC with
respect to `uniformBlockRecoverySet 2 4`. -/
theorem isDisjointQuantumLRC_fourQubitCodeTensorProjector :
    IsDisjointQuantumLRC 3 2 (flattenProjector fourQubitCodeTensorProjector)
      (uniformBlockRecoverySet 2 4) :=
  (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
    fourQubitCodeTensorProjector_isHermitian
    fourQubitCodeTensorProjector_mul_self
    isCodeProjector_fourQubitCodeTensorProjector.posSemidef
    (by norm_num) (by norm_num)).mpr
    hasLocalDistanceAtLeast_fourQubitCodeTensorProjector

/-- If any block of a Weyl–Heisenberg operator `u` has weight $1$, then
`fourQubitCodeTensorProjector * errorBasisOp u * fourQubitCodeTensorProjector = 0`. -/
private lemma fourQubitCodeTensorProjector_mul_errorBasisOp_mul_eq_zero
    (u : Fin 2 → Fin 4 → ZMod 2 × ZMod 2) {ℓ₀ : Fin 2} (hℓ₀ : blockOpWeight (u ℓ₀) = 1) :
    fourQubitCodeTensorProjector * errorBasisOp u * fourQubitCodeTensorProjector = 0 := by
  rw [fourQubitCodeTensorProjector_def, errorBasisOp_def, piKronecker_mul, piKronecker_mul]
  exact piKronecker_eq_zero_of_exists_zero
    (fun ℓ ↦ fourQubitCodeProjector * blockBasisOp (u ℓ) * fourQubitCodeProjector)
    (fourQubitCodeProjector_mul_blockBasisOp_mul_eq_zero (u ℓ₀) hℓ₀)

/-- The code `fourQubitCodeTensorProjector` has global minimum distance at least $d = 2$. -/
theorem hasGlobalDistanceAtLeast_fourQubitCodeTensorProjector :
    HasGlobalDistanceAtLeast fourQubitCodeTensorProjector 2 := by
  rw [hasGlobalDistanceAtLeast_def]
  intro u hu
  rw [errorTotalWeight_def, Fin.sum_univ_two] at hu
  rw [isDetectable_def]
  by_cases h0 : blockOpWeight (u 0) = 0 ∧ blockOpWeight (u 1) = 0
  · have hu0 : u = 0 := funext fun ℓ ↦ by
      fin_cases ℓ
      · exact (blockOpWeight_eq_zero_iff (u 0)).mp h0.1
      · exact (blockOpWeight_eq_zero_iff (u 1)).mp h0.2
    refine ⟨1, ?_⟩
    rw [hu0, errorBasisOp_zero, Matrix.mul_one, fourQubitCodeTensorProjector_mul_self, one_smul]
  · have hex : ∃ ℓ₀ : Fin 2, blockOpWeight (u ℓ₀) = 1 :=
      if hw0 : blockOpWeight (u 0) = 1 then ⟨0, hw0⟩ else ⟨1, by omega⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    refine ⟨0, ?_⟩
    rw [fourQubitCodeTensorProjector_mul_errorBasisOp_mul_eq_zero u hℓ₀, zero_smul]

/-- The global minimum distance of `fourQubitCodeTensorProjector` is strictly less than $3$
(so its exact global distance is $d = 2$). -/
theorem not_hasGlobalDistanceAtLeast_three_fourQubitCodeTensorProjector :
    ¬ HasGlobalDistanceAtLeast fourQubitCodeTensorProjector 3 := by
  rw [hasGlobalDistanceAtLeast_def]
  intro hglob
  let u : Fin 2 → Fin 4 → ZMod 2 × ZMod 2 := fun ℓ ↦ if ℓ = 0 then weightTwoLogicalOp else 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hwt : errorTotalWeight u < 3 := by
    rw [errorTotalWeight_def, Fin.sum_univ_two]
    have hw0 : blockOpWeight (0 : Fin 4 → ZMod 2 × ZMod 2) = 0 :=
      (blockOpWeight_eq_zero_iff 0).mpr rfl
    simp [u, h10, blockOpWeight_weightTwoLogicalOp, hw0]
  obtain ⟨c, hc⟩ := (isDetectable_def _ _).mp (hglob u hwt)
  apply not_isDetectable_fourQubitCodeProjector_weightTwo
  rw [isDetectable_def]
  refine ⟨c, ?_⟩
  ext a b
  let σ : BlockCfg 2 4 2 := fun ℓ ↦ if ℓ = 0 then a else 0
  let τ : BlockCfg 2 4 2 := fun ℓ ↦ if ℓ = 0 then b else 0
  have hfactor :
      fourQubitCodeTensorProjector * errorBasisOp u * fourQubitCodeTensorProjector =
        piKronecker
          (fun ℓ ↦ fourQubitCodeProjector * blockBasisOp (u ℓ) * fourQubitCodeProjector) := by
    rw [fourQubitCodeTensorProjector_def, errorBasisOp_def, piKronecker_mul, piKronecker_mul]
  have hentry := congrFun (congrFun hc σ) τ
  rw [hfactor, piKronecker_apply, Matrix.smul_apply, smul_eq_mul,
    fourQubitCodeTensorProjector_apply, Fin.prod_univ_two, Fin.prod_univ_two] at hentry
  simp only [σ, τ, u, ↓reduceIte, h10, blockBasisOp_zero, Matrix.mul_one,
    fourQubitCodeProjector_mul_self] at hentry
  have hP00 : fourQubitCodeProjector 0 0 = (2 : ℂ)⁻¹ := by simp [fourQubitCodeProjector_apply]
  rw [hP00] at hentry
  have h2ne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  have hmul :
      (fourQubitCodeProjector * blockBasisOp weightTwoLogicalOp * fourQubitCodeProjector) a b *
          (2 : ℂ)⁻¹ =
        (c * fourQubitCodeProjector a b) * (2 : ℂ)⁻¹ := by
    simpa [mul_assoc] using hentry
  simpa [Matrix.smul_apply, smul_eq_mul] using mul_right_cancel₀ h2ne hmul

/-- If $P^2 = P$ and $P E_{\boldsymbol{u}} P = 0$ for every basis operator of block weight
profile $\boldsymbol{i}$, then $A_{\boldsymbol{i}}^{\mathrm{SL}}(P) = 0$. -/
private theorem slWeightEnumeratorA_eq_zero_of_forall_mul_eq_zero {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hPidem : P * P = P)
    {i : Fin s → Fin (N + 1)}
    (hzero : ∀ u : Fin s → Fin N → ZMod q × ZMod q,
      errorBlockWeight u = i → P * errorBasisOp u * P = 0) :
    slWeightEnumeratorA P i = 0 := by
  rw [slWeightEnumeratorA_def, slWeightEnumeratorComplexA_def, Finset.sum_eq_zero, Complex.zero_re]
  intro u hu
  rw [Finset.mem_filter] at hu
  have htr0 : (errorBasisOp u * P).trace = 0 := by
    calc (errorBasisOp u * P).trace
        = (errorBasisOp u * (P * P)).trace := by rw [hPidem]
      _ = ((errorBasisOp u * P) * P).trace := by rw [Matrix.mul_assoc]
      _ = (P * (errorBasisOp u * P)).trace := Matrix.trace_mul_comm _ _
      _ = (P * errorBasisOp u * P).trace := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hzero u hu.2, trace_zero]
  rw [htr0, zero_mul]

/-- Purity of the $[[4,2,2]]_2^{\otimes 2}$ witness on all nonzero correctable patterns in
$\mathcal{T}_{2,2} \setminus \{\mathbf{0}\}$:
$A_{\boldsymbol{i}}^{\mathrm{SL}} = 0$ for every $\boldsymbol{i} \in \mathcal{T}_{2,2}
\setminus \{\mathbf{0}\}$. -/
theorem slWeightEnumeratorA_fourQubitCodeTensorProjector_eq_zero
    {i : Fin 2 → Fin 5} (hi : i ∈ correctablePatterns 2 4 2 2) (hne : i ≠ 0) :
    slWeightEnumeratorA fourQubitCodeTensorProjector i = 0 := by
  have hsum : ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 2 ≤ (i j).val), (i j).val ≤ 1 :=
    (mem_correctablePatterns_iff (by norm_num : 1 ≤ 2) i).mp hi
  have hle1 : ∀ ℓ : Fin 2, (i ℓ).val ≤ 1 := fun ℓ ↦ by
    by_contra hgt
    have hge : 2 ≤ (i ℓ).val := Nat.le_of_not_lt (by omega)
    have hmem : ℓ ∈ univ.filter (fun j : Fin 2 ↦ 2 ≤ (i j).val) :=
      mem_filter.mpr ⟨mem_univ ℓ, hge⟩
    have hle : (i ℓ).val ≤ ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 2 ≤ (i j).val), (i j).val :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ (i j).val) (fun _ _ ↦ Nat.zero_le _) hmem
    exact absurd (hge.trans (hle.trans hsum)) (by decide)
  obtain ⟨ℓ₀, hℓ₀ne⟩ := Function.ne_iff.mp hne
  have hℓ₀ : (i ℓ₀).val = 1 := by
    have hval_ne : (i ℓ₀).val ≠ 0 := fun h0 ↦ hℓ₀ne (Fin.ext h0)
    have hval_le := hle1 ℓ₀
    omega
  refine slWeightEnumeratorA_eq_zero_of_forall_mul_eq_zero
    fourQubitCodeTensorProjector_mul_self fun u hui ↦ ?_
  have hwt1 : blockOpWeight (u ℓ₀) = 1 := by
    have h1 : (errorBlockWeight u ℓ₀).val = (i ℓ₀).val :=
      congrArg (fun f : Fin 2 → Fin 5 ↦ (f ℓ₀).val) hui
    rw [errorBlockWeight_coe, hℓ₀] at h1
    exact h1
  exact fourQubitCodeTensorProjector_mul_errorBasisOp_mul_eq_zero u hwt1

/-- The correctable pattern set $\mathcal{T}_{2,2}$ for $(s = 2, N = 4, d = 2, \delta = 2)$
contains nonzero elements (witnessed by $\boldsymbol{i} = (1, 1)$). -/
theorem exists_nonzero_mem_correctablePatterns_two_four :
    ∃ i ∈ correctablePatterns 2 4 2 2, i ≠ 0 := by
  refine ⟨fun _ : Fin 2 ↦ (1 : Fin 5), ?_, ?_⟩
  · exact (mem_correctablePatterns_def _).mpr ⟨∅, by simp, fun _ _ ↦ by decide⟩
  · intro h
    exact absurd (congrFun h 0) (by decide)

end Papers.arxiv_2608_10922
