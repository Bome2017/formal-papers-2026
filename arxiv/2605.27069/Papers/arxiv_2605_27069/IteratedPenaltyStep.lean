module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.PenaltyWellPosed

import Papers.arxiv_2605_27069.PenaltyError
import Papers.arxiv_2605_27069.Implementation

/-!
# Error Propagation Operators and Single-Parameter Continuity for Iterated Penalty Methods

This module formalizes the primal and multiplier error propagation operators for the two-parameter
iterated penalty method on real Hilbert spaces `V` and `Q` (without finite-dimensionality), proves
their `leftAOrth`-invariance and exact operator-power error representations, and establishes the
single-parameter (`ρ = λ`) continuity estimates across all four stability regimes.

## Main declarations

- **Error propagation operators and invariance**: `primalPenalizedProj`, `primalErrorPropOp`,
  `multiplierErrorPropOp`, `inverse_DStar_mem_leftAOrth`, `primalPenalizedProj_mem_leftAOrth`,
  `primalErrorPropOp_mem_leftAOrth`, `primalErrorPropOp_pow_mem_leftAOrth`.
- **Two-parameter error propagation identities**: `iterPenaltyU_one_eq_decoupledPenalizedPrimal`,
  `sub_iterPenaltyU_succ_eq_neg_inverse_DStar`, `sub_iterPenaltyP_succ_eq_multiplierErrorPropOp`,
  `sub_iterPenaltyU_succ_succ_eq_primalErrorPropOp`, `iterPenalty_error_prop`,
  `iterPenalty_error_prop_{gen,A1,A2,A3}`.
- **Single-parameter (`ρ = λ`) operator bounds**: `norm_inverse_DStar_le_{gen,A1,A2,A3}`,
  `error_prop_continuity_{gen,A1,A2,A3}`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - `\label{lem:iter-penalty-2param-error-prop}`,
    `\label{eqn:proof:iter-penalty-2param-en-en1-id}` (Section 4, lines 1356–1462):
    `primalPenalizedProj`, `primalErrorPropOp`, `multiplierErrorPropOp`,
    `iterPenaltyU_one_eq_decoupledPenalizedPrimal`,
    `sub_iterPenaltyU_succ_eq_neg_inverse_DStar`,
    `sub_iterPenaltyP_succ_eq_multiplierErrorPropOp`,
    `sub_iterPenaltyU_succ_succ_eq_primalErrorPropOp`, `iterPenalty_error_prop`,
    `iterPenalty_error_prop_{gen,A1,A2,A3}`.
  - `\label{lem:ip-error-prop-rho-lambda-same}`, `\label{eqn:error-prop-continuity}`
    (Section 4, lines 1465–1644): `primalPenalizedProj_mem_leftAOrth`,
    `norm_inverse_DStar_le_{gen,A1,A2,A3}`, `error_prop_continuity_{gen,A1,A2,A3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_27069

/-! ### 1. Error Propagation Operators and `leftAOrth` Invariance -/

section Operators

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Primal penalized operator `(augmentedForm a D lam).inverse ∘ DStar D ∘ D : V →L[ℝ] V`
corresponding to `A_{1/λ}⁻¹ D⋆ D`. -/
def primalPenalizedProj (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) : V →L[ℝ] V :=
  (augmentedForm a D lam).inverse.comp ((DStar D).comp D)

/-- Definitional unfolding of `primalPenalizedProj`. -/
lemma primalPenalizedProj_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) :
    primalPenalizedProj a D lam = (augmentedForm a D lam).inverse.comp ((DStar D).comp D) := by
  rfl

@[simp, grind =]
lemma primalPenalizedProj_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) (v : V) :
    primalPenalizedProj a D lam v = (augmentedForm a D lam).inverse (DStar D (D v)) := by
  rfl

/-- Primal error propagation operator `I_V - rho • primalPenalizedProj a D lam` corresponding to
`I_V - ρ A_{1/λ}⁻¹ D⋆ D`. -/
def primalErrorPropOp (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - rho • primalPenalizedProj a D lam

/-- Definitional unfolding of `primalErrorPropOp`. -/
lemma primalErrorPropOp_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ) :
    primalErrorPropOp a D lam rho =
      ContinuousLinearMap.id ℝ V - rho • primalPenalizedProj a D lam := by
  rfl

@[simp, grind =]
lemma primalErrorPropOp_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ) (v : V) :
    primalErrorPropOp a D lam rho v = v - rho • primalPenalizedProj a D lam v := by
  rfl

/-- Multiplier error propagation operator `I_Q - rho • (D ∘ A_{1/λ}⁻¹ ∘ D⋆)` on `Q`. -/
def multiplierErrorPropOp (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ) : Q →L[ℝ] Q :=
  ContinuousLinearMap.id ℝ Q - rho • (D.comp ((augmentedForm a D lam).inverse.comp (DStar D)))

/-- Definitional unfolding of `multiplierErrorPropOp`. -/
lemma multiplierErrorPropOp_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ) :
    multiplierErrorPropOp a D lam rho =
      ContinuousLinearMap.id ℝ Q -
        rho • (D.comp ((augmentedForm a D lam).inverse.comp (DStar D))) := by
  rfl

@[simp, grind =]
lemma multiplierErrorPropOp_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ)
    (q : Q) :
    multiplierErrorPropOp a D lam rho q =
      q - rho • D ((augmentedForm a D lam).inverse (DStar D q)) := by
  rfl

/-- When `augmentedForm a D lam` is invertible, `(augmentedForm a D lam).inverse (DStar D q)` lies
in `leftAOrth a D` for every `q : Q`. -/
theorem inverse_DStar_mem_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hinv : (augmentedForm a D lam).IsInvertible) (q : Q) :
    (augmentedForm a D lam).inverse (DStar D q) ∈ leftAOrth a D := by
  rw [mem_leftAOrth_iff]
  intro z hz
  have happ : augmentedForm a D lam ((augmentedForm a D lam).inverse (DStar D q)) z =
      DStar D q z := by
    have heq := hinv.self_apply_inverse (DStar D q)
    exact congr($heq z)
  rw [augmentedForm_apply, DStar_apply, mem_kerD_iff.mp hz, inner_zero_right, mul_zero, add_zero,
    inner_zero_left] at happ
  exact happ

/-- When `augmentedForm a D lam` is invertible, `primalPenalizedProj a D lam` maps `V` into
`leftAOrth a D`. -/
theorem primalPenalizedProj_mem_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hinv : (augmentedForm a D lam).IsInvertible) (v : V) :
    primalPenalizedProj a D lam v ∈ leftAOrth a D :=
  inverse_DStar_mem_leftAOrth hinv (D v)

/-- `leftAOrth a D` is invariant under `primalErrorPropOp a D lam rho` whenever
`augmentedForm a D lam` is invertible. -/
theorem primalErrorPropOp_mem_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hinv : (augmentedForm a D lam).IsInvertible) (rho : ℝ) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    primalErrorPropOp a D lam rho zt ∈ leftAOrth a D :=
  Submodule.sub_mem _ hzt (Submodule.smul_mem _ rho (primalPenalizedProj_mem_leftAOrth hinv zt))

/-- `leftAOrth a D` is invariant under all powers `(primalErrorPropOp a D lam rho) ^ k` whenever
`augmentedForm a D lam` is invertible. -/
theorem primalErrorPropOp_pow_mem_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hinv : (augmentedForm a D lam).IsInvertible) (rho : ℝ) (k : ℕ) {zt : V}
    (hzt : zt ∈ leftAOrth a D) :
    ((primalErrorPropOp a D lam rho) ^ k) zt ∈ leftAOrth a D := by
  induction k with
  | zero => simpa using hzt
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact primalErrorPropOp_mem_leftAOrth hinv rho ih

end Operators

/-! ### 2. Error Propagation Representation for the Iterated Penalty Method -/

section ErrorPropagation

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- The first primal iterate `u^1` of the two-parameter iterated penalty method coincides with the
decoupled penalized primal solution `decoupledPenalizedPrimal a D lam F G` (`u_{X, 1/λ}`). -/
theorem iterPenaltyU_one_eq_decoupledPenalizedPrimal (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (lam rho : ℝ) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    iterPenaltyU a D lam rho F G 1 = decoupledPenalizedPrimal a D lam F G := by
  rw [iterPenaltyU_succ, iterPenaltyP_zero, map_zero, sub_zero, decoupledPenalizedPrimal_def]

/-- Operator representation `uX - u^{n+1} = -A_{1/λ}⁻¹ D⋆ (pX - p^n)` of the primal error at step
`n + 1` in terms of the multiplier error at step `n`. -/
theorem sub_iterPenaltyU_succ_eq_neg_inverse_DStar {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) (n : ℕ) :
    uX - iterPenaltyU a D lam rho F G (n + 1) =
      -(augmentedForm a D lam).inverse (DStar D (pX - iterPenaltyP a D lam rho F G n)) := by
  have hform : augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 1)) =
      -DStar D (pX - iterPenaltyP a D lam rho F G n) := by
    ext v
    rw [neg_apply, DStar_apply]
    exact augmentedForm_sub_iterPenaltyU_succ hinv hsol rho n v
  calc uX - iterPenaltyU a D lam rho F G (n + 1)
      = (augmentedForm a D lam).inverse
          (augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 1))) :=
        (hinv.inverse_apply_self _).symm
    _ = -(augmentedForm a D lam).inverse (DStar D (pX - iterPenaltyP a D lam rho F G n)) := by
        rw [hform, map_neg]

/-- One-step multiplier error propagation `pX - p^{n+1} = multiplierErrorPropOp (pX - p^n)`. -/
theorem sub_iterPenaltyP_succ_eq_multiplierErrorPropOp {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) (n : ℕ) :
    pX - iterPenaltyP a D lam rho F G (n + 1) =
      multiplierErrorPropOp a D lam rho (pX - iterPenaltyP a D lam rho F G n) := by
  rw [sub_iterPenaltyP_succ hsol lam rho n,
    sub_iterPenaltyU_succ_eq_neg_inverse_DStar hinv hsol rho n, map_neg, smul_neg,
    multiplierErrorPropOp_apply, ← sub_eq_add_neg]

/-- One-step primal error propagation `uX - u^{n+2} = primalErrorPropOp (uX - u^{n+1})`. -/
theorem sub_iterPenaltyU_succ_succ_eq_primalErrorPropOp {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) (n : ℕ) :
    uX - iterPenaltyU a D lam rho F G (n + 2) =
      primalErrorPropOp a D lam rho (uX - iterPenaltyU a D lam rho F G (n + 1)) := by
  have hform : augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 2)) =
      augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 1)) -
        rho • DStar D (D (uX - iterPenaltyU a D lam rho F G (n + 1))) := by
    ext v
    have h2 : augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 2)) v =
        -⟪D v, pX - iterPenaltyP a D lam rho F G (n + 1)⟫_ℝ :=
      augmentedForm_sub_iterPenaltyU_succ hinv hsol rho (n + 1) v
    have h1 := augmentedForm_sub_iterPenaltyU_succ hinv hsol rho n v
    rw [sub_iterPenaltyP_succ hsol lam rho n, inner_add_right, inner_smul_right] at h2
    rw [sub_apply, smul_apply, DStar_apply, smul_eq_mul]
    linarith
  calc uX - iterPenaltyU a D lam rho F G (n + 2)
      = (augmentedForm a D lam).inverse
          (augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 2))) :=
        (hinv.inverse_apply_self _).symm
    _ = primalErrorPropOp a D lam rho (uX - iterPenaltyU a D lam rho F G (n + 1)) := by
        rw [hform, map_sub, map_smul, hinv.inverse_apply_self, primalErrorPropOp_apply,
          primalPenalizedProj_apply]

/-- Error propagation theorem for the two-parameter iterated penalty method whenever
`augmentedForm a D lam` is invertible: for every `n ≥ 1`, `uX - u^n ∈ leftAOrth a D` and
`uX - u^n = (primalErrorPropOp a D lam rho) ^ (n - 1) (uX - u_{X, 1/λ})`, and for every `n : ℕ`,
`pX - p^n = (multiplierErrorPropOp a D lam rho) ^ n pX`. -/
theorem iterPenalty_error_prop {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) :
    (∀ {n : ℕ}, 1 ≤ n → uX - iterPenaltyU a D lam rho F G n ∈ leftAOrth a D) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        uX - iterPenaltyU a D lam rho F G n =
          ((primalErrorPropOp a D lam rho) ^ (n - 1))
            (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
        ((multiplierErrorPropOp a D lam rho) ^ n) pX) := by
  have hp : ∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
      ((multiplierErrorPropOp a D lam rho) ^ n) pX := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sub_iterPenaltyP_succ_eq_multiplierErrorPropOp hinv hsol rho n, ih, pow_succ',
        mul_apply_eq_comp]
  have hu_succ : ∀ k : ℕ, uX - iterPenaltyU a D lam rho F G (k + 1) =
      ((primalErrorPropOp a D lam rho) ^ k) (uX - decoupledPenalizedPrimal a D lam F G) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_add, iterPenaltyU_one_eq_decoupledPenalizedPrimal, pow_zero, one_apply_eq_self]
    | succ k ih =>
      rw [sub_iterPenaltyU_succ_succ_eq_primalErrorPropOp hinv hsol rho k, ih, pow_succ',
        mul_apply_eq_comp]
  refine ⟨fun {n} hn ↦ ?_, fun {n} hn ↦ ?_, hp⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact sub_iterPenaltyU_succ_mem_leftAOrth hinv hsol rho k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using hu_succ k

section CompleteV

variable [CompleteSpace V]

/-- Well-definedness and error propagation formulas for the two-parameter iterated penalty method
in the general well-posed case (`1 / eps0Gen M_a α β < lam`). -/
theorem iterPenalty_error_prop_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (rho : ℝ) :
    (augmentedForm a D lam).IsInvertible ∧
      (∀ {n : ℕ}, 1 ≤ n → uX - iterPenaltyU a D lam rho F G n ∈ leftAOrth a D) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        uX - iterPenaltyU a D lam rho F G n =
          ((primalErrorPropOp a D lam rho) ^ (n - 1))
            (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
        ((multiplierErrorPropOp a D lam rho) ^ n) pX) :=
  let hinv := isInvertible_augmentedForm_gen hMa_pos hMa hwp hlam
  ⟨hinv, iterPenalty_error_prop hinv hsol rho⟩

/-- Well-definedness and error propagation formulas for the two-parameter iterated penalty method
under assumption `(A1)` for every `0 < lam`. -/
theorem iterPenalty_error_prop_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (rho : ℝ) :
    (augmentedForm a D lam).IsInvertible ∧
      (∀ {n : ℕ}, 1 ≤ n → uX - iterPenaltyU a D lam rho F G n ∈ leftAOrth a D) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        uX - iterPenaltyU a D lam rho F G n =
          ((primalErrorPropOp a D lam rho) ^ (n - 1))
            (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
        ((multiplierErrorPropOp a D lam rho) ^ n) pX) :=
  let hinv := isInvertible_augmentedForm_A1 hMa_pos hMa hA1 hβ hlam
  ⟨hinv, iterPenalty_error_prop hinv hsol rho⟩

/-- Well-definedness and error propagation formulas for the two-parameter iterated penalty method
under assumption `(A2)` for every `0 < lam`. -/
theorem iterPenalty_error_prop_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (rho : ℝ) :
    (augmentedForm a D lam).IsInvertible ∧
      (∀ {n : ℕ}, 1 ≤ n → uX - iterPenaltyU a D lam rho F G n ∈ leftAOrth a D) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        uX - iterPenaltyU a D lam rho F G n =
          ((primalErrorPropOp a D lam rho) ^ (n - 1))
            (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
        ((multiplierErrorPropOp a D lam rho) ^ n) pX) :=
  let hinv := isInvertible_augmentedForm_A2 hMa_pos hMa hA2 hβ hlam
  ⟨hinv, iterPenalty_error_prop hinv hsol rho⟩

/-- Well-definedness and error propagation formulas for the two-parameter iterated penalty method
under assumption `(A3)` for every `0 < lam`. -/
theorem iterPenalty_error_prop_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (rho : ℝ) :
    (augmentedForm a D lam).IsInvertible ∧
      (∀ {n : ℕ}, 1 ≤ n → uX - iterPenaltyU a D lam rho F G n ∈ leftAOrth a D) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        uX - iterPenaltyU a D lam rho F G n =
          ((primalErrorPropOp a D lam rho) ^ (n - 1))
            (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n =
        ((multiplierErrorPropOp a D lam rho) ^ n) pX) :=
  let hinv := isInvertible_augmentedForm_A3 hMa_pos hMa hA3 hβ hlam
  ⟨hinv, iterPenalty_error_prop hinv hsol rho⟩

end CompleteV

end ErrorPropagation

/-! ### 3. Single-Parameter (`ρ = λ`) Continuity of Error Propagation Operators -/

section SingleParamContinuity

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private lemma exists_saddle_multiplier_of_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β) {zt : V}
    (hzt : zt ∈ leftAOrth a D) :
    ∃ p : Q, IsSaddleSolution a D 0 ((InnerProductSpace.toDual ℝ Q) (D zt)) zt p ∧
      ‖p‖ ≤ (M_a / β) * ‖zt‖ := by
  let G_zt : StrongDual ℝ Q := (InnerProductSpace.toDual ℝ Q) (D zt)
  obtain ⟨⟨u0, p⟩, hsol0, -⟩ := existsUnique_saddleSolution hwp 0 G_zt
  dsimp only at hsol0
  obtain ⟨⟨z0, zt0⟩, hu0, -⟩ := existsUnique_decomp_leftAOrth hwp u0
  dsimp only at hu0
  have hsol_pair := (isSaddleSolution_def a D 0 G_zt u0 p).mp hsol0
  have hz0_ker : z0 ∈ (aOnKer a D).ker := by
    rw [LinearMap.mem_ker]; ext w
    have hw := hsol_pair.1 w.1
    rw [mem_kerD_iff.mp w.2, inner_zero_left, add_zero, zero_apply, hu0, map_add, add_apply,
      (mem_leftAOrth_iff.mp zt0.2) w.1 w.2, add_zero] at hw
    change aOnKer a D z0 w = 0
    rw [aOnKer_apply]
    exact hw
  have hz0_eq : z0.1 = 0 :=
    congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hwp.aOnKer_infSup.ker_eq_bot z0 hz0_ker)
  have hu0_mem : u0 ∈ leftAOrth a D := by
    rw [hu0, hz0_eq, zero_add]; exact zt0.2
  have hDu0_eq : D u0 = D zt := by
    apply (InnerProductSpace.toDual ℝ Q).injective
    ext q
    exact (InnerProductSpace.toDual_apply_apply).trans
      ((hsol_pair.2 q).trans (InnerProductSpace.toDual_apply_apply).symm)
  have hDu0 : D (u0 - zt) = 0 := by rw [map_sub, hDu0_eq, sub_self]
  have hu0_eq : u0 = zt := sub_eq_zero.mp <|
    (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) (u0 - zt)
      ⟨mem_kerD_iff.mpr hDu0, Submodule.sub_mem _ hu0_mem hzt⟩
  rw [hu0_eq] at hsol0 hsol_pair
  refine ⟨p, hsol0, ?_⟩
  have hDStar_p : DStar D p = -a zt := by
    ext v
    have hv := hsol_pair.1 v
    rw [zero_apply] at hv
    rw [DStar_apply, neg_apply]; linarith
  have hβ_le : β * ‖p‖ ≤ M_a * ‖zt‖ := by
    calc β * ‖p‖ ≤ ‖DStar D p‖ := beta_mul_norm_le_norm_DStar hwp.DStar_infSup p
      _ = ‖a zt‖ := by rw [hDStar_p, norm_neg]
      _ ≤ ‖a‖ * ‖zt‖ := a.le_opNorm zt
      _ ≤ M_a * ‖zt‖ := mul_le_mul_of_nonneg_right hMa (norm_nonneg zt)
  rw [div_mul_eq_mul_div, le_div_iff₀ hwp.beta_pos]
  linarith

private lemma error_prop_continuity_abstract {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β lam C2 C3 C4 : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 0 < lam)
    (hinv : (augmentedForm a D lam).IsInvertible) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (herr : ∀ (F' : StrongDual ℝ V) (G' : StrongDual ℝ Q) (uX zX ztX uE zE ztE : V) (pX pE : Q),
      IsSaddleSolution a D F' G' uX pX → IsPenalizedSolution a D lam⁻¹ F' G' uE pE →
      zX ∈ kerD D → ztX ∈ leftAOrth a D → uX = zX + ztX →
      zE ∈ kerD D → ztE ∈ leftAOrth a D → uE = zE + ztE →
      zX = zE ∧
        ‖ztX - ztE‖ ≤ lam⁻¹ * min (C2 * (dualNormOn (rightAOrth a D) F' + M_a * ‖ztX‖))
          (c23 M_D C2 C3 * ‖pX‖) ∧
        ‖pX - pE‖ ≤ min (lam⁻¹ * C4 * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖)) :
    (∀ q : Q, ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D C2 C3 * ‖q‖) ∧
    (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
      (M_a / lam) * min C2 ((1 / β) * C3) * ‖zt‖) ∧
    (∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
      (1 / lam) * min ((M_a / β) * c23 M_D C2 C3) C4 * ‖q‖) := by
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hβ_pos : 0 < β := hwp.beta_pos
  have hc23_nn : 0 ≤ c23 M_D C2 C3 := by rw [c23_def]; exact le_min (mul_nonneg hMD_nn hC2) hC3
  have hstep2 (q : Q) :
      ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤ (1 / lam) * c23 M_D C2 C3 * ‖q‖ ∧
        ‖multiplierErrorPropOp a D lam lam q‖ ≤
          (1 / lam) * min ((M_a / β) * c23 M_D C2 C3) C4 * ‖q‖ := by
    let uE : V := decoupledPenalizedPrimal a D lam (DStar D q) 0
    let pE : Q := lam • (D uE - (InnerProductSpace.toDual ℝ Q).symm 0)
    have huE_eq : uE = (augmentedForm a D lam).inverse (DStar D q) := by
      simp [uE, decoupledPenalizedPrimal_def]
    have huE_mem : uE ∈ leftAOrth a D := huE_eq ▸ inverse_DStar_mem_leftAOrth hinv q
    have hs0 : IsSaddleSolution a D (DStar D q) 0 0 q :=
      (isSaddleSolution_def a D (DStar D q) 0 0 q).mpr ⟨fun v ↦ by simp, fun r ↦ by simp⟩
    have hsE : IsPenalizedSolution a D lam⁻¹ (DStar D q) 0 uE pE :=
      isPenalizedSolution_decoupledPenalizedPrimal hlam hinv (DStar D q) 0
    obtain ⟨-, hu_bd, hp_bd⟩ := herr (DStar D q) 0 0 0 0 uE 0 uE q pE hs0 hsE
      (Submodule.zero_mem _) (Submodule.zero_mem _) (zero_add 0).symm
      (Submodule.zero_mem _) huE_mem (zero_add uE).symm
    have hu_norm : ‖uE‖ ≤ (1 / lam) * c23 M_D C2 C3 * ‖q‖ := by
      calc ‖uE‖ = ‖(0 : V) - uE‖ := (norm_neg uE).symm.trans (by rw [zero_sub])
        _ ≤ lam⁻¹ * (c23 M_D C2 C3 * ‖q‖) :=
            hu_bd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hlam.le))
        _ = (1 / lam) * c23 M_D C2 C3 * ‖q‖ := by ring
    have hp_eq : q - pE = multiplierErrorPropOp a D lam lam q := by
      simp [pE, huE_eq, multiplierErrorPropOp_apply]
    have hp_norm : ‖multiplierErrorPropOp a D lam lam q‖ ≤
        (1 / lam) * min ((M_a / β) * c23 M_D C2 C3) C4 * ‖q‖ := by
      rw [← hp_eq]
      have h1 : ‖q - pE‖ ≤ (1 / lam) * C4 * ‖q‖ := by
        calc ‖q - pE‖ ≤ lam⁻¹ * C4 * ‖q‖ := hp_bd.trans (min_le_left _ _)
          _ = (1 / lam) * C4 * ‖q‖ := by ring
      have h2 : ‖q - pE‖ ≤ (1 / lam) * ((M_a / β) * c23 M_D C2 C3) * ‖q‖ := by
        calc ‖q - pE‖ ≤ (M_a / β) * ‖(0 : V) - uE‖ := hp_bd.trans (min_le_right _ _)
          _ = (M_a / β) * ‖uE‖ := by rw [zero_sub, norm_neg]
          _ ≤ (M_a / β) * ((1 / lam) * c23 M_D C2 C3 * ‖q‖) :=
              mul_le_mul_of_nonneg_left hu_norm (div_nonneg hMa_pos.le hβ_pos.le)
          _ = (1 / lam) * ((M_a / β) * c23 M_D C2 C3) * ‖q‖ := by ring
      rw [mul_min_of_nonneg _ _ (one_div_nonneg.mpr hlam.le),
        min_mul_of_nonneg _ _ (norm_nonneg q)]
      exact le_min h2 h1
    exact ⟨huE_eq ▸ hu_norm, hp_norm⟩
  refine ⟨fun q ↦ (hstep2 q).1, fun zt hzt ↦ ?_, fun q ↦ (hstep2 q).2⟩
  let G_zt : StrongDual ℝ Q := (InnerProductSpace.toDual ℝ Q) (D zt)
  obtain ⟨p_zt, hs0, hp_zt⟩ := exists_saddle_multiplier_of_leftAOrth hMa hwp hzt
  let uE : V := decoupledPenalizedPrimal a D lam 0 G_zt
  let pE : Q := lam • (D uE - (InnerProductSpace.toDual ℝ Q).symm G_zt)
  have hG_comp : G_zt.comp D = DStar D (D zt) := by
    ext v; simp [G_zt, DStar_apply, real_inner_comm]
  have huE_eq : uE = lam • primalPenalizedProj a D lam zt := by
    dsimp only [uE]
    rw [decoupledPenalizedPrimal_def, zero_add, hG_comp, map_smul, primalPenalizedProj_apply]
  have huE_mem : uE ∈ leftAOrth a D :=
    huE_eq ▸ Submodule.smul_mem _ lam (primalPenalizedProj_mem_leftAOrth hinv zt)
  have hsE : IsPenalizedSolution a D lam⁻¹ 0 G_zt uE pE :=
    isPenalizedSolution_decoupledPenalizedPrimal hlam hinv 0 G_zt
  obtain ⟨-, hu_bd, -⟩ := herr 0 G_zt zt 0 zt uE 0 uE p_zt pE hs0 hsE
    (Submodule.zero_mem _) hzt (zero_add zt).symm
    (Submodule.zero_mem _) huE_mem (zero_add uE).symm
  have hdiff_eq : zt - uE = primalErrorPropOp a D lam lam zt := by
    rw [huE_eq, primalErrorPropOp_apply]
  rw [← hdiff_eq]
  have hb1 : ‖zt - uE‖ ≤ (M_a / lam) * C2 * ‖zt‖ := by
    calc ‖zt - uE‖ ≤ lam⁻¹ * (C2 * (dualNormOn (rightAOrth a D) 0 + M_a * ‖zt‖)) :=
          hu_bd.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hlam.le))
      _ = (M_a / lam) * C2 * ‖zt‖ := by rw [dualNormOn_zero, zero_add]; ring
  have hb2 : ‖zt - uE‖ ≤ (M_a / lam) * ((1 / β) * C3) * ‖zt‖ := by
    have hc23_le : c23 M_D C2 C3 ≤ C3 := by rw [c23_def]; exact min_le_right _ _
    calc ‖zt - uE‖ ≤ lam⁻¹ * (c23 M_D C2 C3 * ‖p_zt‖) :=
          hu_bd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hlam.le))
      _ ≤ lam⁻¹ * (C3 * ((M_a / β) * ‖zt‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hc23_le hp_zt (norm_nonneg p_zt) hC3)
            (inv_nonneg.mpr hlam.le)
      _ = (M_a / lam) * ((1 / β) * C3) * ‖zt‖ := by ring
  rw [mul_min_of_nonneg _ _ (div_nonneg hMa_pos.le hlam.le),
    min_mul_of_nonneg _ _ (norm_nonneg zt)]
  exact le_min hb1 hb2

/-- Operator norm bound on `(augmentedForm a D lam).inverse (DStar D q)` in the general well-posed
case (`1 / eps0Gen M_a α β < lam`). -/
theorem norm_inverse_DStar_le_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam) (q : Q) :
    ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) * ‖q‖ := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hlam_pos : 0 < lam := (one_div_pos.mpr hε0).trans hlam
  have hinv_lt : lam⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hlam_pos]; linarith
  exact (error_prop_continuity_abstract hMa_pos hMa hMD hwp hlam_pos
    (isInvertible_augmentedForm_gen hMa_pos hMa hwp hlam)
    (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    (c3Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_gen hMa_pos hMa hMD hwp (inv_pos.mpr hlam_pos) hinv_lt).1 q

/-- Continuity bounds for the primal and multiplier error propagation operators at `ρ = λ` in the
general well-posed case (`1 / eps0Gen M_a α β < lam`). -/
theorem error_prop_continuity_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam) :
    (∀ v : V, primalPenalizedProj a D lam v ∈ leftAOrth a D) ∧
      (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
        (M_a / lam) * min (c2Gen M_a α β lam⁻¹) ((1 / β) * c3Gen M_a α β lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
        (1 / lam) * min ((M_a / β) * c23 M_D (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹))
          (c4Gen M_a α β lam⁻¹) * ‖q‖) := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hlam_pos : 0 < lam := (one_div_pos.mpr hε0).trans hlam
  have hinv_lt : lam⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hlam_pos]; linarith
  have hinv := isInvertible_augmentedForm_gen hMa_pos hMa hwp hlam
  obtain ⟨-, hu, hp⟩ := error_prop_continuity_abstract hMa_pos hMa hMD hwp hlam_pos hinv
    (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    (c3Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_gen hMa_pos hMa hMD hwp (inv_pos.mpr hlam_pos) hinv_lt
  exact ⟨primalPenalizedProj_mem_leftAOrth hinv, hu, hp⟩

/-- Operator norm bound on `(augmentedForm a D lam).inverse (DStar D q)` under assumption `(A1)`
for every `0 < lam`. -/
theorem norm_inverse_DStar_le_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) (q : Q) :
    ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β) * ‖q‖ :=
  (error_prop_continuity_abstract hMa_pos hMa hMD (hA1.isSaddleWellPosed hβ) hlam
    (isInvertible_augmentedForm_A1 hMa_pos hMa hA1 hβ hlam)
    (c2A1_pos M_a αt hβ.pos).le (c3A1_pos M_a αt hβ.pos).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A1 hMa_pos hMa hMD hA1 hβ (inv_pos.mpr hlam)).1 q

/-- Continuity bounds for the primal and multiplier error propagation operators at `ρ = λ` under
assumption `(A1)` for every `0 < lam`. -/
theorem error_prop_continuity_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) :
    (∀ v : V, primalPenalizedProj a D lam v ∈ leftAOrth a D) ∧
      (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
        (M_a / lam) * min (c2A1 M_a αt β) ((1 / β) * c3A1 M_a αt β) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
        (1 / lam) * min ((M_a / β) * c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β))
          (c4A1 M_a β lam⁻¹) * ‖q‖) := by
  have hinv := isInvertible_augmentedForm_A1 hMa_pos hMa hA1 hβ hlam
  obtain ⟨-, hu, hp⟩ := error_prop_continuity_abstract hMa_pos hMa hMD
    (hA1.isSaddleWellPosed hβ) hlam hinv (c2A1_pos M_a αt hβ.pos).le (c3A1_pos M_a αt hβ.pos).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A1 hMa_pos hMa hMD hA1 hβ (inv_pos.mpr hlam)
  exact ⟨primalPenalizedProj_mem_leftAOrth hinv, hu, hp⟩

/-- Operator norm bound on `(augmentedForm a D lam).inverse (DStar D q)` under assumption `(A2)`
for every `0 < lam`. -/
theorem norm_inverse_DStar_le_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (q : Q) :
    ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) * ‖q‖ :=
  (error_prop_continuity_abstract hMa_pos hMa hMD (hA2.isSaddleWellPosed hβ) hlam
    (isInvertible_augmentedForm_A2 hMa_pos hMa hA2 hβ hlam)
    (c2A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A2_pos hMa_pos hA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A2 hMa_pos hMa hMD_pos hMD hA2 hβ (inv_pos.mpr hlam)).1 q

/-- Continuity bounds for the primal and multiplier error propagation operators at `ρ = λ` under
assumption `(A2)` for every `0 < lam`. -/
theorem error_prop_continuity_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) :
    (∀ v : V, primalPenalizedProj a D lam v ∈ leftAOrth a D) ∧
      (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
        (M_a / lam) * min (c2A2 M_a αt β lam⁻¹) ((1 / β) * c3A2 M_a αt β M_D lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
        (1 / lam) * min ((M_a / β) * c23 M_D (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹))
          (c4A2 M_a αt β lam⁻¹) * ‖q‖) := by
  have hinv := isInvertible_augmentedForm_A2 hMa_pos hMa hA2 hβ hlam
  obtain ⟨-, hu, hp⟩ := error_prop_continuity_abstract hMa_pos hMa hMD
    (hA2.isSaddleWellPosed hβ) hlam hinv
    (c2A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A2_pos hMa_pos hA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A2 hMa_pos hMa hMD_pos hMD hA2 hβ (inv_pos.mpr hlam)
  exact ⟨primalPenalizedProj_mem_leftAOrth hinv, hu, hp⟩

/-- Operator norm bound on `(augmentedForm a D lam).inverse (DStar D q)` under assumption `(A3)`
for every `0 < lam`. -/
theorem norm_inverse_DStar_le_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (q : Q) :
    ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) * ‖q‖ :=
  (error_prop_continuity_abstract hMa_pos hMa hMD
    ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ) hlam
    (isInvertible_augmentedForm_A3 hMa_pos hMa hA3 hβ hlam)
    (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A3 hMa_pos hMa hMD_pos hMD hA3 hβ (inv_pos.mpr hlam)).1 q

/-- Continuity bounds for the primal and multiplier error propagation operators at `ρ = λ` under
assumption `(A3)` for every `0 < lam`. -/
theorem error_prop_continuity_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) :
    (∀ v : V, primalPenalizedProj a D lam v ∈ leftAOrth a D) ∧
      (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
        (M_a / lam) * min (c2A3 M_a αt β lam⁻¹) ((1 / β) * c3A3 M_a αt β M_D lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
        (1 / lam) * min ((M_a / β) * c23 M_D (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹))
          (c4A1 M_a β lam⁻¹) * ‖q‖) := by
  have hinv := isInvertible_augmentedForm_A3 hMa_pos hMa hA3 hβ hlam
  obtain ⟨-, hu, hp⟩ := error_prop_continuity_abstract hMa_pos hMa hMD
    ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ) hlam hinv
    (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    fun _ _ _ _ _ _ _ _ _ _ ↦
      penalized_error_A3 hMa_pos hMa hMD_pos hMD hA3 hβ (inv_pos.mpr hlam)
  exact ⟨primalPenalizedProj_mem_leftAOrth hinv, hu, hp⟩

end SingleParamContinuity

end Papers.arxiv_2605_27069
end
