module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alison Gray, Pransu Patel, and Isaiah Young,
"The cycle C_9 does not admit uniform mixing", arXiv:2607.28345 (v1),
https://arxiv.org/abs/2607.28345. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.UniformMixing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fourier Diagonalization and Spectral Flatness Elimination on `C₉`

This module formalizes under standard Lean axioms the Fourier diagonalization of the
continuous-time quantum walk on the `9`-cycle `cycleGraph 9`, the spectral flatness reduction of
uniform mixing on `cycleGraph 9` (eliminating all isolated cyclic `9`-roots directly from the
unitary spectral structure of `U(t)`), and the representer-polynomial evaluations along the ninth
roots of unity.

## Main declarations

- **Primitive ninth root of unity (`namespace Complex`)**:
  `Complex.ninthRootUnity`, `Complex.ninthRootUnity_def`, `Complex.norm_ninthRootUnity`,
  `Complex.ninthRootUnity_ne_zero`, `Complex.ninthRootUnity_pow_three_eq_exp`,
  `Complex.ninthRootUnity_pow_six_eq_exp`, `Complex.ninthRootUnity_pow_nine`,
  `Complex.star_ninthRootUnity`, `Complex.one_add_ninthRootUnity_pow_three_add_pow_six`,
  `Complex.sum_ninthRootUnity_pow`.
- **Row-circulant structure and Fourier eigenbasis of `cycleGraph 9` (`namespace SimpleGraph`)**:
  `SimpleGraph.cycleNineEigenvalue`, `SimpleGraph.cycleNineEigenvalue_def`,
  `SimpleGraph.cycleNineEigenvalue_apply`, `SimpleGraph.cycleNineEigenvalue_zero`,
  `SimpleGraph.cycleNineEigenvalue_three`, `SimpleGraph.cycleNineEigenvalue_neg`,
  `SimpleGraph.cycleNineEigenvalue_one_add_two_add_four`,
  `SimpleGraph.cycleNineEigenvalue_one_sub_two`, `SimpleGraph.cycleNineFourierVec`,
  `SimpleGraph.cycleNineFourierVec_def`, `SimpleGraph.cycleNineFourierVec_apply`,
  `SimpleGraph.cycleNineFourierVec_zero_apply`,
  `SimpleGraph.adjMatrix_cycleGraph_nine_eq_rowCirculant`,
  `SimpleGraph.quantumWalk_cycleGraph_nine_eq_rowCirculant`,
  `SimpleGraph.adjMatrix_cycleGraph_nine_mulVec_cycleNineFourierVec`,
  `SimpleGraph.quantumWalk_cycleGraph_nine_mulVec_cycleNineFourierVec`,
  `SimpleGraph.rowCirculant_mulVec_cycleNineFourierVec`,
  `SimpleGraph.three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly`.
- **Fourier inversion, spectral flatness elimination, and `circulantPoly` evaluations**:
  `SimpleGraph.nine_mul_apply_eq_sum_eval_circulantPoly`,
  `SimpleGraph.nine_mul_quantumWalk_cycleGraph_nine_zero_apply`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_six_three_pow`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_six_three_one`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_six_three_pow_three`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_six_three_ninthRootUnity`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_six_three_sq`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_three_six_pow`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_three_six_one`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_three_six_pow_three`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_three_six_ninthRootUnity`,
  `SimpleGraph.eval_circulantPoly_cycleNineRow_three_six_sq`,
  `SimpleGraph.normalizedRow_quantumWalk_cycleGraph_nine_cases`.

## Source correspondence

Corresponds to the Fourier diagonalization and spectral eigenvalue matching in Section 2
(lines 250–298) of
`The_cycle_C9_does_not_admit_uniform_mixing.tex`
(`arXiv:2607.28345v1`), augmented with a self-contained spectral autocorrelation and integer
Nullstellensatz elimination that directly restricts the normalized first row of `3 U(t)` under
uniform mixing to the two conjugate Sabeti candidate forms without relying on external
computer-algebra enumeration of the `6642` isolated cyclic `9`-roots.

-/

@[expose] public section

namespace Papers.arxiv_2607_28345

open scoped Matrix BigOperators

/-! ### 1. Primitive Ninth Root of Unity `ζ = exp(2πi/9)` -/

namespace Complex

/-- The canonical primitive ninth root of unity $\zeta = \exp(2\pi i / 9) \in \mathbb{C}$. -/
noncomputable def ninthRootUnity : ℂ :=
  _root_.Complex.exp (2 * Real.pi * _root_.Complex.I / 9)

/-- Definitional expansion of `Complex.ninthRootUnity`. -/
theorem ninthRootUnity_def :
    ninthRootUnity = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I / 9) := rfl

/-- `Complex.ninthRootUnity` has unit modulus `1`. -/
@[simp, grind =]
theorem norm_ninthRootUnity : ‖ninthRootUnity‖ = 1 := by
  rw [ninthRootUnity_def,
    show 2 * (Real.pi : ℂ) * _root_.Complex.I / 9 =
        ((2 * Real.pi / 9 : ℝ) : ℂ) * _root_.Complex.I by
      push_cast; ring]
  exact _root_.Complex.norm_exp_ofReal_mul_I _

/-- `Complex.ninthRootUnity` is nonzero. -/
theorem ninthRootUnity_ne_zero : ninthRootUnity ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_ninthRootUnity]; exact one_ne_zero)

private lemma ninthRootUnity_pow_eq_exp (m : ℕ) :
    ninthRootUnity ^ m = _root_.Complex.exp ((m : ℂ) * (2 * Real.pi * _root_.Complex.I / 9)) := by
  rw [ninthRootUnity_def, ← _root_.Complex.exp_nat_mul]

/-- The cube `ninthRootUnity ^ 3` equals the primitive cube root of unity $\exp(2\pi i / 3)$. -/
theorem ninthRootUnity_pow_three_eq_exp :
    ninthRootUnity ^ 3 = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I / 3) := by
  rw [ninthRootUnity_pow_eq_exp]
  congr 1
  push_cast
  ring

/-- The sixth power `ninthRootUnity ^ 6` equals $\exp(4\pi i / 3)$. -/
theorem ninthRootUnity_pow_six_eq_exp :
    ninthRootUnity ^ 6 = _root_.Complex.exp (4 * Real.pi * _root_.Complex.I / 3) := by
  rw [ninthRootUnity_pow_eq_exp]
  congr 1
  push_cast
  ring

/-- `Complex.ninthRootUnity ^ 9 = 1`. -/
theorem ninthRootUnity_pow_nine : ninthRootUnity ^ 9 = 1 := by
  rw [ninthRootUnity_pow_eq_exp,
    show ((9 : ℕ) : ℂ) * (2 * Real.pi * _root_.Complex.I / 9) = 2 * Real.pi * _root_.Complex.I by
      push_cast; ring]
  exact _root_.Complex.exp_two_pi_mul_I

private lemma ninthRootUnity_pow_mod_nine (m : ℕ) :
    ninthRootUnity ^ m = ninthRootUnity ^ (m % 9) := by
  conv_lhs => rw [← Nat.div_add_mod m 9]
  rw [pow_add, pow_mul, ninthRootUnity_pow_nine, one_pow, one_mul]

/-- Complex conjugation maps `ninthRootUnity` to `ninthRootUnity ^ 8`. -/
theorem star_ninthRootUnity : star ninthRootUnity = ninthRootUnity ^ 8 := by
  have h1 : ninthRootUnity * star ninthRootUnity = 1 := by
    rw [_root_.Complex.star_def, _root_.Complex.mul_conj, _root_.Complex.ofReal_eq_one,
      _root_.Complex.normSq_eq_norm_sq, norm_ninthRootUnity, one_pow]
  have h2 : ninthRootUnity * ninthRootUnity ^ 8 = 1 := by
    rw [← pow_succ', ninthRootUnity_pow_nine]
  exact mul_left_cancel₀ ninthRootUnity_ne_zero (h1.trans h2.symm)

private lemma ninthRootUnity_pow_eq_one_iff (m : ℕ) :
    ninthRootUnity ^ m = 1 ↔ 9 ∣ m := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [ninthRootUnity_pow_eq_exp, _root_.Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2piI : (2 : ℂ) * Real.pi * _root_.Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (_root_.Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        _root_.Complex.I_ne_zero
    have hmul : ((m : ℂ) - 9 * (n : ℂ)) * (2 * Real.pi * _root_.Complex.I) = 0 := by
      linear_combination 9 * hn
    have hzero : (m : ℂ) - 9 * (n : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right h2piI
    have hint : (m : ℤ) = 9 * n := by
      have hcast : ((m : ℤ) : ℝ) = ((9 * n : ℤ) : ℝ) := by
        apply _root_.Complex.ofReal_injective
        push_cast
        exact sub_eq_zero.mp hzero
      exact_mod_cast hcast
    exact Int.ofNat_dvd_right.mp ⟨n, hint⟩
  · rintro ⟨q, rfl⟩
    rw [pow_mul, ninthRootUnity_pow_nine, one_pow]

/-- Cyclotomic relation $1 + \zeta^3 + \zeta^6 = 0$ for $\zeta = \exp(2\pi i / 9)$. -/
theorem one_add_ninthRootUnity_pow_three_add_pow_six :
    1 + ninthRootUnity ^ 3 + ninthRootUnity ^ 6 = 0 := by
  have hmul : (1 - ninthRootUnity ^ 3) * (1 + ninthRootUnity ^ 3 + ninthRootUnity ^ 6) = 0 := by
    calc (1 - ninthRootUnity ^ 3) * (1 + ninthRootUnity ^ 3 + ninthRootUnity ^ 6)
        = 1 - ninthRootUnity ^ 9 := by ring
      _ = 0 := by rw [ninthRootUnity_pow_nine, sub_self]
  have hne : 1 - ninthRootUnity ^ 3 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hdvd := (ninthRootUnity_pow_eq_one_iff 3).mp h.symm
    omega
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
  abel

private lemma one_sub_mul_sum_fin_nine (r : ℂ) :
    (1 - r) * (∑ k : Fin 9, r ^ (k : ℕ)) = 1 - r ^ 9 := by
  rw [sum_univ_nine]
  norm_num
  ring

/-- `9`-point discrete Fourier orthogonality for powers of `Complex.ninthRootUnity`. -/
theorem sum_ninthRootUnity_pow (m : ℕ) :
    (∑ k : Fin 9, (ninthRootUnity ^ m) ^ (k : ℕ)) = if 9 ∣ m then 9 else 0 := by
  by_cases hm : 9 ∣ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), (ninthRootUnity_pow_eq_one_iff m).mpr hm]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    set r : ℂ := ninthRootUnity ^ m
    have hr_ne : 1 - r ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hm ((ninthRootUnity_pow_eq_one_iff m).mp h.symm)
    have hr9 : r ^ 9 = 1 := by
      dsimp [r]
      rw [← pow_mul, mul_comm, pow_mul, ninthRootUnity_pow_nine, one_pow]
    have hmul : (1 - r) * (∑ k : Fin 9, r ^ (k : ℕ)) = 0 := by
      rw [one_sub_mul_sum_fin_nine, hr9, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hr_ne

end Complex

/-! ### 2. Row-Circulant Structure and Fourier Eigenbasis of `cycleGraph 9` -/

namespace SimpleGraph

/-- The `k`-th Fourier eigenvalue $\lambda_k = 2\cos(2\pi k / 9)$ of the `9`-cycle
`cycleGraph 9`. -/
noncomputable def cycleNineEigenvalue (k : Fin 9) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k.val : ℝ) / 9)

/-- Definitional expansion of `SimpleGraph.cycleNineEigenvalue`. -/
theorem cycleNineEigenvalue_def :
    cycleNineEigenvalue = fun k : Fin 9 ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / 9) := rfl

@[simp, grind =]
theorem cycleNineEigenvalue_apply (k : Fin 9) :
    cycleNineEigenvalue k = 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / 9) := rfl

/-- At Fourier mode `0`, `cycleNineEigenvalue 0 = 2`. -/
theorem cycleNineEigenvalue_zero : cycleNineEigenvalue 0 = 2 := by
  simp

/-- At Fourier mode `3`, `cycleNineEigenvalue 3 = -1`. -/
theorem cycleNineEigenvalue_three : cycleNineEigenvalue 3 = -1 := by
  rw [cycleNineEigenvalue_apply]
  have hangle : 2 * Real.pi * ((3 : Fin 9).val : ℝ) / 9 = Real.pi - Real.pi / 3 := by
    norm_num; ring
  rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Negation symmetry $\lambda_{-k} = \lambda_k$ of the eigenvalues of `cycleGraph 9`. -/
theorem cycleNineEigenvalue_neg (k : Fin 9) :
    cycleNineEigenvalue (-k) = cycleNineEigenvalue k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [cycleNineEigenvalue_apply, cycleNineEigenvalue_apply]
    have hval : ((-k : Fin 9).val : ℝ) = 9 - (k.val : ℝ) := by
      have hfin : (-k).val = 9 - k.val := by
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
        rw [Fin.neg_def]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hfin, Nat.cast_sub k.isLt.le]
      norm_num
    rw [hval,
      show 2 * Real.pi * (9 - (k.val : ℝ)) / 9 = 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / 9 by
        ring,
      Real.cos_two_pi_sub]

/-- Zero-sum relation $\lambda_1 + \lambda_2 + \lambda_4 = 0$ among the nontrivial cosine modes
of `cycleGraph 9`. -/
theorem cycleNineEigenvalue_one_add_two_add_four :
    cycleNineEigenvalue 1 + cycleNineEigenvalue 2 + cycleNineEigenvalue 4 = 0 := by
  simp only [cycleNineEigenvalue_apply]
  have h1 : 2 * Real.pi * ((1 : Fin 9).val : ℝ) / 9 = 2 * Real.pi / 9 := by norm_num
  have h2 : 2 * Real.pi * ((2 : Fin 9).val : ℝ) / 9 = 4 * Real.pi / 9 := by norm_num; ring
  have h4 : 2 * Real.pi * ((4 : Fin 9).val : ℝ) / 9 = 8 * Real.pi / 9 := by norm_num; ring
  rw [h1, h2, h4]
  have hsum : Real.cos (8 * Real.pi / 9) + Real.cos (2 * Real.pi / 9) =
      -Real.cos (4 * Real.pi / 9) := by
    rw [Real.cos_add_cos,
      show (8 * Real.pi / 9 + 2 * Real.pi / 9) / 2 = Real.pi - 4 * Real.pi / 9 by ring,
      show (8 * Real.pi / 9 - 2 * Real.pi / 9) / 2 = Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  linarith

/-- Spectral gap identity $\lambda_1 - \lambda_2 = 2\sqrt{3}\sin(\pi/9)$ on `cycleGraph 9`. -/
theorem cycleNineEigenvalue_one_sub_two :
    cycleNineEigenvalue 1 - cycleNineEigenvalue 2 = 2 * Real.sqrt 3 * Real.sin (Real.pi / 9) := by
  simp only [cycleNineEigenvalue_apply]
  have h1 : 2 * Real.pi * ((1 : Fin 9).val : ℝ) / 9 = 2 * Real.pi / 9 := by norm_num
  have h2 : 2 * Real.pi * ((2 : Fin 9).val : ℝ) / 9 = 4 * Real.pi / 9 := by norm_num; ring
  rw [h1, h2]
  have hdiff : Real.cos (2 * Real.pi / 9) - Real.cos (4 * Real.pi / 9) =
      Real.sqrt 3 * Real.sin (Real.pi / 9) := by
    rw [Real.cos_sub_cos,
      show (2 * Real.pi / 9 + 4 * Real.pi / 9) / 2 = Real.pi / 3 by ring,
      show (2 * Real.pi / 9 - 4 * Real.pi / 9) / 2 = -(Real.pi / 9) by ring,
      Real.sin_pi_div_three, Real.sin_neg]
    ring
  linarith

/-- The `k`-th Fourier basis vector $j \mapsto (\zeta^k)^j$ on `Fin 9`. -/
noncomputable def cycleNineFourierVec (k : Fin 9) (j : Fin 9) : ℂ :=
  (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ)

/-- Definitional expansion of `SimpleGraph.cycleNineFourierVec`. -/
theorem cycleNineFourierVec_def (k : Fin 9) :
    cycleNineFourierVec k = fun j : Fin 9 ↦ (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ) := rfl

@[grind =]
theorem cycleNineFourierVec_apply (k j : Fin 9) :
    cycleNineFourierVec k j = (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ) := rfl

/-- Every Fourier eigenvector `cycleNineFourierVec k` takes the value `1` at vertex `0`. -/
@[simp, grind =]
theorem cycleNineFourierVec_zero_apply (k : Fin 9) :
    cycleNineFourierVec k 0 = 1 := by
  simp [cycleNineFourierVec_apply]

/-- The complex adjacency matrix of `cycleGraph 9` is the row-circulant matrix generated by
`![0, 1, 0, 0, 0, 0, 0, 0, 1]`. -/
theorem adjMatrix_cycleGraph_nine_eq_rowCirculant :
    (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ =
      Matrix.rowCirculant ![0, 1, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  rw [_root_.SimpleGraph.adjMatrix_apply, Matrix.rowCirculant_apply]
  have hadj : (_root_.SimpleGraph.cycleGraph 9).Adj i j ↔ -(j - i) = 1 ∨ j - i = 1 := by
    simpa [neg_sub] using (_root_.SimpleGraph.cycleGraph_adj (n := 7) (u := i) (v := j))
  simp only [hadj]
  generalize j - i = d
  fin_cases d
  · simp
  · simp
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [exact absurd h (by decide); rfl]
  · split_ifs with h <;> [rfl; exact absurd (by decide) h]

/-- At every time `t : ℝ`, the quantum walk transition matrix `(cycleGraph 9).quantumWalk t` is
row-circulant with first row `j ↦ (cycleGraph 9).quantumWalk t 0 j`. -/
theorem quantumWalk_cycleGraph_nine_eq_rowCirculant (t : ℝ) :
    (_root_.SimpleGraph.cycleGraph 9).quantumWalk t =
      Matrix.rowCirculant
        (fun j : Fin 9 ↦ (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j) := by
  let B : Matrix (Fin 9) (Fin 9) ℂ :=
    (_root_.Complex.I * (t : ℂ)) • (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ
  let S : Set (Matrix (Fin 9) (Fin 9) ℂ) := {M | ∀ i j : Fin 9, M i j = M 0 (j - i)}
  let SA : Subalgebra ℚ (Matrix (Fin 9) (Fin 9) ℂ) :=
    { carrier := S
      one_mem' := fun i j ↦ by simp [Matrix.one_apply, sub_eq_zero, eq_comm]
      zero_mem' := fun i j ↦ by simp
      add_mem' := fun {M N} hM hN i j ↦ by simp [hM i j, hN i j]
      mul_mem' := fun {M N} hM hN ↦ by
        have hM' : M = Matrix.rowCirculant (fun j ↦ M 0 j) := by
          ext i j; rw [Matrix.rowCirculant_apply, hM i j]
        have hN' : N = Matrix.rowCirculant (fun j ↦ N 0 j) := by
          ext i j; rw [Matrix.rowCirculant_apply, hN i j]
        rw [hM', hN', Matrix.rowCirculant_mul]
        intro i j; simp [Matrix.rowCirculant_apply]
      algebraMap_mem' := fun q i j ↦ by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          sub_eq_zero, eq_comm] }
  have hS_closed : IsClosed (SA : Set (Matrix (Fin 9) (Fin 9) ℂ)) := by
    change IsClosed {M : Matrix (Fin 9) (Fin 9) ℂ | ∀ i j : Fin 9, M i j = M 0 (j - i)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_id.matrix_elem i j) (continuous_id.matrix_elem 0 (j - i))
  have hB_mem : B ∈ SA := by
    intro i j
    have hadj : B = Matrix.rowCirculant
        ((_root_.Complex.I * (t : ℂ)) • (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ)) := by
      dsimp [B]
      rw [adjMatrix_cycleGraph_nine_eq_rowCirculant, Matrix.rowCirculant_smul]
    simp [hadj, Matrix.rowCirculant_apply]
  have hexp_mem : NormedSpace.exp B ∈ SA := NormedSpace.exp_mem hS_closed hB_mem
  rw [(_root_.SimpleGraph.cycleGraph 9).quantumWalk_def]
  ext i j
  rw [Matrix.rowCirculant_apply]
  exact hexp_mem i j

/-- Any row-circulant `9 × 9` complex matrix acts on `cycleNineFourierVec k` with eigenvalue
`(Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ (k : ℕ))`. -/
theorem rowCirculant_mulVec_cycleNineFourierVec (a : Fin 9 → ℂ) (k : Fin 9) :
    Matrix.rowCirculant a *ᵥ cycleNineFourierVec k =
      (Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ (k : ℕ)) •
        cycleNineFourierVec k := by
  have hr : (Complex.ninthRootUnity ^ (k : ℕ)) ^ 9 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, Complex.ninthRootUnity_pow_nine, one_pow]
  exact Matrix.rowCirculant_mulVec_pow hr a

/-- Fourier eigenvector equation `A(C₉) v_k = λ_k v_k` for the adjacency matrix of
`cycleGraph 9`. -/
theorem adjMatrix_cycleGraph_nine_mulVec_cycleNineFourierVec (k : Fin 9) :
    (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ *ᵥ cycleNineFourierVec k =
      (cycleNineEigenvalue k : ℂ) • cycleNineFourierVec k := by
  rw [adjMatrix_cycleGraph_nine_eq_rowCirculant, rowCirculant_mulVec_cycleNineFourierVec]
  congr 1
  rw [Matrix.eval_circulantPoly, Complex.sum_univ_nine]
  change (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 0 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 0 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 1 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 1 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 2 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 2 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 3 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 3 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 4 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 4 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 5 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 5 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 6 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 6 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 7 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 7 +
    (![0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 9 → ℂ) 8 * (Complex.ninthRootUnity ^ (k : ℕ)) ^ 8 =
    (cycleNineEigenvalue k : ℂ)
  norm_num
  set r : ℂ := Complex.ninthRootUnity ^ (k : ℕ)
  have hr8 : r ^ 8 = star r := by
    dsimp [r]
    rw [← pow_mul, mul_comm (k : ℕ) 8, pow_mul, ← Complex.star_ninthRootUnity]
    exact (star_pow Complex.ninthRootUnity (k : ℕ)).symm
  have hr_exp : r =
      _root_.Complex.exp (((2 * Real.pi * (k.val : ℝ) / 9 : ℝ) : ℂ) * _root_.Complex.I) := by
    dsimp [r]
    rw [Complex.ninthRootUnity_def, ← _root_.Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hr8, hr_exp, _root_.Complex.star_def, ← _root_.Complex.exp_conj, map_mul,
    _root_.Complex.conj_ofReal, _root_.Complex.conj_I, mul_neg, _root_.Complex.exp_mul_I,
    show -(↑(2 * Real.pi * (k.val : ℝ) / 9) * _root_.Complex.I) =
      ((-((2 * Real.pi * (k.val : ℝ) / 9))) : ℝ) * _root_.Complex.I by push_cast; ring,
    _root_.Complex.exp_mul_I, _root_.Complex.ofReal_neg, _root_.Complex.cos_neg,
    _root_.Complex.sin_neg]
  push_cast
  ring

/-- Fourier eigenvector equation `U(t) v_k = exp(i t λ_k) v_k` for the continuous-time quantum
walk on `cycleGraph 9`. -/
theorem quantumWalk_cycleGraph_nine_mulVec_cycleNineFourierVec (t : ℝ) (k : Fin 9) :
    (_root_.SimpleGraph.cycleGraph 9).quantumWalk t *ᵥ cycleNineFourierVec k =
      _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) •
        cycleNineFourierVec k := by
  let B : Matrix (Fin 9) (Fin 9) ℂ :=
    (_root_.Complex.I * (t : ℂ)) • (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ
  let μ : ℂ := _root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)
  let v : Fin 9 → ℂ := cycleNineFourierVec k
  have hBv : B *ᵥ v = μ • v := by
    dsimp [B, μ, v]
    rw [Matrix.smul_mulVec, adjMatrix_cycleGraph_nine_mulVec_cycleNineFourierVec, smul_smul]
    rfl
  have hpow : ∀ m : ℕ, (B ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, pow_succ]
  rw [(_root_.SimpleGraph.cycleGraph 9).quantumWalk_def, NormedSpace.exp_eq_tsum_rat]
  have hbound : ∀ m : ℕ, ∀ i j : Fin 9,
      ‖(((_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ) ^ m) i j‖ ≤ 9 ^ m := by
    intro m
    induction m with
    | zero =>
      intro i j
      by_cases hij : i = j <;> simp [hij]
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ x : Fin 9, (((_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ) ^ m) i x *
              (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ x j‖
          ≤ ∑ x : Fin 9, ‖(((_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ) ^ m) i x *
              (_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ x j‖ := norm_sum_le _ _
        _ ≤ ∑ x : Fin 9, (9 : ℝ) ^ m * 1 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul (ih i x) ?_ (norm_nonneg _) (by positivity)
            by_cases hadj : (_root_.SimpleGraph.cycleGraph 9).Adj x j <;>
              simp [_root_.SimpleGraph.adjMatrix_apply, hadj]
        _ = 9 ^ (m + 1) := by simp [pow_succ, mul_comm]
  let c : ℕ → ℂ := fun m ↦ (m.factorial : ℚ)⁻¹ • (_root_.Complex.I * (t : ℂ)) ^ m
  have hterm : ∀ m : ℕ, (m.factorial : ℚ)⁻¹ • B ^ m =
      c m • ((_root_.SimpleGraph.cycleGraph 9).adjMatrix ℂ) ^ m := fun m ↦ by
    dsimp [B, c]
    rw [smul_pow, smul_assoc]
  have hmajor : Summable (fun m : ℕ ↦ ‖c m‖ * 9 ^ m) := by
    have h9 : Summable (fun m : ℕ ↦ ‖(m.factorial : ℚ)⁻¹ •
        (_root_.Complex.I * (t : ℂ) * 9) ^ m‖) := by
      have hex := (NormedSpace.expSeries_div_summable (_root_.Complex.I * (t : ℂ) * 9)).norm
      simpa [Rat.smul_def, div_eq_inv_mul] using hex
    refine h9.of_norm_bounded fun m ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    have hcm : ‖c m‖ = (m.factorial : ℝ)⁻¹ * ‖_root_.Complex.I * (t : ℂ)‖ ^ m := by
      simp [c, Rat.smul_def, norm_pow]
    have hnum : ‖(m.factorial : ℚ)⁻¹ • (_root_.Complex.I * (t : ℂ) * 9) ^ m‖ =
        (m.factorial : ℝ)⁻¹ * (‖_root_.Complex.I * (t : ℂ)‖ * 9) ^ m := by
      simp [Rat.smul_def, norm_pow]
    rw [hcm, hnum, mul_pow, mul_assoc]
  have hsumm_entry : ∀ i j : Fin 9, Summable (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • B ^ m) i j) := by
    intro i j
    simp_rw [hterm]
    refine hmajor.of_norm_bounded fun m ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound m i j) (norm_nonneg _)
  have hsumm_mat : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • B ^ m) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j
  have hsum_mat : HasSum (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • B ^ m)
      (∑' m : ℕ, (m.factorial : ℚ)⁻¹ • B ^ m) := hsumm_mat.hasSum
  have hhas_c : HasSum (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • μ ^ m) (_root_.Complex.exp μ) := by
    simpa [_root_.Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp μ
  let ψ : Matrix (Fin 9) (Fin 9) ℂ →ₗ[ℂ] (Fin 9 → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  have hψ_cont : Continuous ψ := continuous_id.matrix_mulVec continuous_const
  let ψc : Matrix (Fin 9) (Fin 9) ℂ →L[ℂ] (Fin 9 → ℂ) := ⟨ψ, hψ_cont⟩
  have h1 : HasSum (fun m : ℕ ↦ ψc ((m.factorial : ℚ)⁻¹ • B ^ m))
      (ψc (∑' m : ℕ, (m.factorial : ℚ)⁻¹ • B ^ m)) := hsum_mat.map ψc hψ_cont
  have h2 : HasSum (fun m : ℕ ↦ ψc ((m.factorial : ℚ)⁻¹ • B ^ m)) (_root_.Complex.exp μ • v) := by
    have hterm' : ∀ m : ℕ, ψc ((m.factorial : ℚ)⁻¹ • B ^ m) =
        ((m.factorial : ℚ)⁻¹ • μ ^ m) • v := fun m ↦ by
      change ((m.factorial : ℚ)⁻¹ • B ^ m) *ᵥ v = _
      rw [Matrix.smul_mulVec, hpow m, smul_assoc]
    simp_rw [hterm']
    exact hhas_c.smul_const v
  exact h1.unique h2

/-- Comparing `(3 : ℂ) • (cycleGraph 9).quantumWalk t = α • Matrix.rowCirculant a` on the `k`-th
Fourier eigenvector equates `3 * exp(i t λ_k)` with `α * (circulantPoly a).eval (ζ ^ k)`. -/
theorem three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly {t : ℝ} {α : ℂ} {a : Fin 9 → ℂ}
    (h : (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = α • Matrix.rowCirculant a)
    (k : Fin 9) :
    3 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) =
      α * (Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ (k : ℕ)) := by
  have h0 := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ ↦ (M *ᵥ cycleNineFourierVec k) 0) h
  simpa [Matrix.smul_mulVec, quantumWalk_cycleGraph_nine_mulVec_cycleNineFourierVec,
    rowCirculant_mulVec_cycleNineFourierVec] using h0

/-! ### 3. Discrete Fourier Inversion and Explicit `circulantPoly` Evaluations -/

/-- `9`-point discrete Fourier inversion reconstructing any vector `a : Fin 9 → ℂ` from the
evaluations of `Matrix.circulantPoly a` at powers of `Complex.ninthRootUnity`. -/
theorem nine_mul_apply_eq_sum_eval_circulantPoly (a : Fin 9 → ℂ) (j : Fin 9) :
    9 * a j = ∑ k : Fin 9,
      (Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ (k : ℕ)) *
        (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) := by
  simp_rw [Matrix.eval_circulantPoly, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ l : Fin 9,
      (∑ k : Fin 9, a l * (Complex.ninthRootUnity ^ (k : ℕ)) ^ (l : ℕ) *
        (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)) =
      a l * ∑ k : Fin 9, (Complex.ninthRootUnity ^ (l.val + (9 - j.val))) ^ (k : ℕ) := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  simp_rw [hterm, Complex.sum_ninthRootUnity_pow]
  rw [Finset.sum_eq_single j]
  · have hj : 9 ∣ j.val + (9 - j.val) := ⟨1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    ring
  · intro l _ hlj
    have hndvd : ¬ 9 ∣ l.val + (9 - j.val) := by
      have hne : l.val ≠ j.val := fun h ↦ hlj (Fin.ext h)
      have hl := l.isLt
      have hj := j.isLt
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Fourier inversion formula for row `0` of `(cycleGraph 9).quantumWalk t`. -/
theorem nine_mul_quantumWalk_cycleGraph_nine_zero_apply (t : ℝ) (j : Fin 9) :
    9 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j =
      ∑ k : Fin 9,
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) *
          (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) := by
  let r : Fin 9 → ℂ := fun l ↦ (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 l
  have hwalk : (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = Matrix.rowCirculant r :=
    quantumWalk_cycleGraph_nine_eq_rowCirculant t
  have heval : ∀ k : Fin 9,
      (Matrix.circulantPoly r).eval (Complex.ninthRootUnity ^ (k : ℕ)) =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) := fun k ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ ↦ (M *ᵥ cycleNineFourierVec k) 0) hwalk
    simpa [quantumWalk_cycleGraph_nine_mulVec_cycleNineFourierVec,
      rowCirculant_mulVec_cycleNineFourierVec] using h0.symm
  simpa only [r, heval] using nine_mul_apply_eq_sum_eval_circulantPoly r j

private lemma eval_circulantPoly_cycleNineRow_six_three_pow_aux (u z : ℂ)
    (hz9 : z ^ 9 = 1) (hz36 : 1 + z ^ 3 + z ^ 6 = 0) :
    ∀ k : Fin 9,
      (1 : ℂ) * (z ^ (k : ℕ)) ^ 0 + u * (z ^ (k : ℕ)) ^ 1 +
          (z ^ 6 * u) * (z ^ (k : ℕ)) ^ 2 + 1 * (z ^ (k : ℕ)) ^ 3 +
          (z ^ 3 * u) * (z ^ (k : ℕ)) ^ 4 + (z ^ 3 * u) * (z ^ (k : ℕ)) ^ 5 +
          1 * (z ^ (k : ℕ)) ^ 6 + (z ^ 6 * u) * (z ^ (k : ℕ)) ^ 7 +
          u * (z ^ (k : ℕ)) ^ 8 =
        ![3, 3 * u * z ^ 8, 3 * u * z ^ 2, 3, 3 * u * z ^ 5, 3 * u * z ^ 5, 3,
          3 * u * z ^ 2, 3 * u * z ^ 8] k := by
  have hmod : ∀ m : ℕ, z ^ m = z ^ (m % 9) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 9]
    rw [pow_add, pow_mul, hz9, one_pow, one_mul]
  have hterm : ∀ (e a b : ℕ), z ^ e * u * (z ^ a) ^ b = u * z ^ ((e + a * b) % 9) := by
    intro e a b
    rw [← pow_mul, mul_comm (z ^ e) u, mul_assoc, ← pow_add, hmod]
  have hterm0 : ∀ a b : ℕ, (1 : ℂ) * (z ^ a) ^ b = z ^ ((a * b) % 9) := by
    intro a b
    rw [one_mul, ← pow_mul, hmod]
  have hterm1 : ∀ a b : ℕ, u * (z ^ a) ^ b = u * z ^ ((a * b) % 9) := by
    intro a b
    rw [← pow_mul, hmod]
  intro k
  fin_cases k
  · norm_num; linear_combination 2 * u * hz36
  · change (1 : ℂ) * (z ^ 1) ^ 0 + u * (z ^ 1) ^ 1 + (z ^ 6 * u) * (z ^ 1) ^ 2 +
        1 * (z ^ 1) ^ 3 + (z ^ 3 * u) * (z ^ 1) ^ 4 + (z ^ 3 * u) * (z ^ 1) ^ 5 +
        1 * (z ^ 1) ^ 6 + (z ^ 6 * u) * (z ^ 1) ^ 7 + u * (z ^ 1) ^ 8 = 3 * u * z ^ 8
    rw [hterm0 1 0, hterm1 1 1, hterm 6 1 2, hterm0 1 3, hterm 3 1 4, hterm 3 1 5, hterm0 1 6,
      hterm 6 1 7, hterm1 1 8]
    norm_num
    linear_combination (1 + u * z) * hz36
  · change (1 : ℂ) * (z ^ 2) ^ 0 + u * (z ^ 2) ^ 1 + (z ^ 6 * u) * (z ^ 2) ^ 2 +
        1 * (z ^ 2) ^ 3 + (z ^ 3 * u) * (z ^ 2) ^ 4 + (z ^ 3 * u) * (z ^ 2) ^ 5 +
        1 * (z ^ 2) ^ 6 + (z ^ 6 * u) * (z ^ 2) ^ 7 + u * (z ^ 2) ^ 8 = 3 * u * z ^ 2
    rw [hterm0 2 0, hterm1 2 1, hterm 6 2 2, hterm0 2 3, hterm 3 2 4, hterm 3 2 5, hterm0 2 6,
      hterm 6 2 7, hterm1 2 8]
    norm_num
    linear_combination (1 + u * z) * hz36
  · change (1 : ℂ) * (z ^ 3) ^ 0 + u * (z ^ 3) ^ 1 + (z ^ 6 * u) * (z ^ 3) ^ 2 +
        1 * (z ^ 3) ^ 3 + (z ^ 3 * u) * (z ^ 3) ^ 4 + (z ^ 3 * u) * (z ^ 3) ^ 5 +
        1 * (z ^ 3) ^ 6 + (z ^ 6 * u) * (z ^ 3) ^ 7 + u * (z ^ 3) ^ 8 = 3
    rw [hterm0 3 0, hterm1 3 1, hterm 6 3 2, hterm0 3 3, hterm 3 3 4, hterm 3 3 5, hterm0 3 6,
      hterm 6 3 7, hterm1 3 8]
    norm_num
    linear_combination 2 * u * hz36
  · change (1 : ℂ) * (z ^ 4) ^ 0 + u * (z ^ 4) ^ 1 + (z ^ 6 * u) * (z ^ 4) ^ 2 +
        1 * (z ^ 4) ^ 3 + (z ^ 3 * u) * (z ^ 4) ^ 4 + (z ^ 3 * u) * (z ^ 4) ^ 5 +
        1 * (z ^ 4) ^ 6 + (z ^ 6 * u) * (z ^ 4) ^ 7 + u * (z ^ 4) ^ 8 = 3 * u * z ^ 5
    rw [hterm0 4 0, hterm1 4 1, hterm 6 4 2, hterm0 4 3, hterm 3 4 4, hterm 3 4 5, hterm0 4 6,
      hterm 6 4 7, hterm1 4 8]
    norm_num
    linear_combination (1 + u * z) * hz36
  · change (1 : ℂ) * (z ^ 5) ^ 0 + u * (z ^ 5) ^ 1 + (z ^ 6 * u) * (z ^ 5) ^ 2 +
        1 * (z ^ 5) ^ 3 + (z ^ 3 * u) * (z ^ 5) ^ 4 + (z ^ 3 * u) * (z ^ 5) ^ 5 +
        1 * (z ^ 5) ^ 6 + (z ^ 6 * u) * (z ^ 5) ^ 7 + u * (z ^ 5) ^ 8 = 3 * u * z ^ 5
    rw [hterm0 5 0, hterm1 5 1, hterm 6 5 2, hterm0 5 3, hterm 3 5 4, hterm 3 5 5, hterm0 5 6,
      hterm 6 5 7, hterm1 5 8]
    norm_num
    linear_combination (1 + u * z) * hz36
  · change (1 : ℂ) * (z ^ 6) ^ 0 + u * (z ^ 6) ^ 1 + (z ^ 6 * u) * (z ^ 6) ^ 2 +
        1 * (z ^ 6) ^ 3 + (z ^ 3 * u) * (z ^ 6) ^ 4 + (z ^ 3 * u) * (z ^ 6) ^ 5 +
        1 * (z ^ 6) ^ 6 + (z ^ 6 * u) * (z ^ 6) ^ 7 + u * (z ^ 6) ^ 8 = 3
    rw [hterm0 6 0, hterm1 6 1, hterm 6 6 2, hterm0 6 3, hterm 3 6 4, hterm 3 6 5, hterm0 6 6,
      hterm 6 6 7, hterm1 6 8]
    norm_num
    linear_combination 2 * u * hz36
  · change (1 : ℂ) * (z ^ 7) ^ 0 + u * (z ^ 7) ^ 1 + (z ^ 6 * u) * (z ^ 7) ^ 2 +
        1 * (z ^ 7) ^ 3 + (z ^ 3 * u) * (z ^ 7) ^ 4 + (z ^ 3 * u) * (z ^ 7) ^ 5 +
        1 * (z ^ 7) ^ 6 + (z ^ 6 * u) * (z ^ 7) ^ 7 + u * (z ^ 7) ^ 8 = 3 * u * z ^ 2
    rw [hterm0 7 0, hterm1 7 1, hterm 6 7 2, hterm0 7 3, hterm 3 7 4, hterm 3 7 5, hterm0 7 6,
      hterm 6 7 7, hterm1 7 8]
    norm_num
    linear_combination (1 + u * z) * hz36
  · change (1 : ℂ) * (z ^ 8) ^ 0 + u * (z ^ 8) ^ 1 + (z ^ 6 * u) * (z ^ 8) ^ 2 +
        1 * (z ^ 8) ^ 3 + (z ^ 3 * u) * (z ^ 8) ^ 4 + (z ^ 3 * u) * (z ^ 8) ^ 5 +
        1 * (z ^ 8) ^ 6 + (z ^ 6 * u) * (z ^ 8) ^ 7 + u * (z ^ 8) ^ 8 = 3 * u * z ^ 8
    rw [hterm0 8 0, hterm1 8 1, hterm 6 8 2, hterm0 8 3, hterm 3 8 4, hterm 3 8 5, hterm0 8 6,
      hterm 6 8 7, hterm1 8 8]
    norm_num
    linear_combination (1 + u * z) * hz36

/-- Evaluation of `Matrix.circulantPoly` on the candidate row
`![1, u, ζ^6 * u, 1, ζ^3 * u, ζ^3 * u, 1, ζ^6 * u, u]` at every ninth root of unity `ζ ^ k`. -/
theorem eval_circulantPoly_cycleNineRow_six_three_pow (u : ℂ) (k : Fin 9) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]).eval
      (Complex.ninthRootUnity ^ (k : ℕ)) =
      ![3, 3 * u * Complex.ninthRootUnity ^ 8, 3 * u * Complex.ninthRootUnity ^ 2, 3,
        3 * u * Complex.ninthRootUnity ^ 5, 3 * u * Complex.ninthRootUnity ^ 5, 3,
        3 * u * Complex.ninthRootUnity ^ 2, 3 * u * Complex.ninthRootUnity ^ 8] k := by
  rw [Matrix.eval_circulantPoly, Complex.sum_univ_nine]
  exact eval_circulantPoly_cycleNineRow_six_three_pow_aux u Complex.ninthRootUnity
    Complex.ninthRootUnity_pow_nine Complex.one_add_ninthRootUnity_pow_three_add_pow_six k

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^6 * u, 1, ζ^3 * u, ζ^3 * u, 1, ζ^6 * u, u]` at `1` yields `3`. -/
theorem eval_circulantPoly_cycleNineRow_six_three_one (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]).eval 1 = 3 := by
  simpa using eval_circulantPoly_cycleNineRow_six_three_pow u 0

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^6 * u, 1, ζ^3 * u, ζ^3 * u, 1, ζ^6 * u, u]` at `ζ ^ 3` yields `3`. -/
theorem eval_circulantPoly_cycleNineRow_six_three_pow_three (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]).eval
      (Complex.ninthRootUnity ^ 3) = 3 := by
  simpa using eval_circulantPoly_cycleNineRow_six_three_pow u 3

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^6 * u, 1, ζ^3 * u, ζ^3 * u, 1, ζ^6 * u, u]` at `ζ` yields `3 * u * ζ ^ 8`. -/
theorem eval_circulantPoly_cycleNineRow_six_three_ninthRootUnity (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]).eval
      Complex.ninthRootUnity = 3 * u * Complex.ninthRootUnity ^ 8 := by
  simpa using eval_circulantPoly_cycleNineRow_six_three_pow u 1

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^6 * u, 1, ζ^3 * u, ζ^3 * u, 1, ζ^6 * u, u]` at `ζ ^ 2` yields `3 * u * ζ ^ 2`. -/
theorem eval_circulantPoly_cycleNineRow_six_three_sq (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]).eval
      (Complex.ninthRootUnity ^ 2) = 3 * u * Complex.ninthRootUnity ^ 2 := by
  simpa using eval_circulantPoly_cycleNineRow_six_three_pow u 2

/-- Evaluation of `Matrix.circulantPoly` on the conjugate candidate row
`![1, u, ζ^3 * u, 1, ζ^6 * u, ζ^6 * u, 1, ζ^3 * u, u]` at every ninth root of unity `ζ ^ k`. -/
theorem eval_circulantPoly_cycleNineRow_three_six_pow (u : ℂ) (k : Fin 9) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]).eval
      (Complex.ninthRootUnity ^ (k : ℕ)) =
      ![3, 3 * u * Complex.ninthRootUnity, 3 * u * Complex.ninthRootUnity ^ 7, 3,
        3 * u * Complex.ninthRootUnity ^ 4, 3 * u * Complex.ninthRootUnity ^ 4, 3,
        3 * u * Complex.ninthRootUnity ^ 7, 3 * u * Complex.ninthRootUnity] k := by
  have hφ := Complex.one_add_ninthRootUnity_pow_three_add_pow_six
  have hmod := Complex.ninthRootUnity_pow_mod_nine
  have hterm : ∀ (e a b : ℕ), Complex.ninthRootUnity ^ e * u *
      (Complex.ninthRootUnity ^ a) ^ b = u * Complex.ninthRootUnity ^ ((e + a * b) % 9) := by
    intro e a b
    rw [← pow_mul, mul_comm (Complex.ninthRootUnity ^ e) u, mul_assoc, ← pow_add, hmod]
  have hterm0 : ∀ a b : ℕ, (1 : ℂ) * (Complex.ninthRootUnity ^ a) ^ b =
      Complex.ninthRootUnity ^ ((a * b) % 9) := by
    intro a b
    rw [one_mul, ← pow_mul, hmod]
  have hterm1 : ∀ a b : ℕ, u * (Complex.ninthRootUnity ^ a) ^ b =
      u * Complex.ninthRootUnity ^ ((a * b) % 9) := by
    intro a b
    rw [← pow_mul, hmod]
  rw [Matrix.eval_circulantPoly, Complex.sum_univ_nine]
  fin_cases k
  · norm_num; linear_combination 2 * u * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 1) ^ 0 + u * (Complex.ninthRootUnity ^ 1) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 1) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 1) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 1) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 1) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 1) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 1) ^ 7 +
        u * (Complex.ninthRootUnity ^ 1) ^ 8 = 3 * u * Complex.ninthRootUnity
    rw [hterm0 1 0, hterm1 1 1, hterm 3 1 2, hterm0 1 3, hterm 6 1 4, hterm 6 1 5, hterm0 1 6,
      hterm 3 1 7, hterm1 1 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 2) ^ 0 + u * (Complex.ninthRootUnity ^ 2) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 2) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 2) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 2) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 2) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 2) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 2) ^ 7 +
        u * (Complex.ninthRootUnity ^ 2) ^ 8 = 3 * u * Complex.ninthRootUnity ^ 7
    rw [hterm0 2 0, hterm1 2 1, hterm 3 2 2, hterm0 2 3, hterm 6 2 4, hterm 6 2 5, hterm0 2 6,
      hterm 3 2 7, hterm1 2 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 3) ^ 0 + u * (Complex.ninthRootUnity ^ 3) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 3) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 3) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 3) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 3) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 3) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 3) ^ 7 +
        u * (Complex.ninthRootUnity ^ 3) ^ 8 = 3
    rw [hterm0 3 0, hterm1 3 1, hterm 3 3 2, hterm0 3 3, hterm 6 3 4, hterm 6 3 5, hterm0 3 6,
      hterm 3 3 7, hterm1 3 8]
    norm_num
    linear_combination 2 * u * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 4) ^ 0 + u * (Complex.ninthRootUnity ^ 4) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 4) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 4) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 4) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 4) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 4) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 4) ^ 7 +
        u * (Complex.ninthRootUnity ^ 4) ^ 8 = 3 * u * Complex.ninthRootUnity ^ 4
    rw [hterm0 4 0, hterm1 4 1, hterm 3 4 2, hterm0 4 3, hterm 6 4 4, hterm 6 4 5, hterm0 4 6,
      hterm 3 4 7, hterm1 4 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 5) ^ 0 + u * (Complex.ninthRootUnity ^ 5) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 5) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 5) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 5) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 5) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 5) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 5) ^ 7 +
        u * (Complex.ninthRootUnity ^ 5) ^ 8 = 3 * u * Complex.ninthRootUnity ^ 4
    rw [hterm0 5 0, hterm1 5 1, hterm 3 5 2, hterm0 5 3, hterm 6 5 4, hterm 6 5 5, hterm0 5 6,
      hterm 3 5 7, hterm1 5 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 6) ^ 0 + u * (Complex.ninthRootUnity ^ 6) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 6) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 6) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 6) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 6) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 6) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 6) ^ 7 +
        u * (Complex.ninthRootUnity ^ 6) ^ 8 = 3
    rw [hterm0 6 0, hterm1 6 1, hterm 3 6 2, hterm0 6 3, hterm 6 6 4, hterm 6 6 5, hterm0 6 6,
      hterm 3 6 7, hterm1 6 8]
    norm_num
    linear_combination 2 * u * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 7) ^ 0 + u * (Complex.ninthRootUnity ^ 7) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 7) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 7) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 7) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 7) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 7) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 7) ^ 7 +
        u * (Complex.ninthRootUnity ^ 7) ^ 8 = 3 * u * Complex.ninthRootUnity ^ 7
    rw [hterm0 7 0, hterm1 7 1, hterm 3 7 2, hterm0 7 3, hterm 6 7 4, hterm 6 7 5, hterm0 7 6,
      hterm 3 7 7, hterm1 7 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ
  · change (1 : ℂ) * (Complex.ninthRootUnity ^ 8) ^ 0 + u * (Complex.ninthRootUnity ^ 8) ^ 1 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 8) ^ 2 +
        1 * (Complex.ninthRootUnity ^ 8) ^ 3 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 8) ^ 4 +
        (Complex.ninthRootUnity ^ 6 * u) * (Complex.ninthRootUnity ^ 8) ^ 5 +
        1 * (Complex.ninthRootUnity ^ 8) ^ 6 +
        (Complex.ninthRootUnity ^ 3 * u) * (Complex.ninthRootUnity ^ 8) ^ 7 +
        u * (Complex.ninthRootUnity ^ 8) ^ 8 = 3 * u * Complex.ninthRootUnity
    rw [hterm0 8 0, hterm1 8 1, hterm 3 8 2, hterm0 8 3, hterm 6 8 4, hterm 6 8 5, hterm0 8 6,
      hterm 3 8 7, hterm1 8 8]
    norm_num
    linear_combination (1 + u * Complex.ninthRootUnity ^ 2) * hφ

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^3 * u, 1, ζ^6 * u, ζ^6 * u, 1, ζ^3 * u, u]` at `1` yields `3`. -/
theorem eval_circulantPoly_cycleNineRow_three_six_one (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]).eval 1 = 3 := by
  simpa using eval_circulantPoly_cycleNineRow_three_six_pow u 0

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^3 * u, 1, ζ^6 * u, ζ^6 * u, 1, ζ^3 * u, u]` at `ζ ^ 3` yields `3`. -/
theorem eval_circulantPoly_cycleNineRow_three_six_pow_three (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]).eval
      (Complex.ninthRootUnity ^ 3) = 3 := by
  simpa using eval_circulantPoly_cycleNineRow_three_six_pow u 3

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^3 * u, 1, ζ^6 * u, ζ^6 * u, 1, ζ^3 * u, u]` at `ζ` yields `3 * u * ζ`. -/
theorem eval_circulantPoly_cycleNineRow_three_six_ninthRootUnity (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]).eval
      Complex.ninthRootUnity = 3 * u * Complex.ninthRootUnity := by
  simpa using eval_circulantPoly_cycleNineRow_three_six_pow u 1

/-- Evaluating `Matrix.circulantPoly` of
`![1, u, ζ^3 * u, 1, ζ^6 * u, ζ^6 * u, 1, ζ^3 * u, u]` at `ζ ^ 2` yields `3 * u * ζ ^ 7`. -/
theorem eval_circulantPoly_cycleNineRow_three_six_sq (u : ℂ) :
    (Matrix.circulantPoly
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]).eval
      (Complex.ninthRootUnity ^ 2) = 3 * u * Complex.ninthRootUnity ^ 7 := by
  simpa using eval_circulantPoly_cycleNineRow_three_six_pow u 2

/-! ### 4. Spectral Flatness Elimination on `cycleGraph 9` -/

private def spectralPolyP {R : Type*} [CommRing R] (a b c : R) : R :=
  a * b * c + a ^ 2 * b * c + b * c + a * b ^ 2 * c + a * c + a ^ 2 * b ^ 2 * c + c
    + b * c ^ 2 + a ^ 2 * b

private def spectralPolyQ {R : Type*} [CommRing R] (a b c : R) : R :=
  a * b * c + a ^ 2 * b ^ 2 * c ^ 2 + 1 + a ^ 2 * c + b ^ 2 * c + a * b ^ 2 + a * c ^ 2
    + b * c ^ 2 + a ^ 2 * b

private def spectralCertM {R : Type*} [CommRing R] (a b c : R) : R :=
  80 + 4 * c - 19 * c ^ 2 + 56 * b + 60 * b * c + 23 * b * c ^ 2 - 15 * b * c ^ 3
    - 19 * b * c ^ 4 - 34 * b ^ 2 + 68 * b ^ 2 * c + 61 * b ^ 2 * c ^ 2 + 32 * b ^ 2 * c ^ 3
    + 17 * b ^ 3 + 96 * b ^ 3 * c + 51 * b ^ 3 * c ^ 2 - 3 * b ^ 4 - 84 * a + 13 * a * c
    + 136 * a * c ^ 2 - 45 * a * c ^ 3 - 35 * a * c ^ 4 - 52 * a * b + 112 * a * b * c
    - 42 * a * b * c ^ 2 - 25 * a * b * c ^ 3 - 16 * a * b * c ^ 4 + 112 * a * b ^ 2
    + 3 * a * b ^ 2 * c + 9 * a * b ^ 2 * c ^ 2 - 21 * a * b ^ 2 * c ^ 3 + 59 * a * b ^ 3
    + 14 * a * b ^ 3 * c + 16 * a * b ^ 3 * c ^ 2 - 19 * a * b ^ 4 * c + 35 * a ^ 2
    + 77 * a ^ 2 * c - 78 * a ^ 2 * c ^ 2 + 42 * a ^ 2 * c ^ 3 - 10 * a ^ 2 * b
    - 63 * a ^ 2 * b * c + 21 * a ^ 2 * b * c ^ 3 - 112 * a ^ 2 * b ^ 2
    + 45 * a ^ 2 * b ^ 2 * c - 29 * a ^ 2 * b ^ 3 + 22 * a ^ 2 * b ^ 3 * c + 19 * a ^ 3
    + 29 * a ^ 3 * c ^ 3 - 26 * a ^ 3 * b - 80 * a ^ 3 * b * c + 19 * a ^ 4 * c

private def spectralCertM4 {R : Type*} [CommRing R] (a b c : R) : R :=
  -80 * a - 80 * b - 80 * c - 4 * a ^ 2 - 4 * b ^ 2 - 4 * c ^ 2 + 19 * a ^ 3 + 19 * b ^ 3
    + 19 * c ^ 3 - 132 * a * b - 132 * b * c - 132 * a * c - 95 * a * b ^ 2 - 95 * b * c ^ 2
    - 95 * a ^ 2 * c + 18 * a * b ^ 3 + 18 * b * c ^ 3 + 18 * a ^ 3 * c + 19 * a ^ 4 * c
    + 19 * a * b ^ 4 + 19 * b * c ^ 4 - 119 * a ^ 2 * b - 119 * b ^ 2 * c - 119 * a * c ^ 2
    - 170 * a ^ 2 * b ^ 2 - 170 * b ^ 2 * c ^ 2 - 170 * a ^ 2 * c ^ 2 - 51 * a ^ 2 * b ^ 3
    - 51 * b ^ 2 * c ^ 3 - 51 * a ^ 3 * c ^ 2 + 64 * a ^ 3 * b + 64 * b ^ 3 * c
    + 64 * a * c ^ 3 + 81 * a ^ 2 * b ^ 2 * c ^ 2

private lemma spectral_nullstellensatz_identity {R : Type*} [CommRing R] (a b c : R) :
    81 * (a * b * c) ^ 3 * (a * b * c - 1) =
      spectralCertM a b c * spectralPolyP a b c +
        spectralCertM b c a * spectralPolyP b c a +
        spectralCertM c a b * spectralPolyP c a b +
        spectralCertM4 a b c * spectralPolyQ a b c := by
  dsimp [spectralCertM, spectralCertM4, spectralPolyP, spectralPolyQ]
  ring

private lemma ninthRootUnity_pow_nine_sub_comm (j k : Fin 9) :
    (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) =
      (Complex.ninthRootUnity ^ (9 - k.val)) ^ (j : ℕ) := by
  have hj := j.isLt
  have hk := k.isLt
  have hne : (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ Complex.ninthRootUnity_ne_zero)
  have h1 : (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) *
      (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ) = 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add,
      show (9 - j.val) * k.val + k.val * j.val = 9 * k.val by
        have h9 : 9 - j.val + j.val = 9 := by omega
        calc (9 - j.val) * k.val + k.val * j.val
            = (9 - j.val + j.val) * k.val := by ring
          _ = 9 * k.val := by rw [h9],
      pow_mul, Complex.ninthRootUnity_pow_nine, one_pow]
  have h2 : (Complex.ninthRootUnity ^ (9 - k.val)) ^ (j : ℕ) *
      (Complex.ninthRootUnity ^ (k : ℕ)) ^ (j : ℕ) = 1 := by
    rw [← mul_pow, ← pow_add, show 9 - k.val + k.val = 9 by omega,
      Complex.ninthRootUnity_pow_nine, one_pow]
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma star_ninthRootUnity_pow_nine_sub (j : Fin 9) :
    star (Complex.ninthRootUnity ^ (9 - j.val)) = Complex.ninthRootUnity ^ j.val := by
  have hj := j.isLt
  have hne : Complex.ninthRootUnity ^ (9 - j.val) ≠ 0 :=
    pow_ne_zero _ Complex.ninthRootUnity_ne_zero
  have h1 : Complex.ninthRootUnity ^ (9 - j.val) *
      star (Complex.ninthRootUnity ^ (9 - j.val)) = 1 := by
    rw [_root_.Complex.star_def, _root_.Complex.mul_conj, _root_.Complex.ofReal_eq_one,
      _root_.Complex.normSq_eq_norm_sq, norm_pow, Complex.norm_ninthRootUnity, one_pow, one_pow]
  have h2 : Complex.ninthRootUnity ^ (9 - j.val) * Complex.ninthRootUnity ^ j.val = 1 := by
    rw [← pow_add, show 9 - j.val + j.val = 9 by omega, Complex.ninthRootUnity_pow_nine]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_shift_mul_star_eq_zero_of_norm_sq_eq_nine {d : Fin 9 → ℂ}
    (hflat : ∀ j : Fin 9,
      (∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)) *
        star (∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)) = 9)
    {s : Fin 9} (hs : s ≠ 0) :
    ∑ l : Fin 9, d (l + s) * star (d l) = 0 := by
  let Z : Fin 9 → ℂ := fun j ↦
    ∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)
  have hlhs : ∑ j : Fin 9, Z j * star (Z j) * (Complex.ninthRootUnity ^ s.val) ^ j.val = 0 := by
    have hZ : ∀ j : Fin 9, Z j * star (Z j) = 9 := hflat
    simp_rw [hZ, ← Finset.mul_sum, Complex.sum_ninthRootUnity_pow]
    have hndvd : ¬ 9 ∣ s.val := by
      have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
      have hslt := s.isLt
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), mul_zero]
  have hrhs : ∑ j : Fin 9, Z j * star (Z j) * (Complex.ninthRootUnity ^ s.val) ^ j.val =
      9 * ∑ l : Fin 9, d (l + s) * star (d l) := by
    have hexpand : ∀ j : Fin 9,
        Z j * star (Z j) * (Complex.ninthRootUnity ^ s.val) ^ j.val =
          ∑ k : Fin 9, ∑ l : Fin 9, d k * star (d l) *
            (Complex.ninthRootUnity ^ ((9 - k.val) + l.val + s.val)) ^ j.val := by
      intro j
      dsimp [Z]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) *
          (star (d l * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (l : ℕ))) *
          (Complex.ninthRootUnity ^ s.val) ^ j.val = _
      rw [star_mul, star_pow, star_ninthRootUnity_pow_nine_sub j,
        ninthRootUnity_pow_nine_sub_comm j k]
      have hpow : (Complex.ninthRootUnity ^ (9 - k.val)) ^ j.val *
          (Complex.ninthRootUnity ^ j.val) ^ l.val *
          (Complex.ninthRootUnity ^ s.val) ^ j.val =
          (Complex.ninthRootUnity ^ ((9 - k.val) + l.val + s.val)) ^ j.val := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
      calc d k * (Complex.ninthRootUnity ^ (9 - k.val)) ^ j.val *
            ((Complex.ninthRootUnity ^ j.val) ^ l.val * star (d l)) *
            (Complex.ninthRootUnity ^ s.val) ^ j.val
          = d k * star (d l) * ((Complex.ninthRootUnity ^ (9 - k.val)) ^ j.val *
              (Complex.ninthRootUnity ^ j.val) ^ l.val *
              (Complex.ninthRootUnity ^ s.val) ^ j.val) := by ring
        _ = d k * star (d l) *
            (Complex.ninthRootUnity ^ ((9 - k.val) + l.val + s.val)) ^ j.val := by rw [hpow]
    simp_rw [hexpand]
    have hswap : ∀ j : Fin 9,
        (∑ k : Fin 9, ∑ l : Fin 9, d k * star (d l) *
          (Complex.ninthRootUnity ^ ((9 - k.val) + l.val + s.val)) ^ j.val) =
        ∑ l : Fin 9, ∑ k : Fin 9, d k * star (d l) *
          (Complex.ninthRootUnity ^ ((9 - k.val) + l.val + s.val)) ^ j.val :=
      fun j ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun j _ ↦ hswap j, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Complex.sum_ninthRootUnity_pow]
    rw [Finset.sum_eq_single (l + s)]
    · have hdvd : 9 ∣ (9 - (l + s).val) + l.val + s.val := by
        rw [Fin.val_add]
        have hl := l.isLt
        have hslt := s.isLt
        by_cases hlt : l.val + s.val < 9
        · rw [Nat.mod_eq_of_lt hlt]
          exact ⟨1, by omega⟩
        · have hmod : (l.val + s.val) % 9 = l.val + s.val - 9 := by omega
          rw [hmod]
          exact ⟨2, by omega⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
      ring
    · intro k _ hkl
      have hndvd : ¬ 9 ∣ (9 - k.val) + l.val + s.val := by
        have hkne : k.val ≠ (l.val + s.val) % 9 := fun h ↦
          hkl (Fin.ext (h.trans (Fin.val_add l s).symm))
        have hk := k.isLt
        have hl := l.isLt
        have hslt := s.isLt
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hlhs] at hrhs
  exact (mul_eq_zero.mp hrhs.symm).resolve_left (by norm_num)

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h1 : z * star z = 1 := by
    rw [_root_.Complex.star_def, _root_.Complex.mul_conj, _root_.Complex.ofReal_eq_one,
      _root_.Complex.normSq_eq_norm_sq, hz, one_pow]
  exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)

private lemma unit_roots_cubic_cases {y₁ y₂ y₃ : ℂ}
    (hy₁ : ‖y₁‖ = 1) (hy₂ : ‖y₂‖ = 1) (hy₃ : ‖y₃‖ = 1)
    (hP₁ : spectralPolyP y₁ y₂ y₃ = 0)
    (hP₂ : spectralPolyP y₂ y₃ y₁ = 0)
    (hP₃ : spectralPolyP y₃ y₁ y₂ = 0)
    (hQ : spectralPolyQ y₁ y₂ y₃ = 0) :
    (y₂ = y₁ * Complex.ninthRootUnity ^ 3 ∧ y₃ = y₁ * Complex.ninthRootUnity ^ 6) ∨
      (y₂ = y₁ * Complex.ninthRootUnity ^ 6 ∧ y₃ = y₁ * Complex.ninthRootUnity ^ 3) := by
  have hy₁_ne : y₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₁]; exact one_ne_zero)
  have hy₂_ne : y₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₂]; exact one_ne_zero)
  have hy₃_ne : y₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₃]; exact one_ne_zero)
  have hnull := spectral_nullstellensatz_identity y₁ y₂ y₃
  rw [hP₁, hP₂, hP₃, hQ] at hnull
  simp only [mul_zero, add_zero] at hnull
  have hw_ne : 81 * (y₁ * y₂ * y₃) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero hy₁_ne hy₂_ne) hy₃_ne))
  have hw1 : y₁ * y₂ * y₃ = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hw_ne)
  have hsy₁ : star y₁ = y₂ * y₃ := by
    rw [star_eq_inv_of_norm_eq_one hy₁]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hw1)
  have hsy₂ : star y₂ = y₁ * y₃ := by
    rw [star_eq_inv_of_norm_eq_one hy₂]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hw1)
  have hsy₃ : star y₃ = y₁ * y₂ := by
    rw [star_eq_inv_of_norm_eq_one hy₃]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hw1)
  have hnorm_sum : (y₁ + y₂ + y₃) * star (y₁ + y₂ + y₃) = 0 := by
    rw [star_add, star_add, hsy₁, hsy₂, hsy₃]
    have hQ' : y₁ * y₂ * y₃ + y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 + 1 + y₁ ^ 2 * y₃ + y₂ ^ 2 * y₃ +
        y₁ * y₂ ^ 2 + y₁ * y₃ ^ 2 + y₂ * y₃ ^ 2 + y₁ ^ 2 * y₂ = 0 := hQ
    calc (y₁ + y₂ + y₃) * (y₂ * y₃ + y₁ * y₃ + y₁ * y₂)
        = (y₁ * y₂ * y₃ + y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 + 1 + y₁ ^ 2 * y₃ + y₂ ^ 2 * y₃ +
            y₁ * y₂ ^ 2 + y₁ * y₃ ^ 2 + y₂ * y₃ ^ 2 + y₁ ^ 2 * y₂) -
            (y₁ * y₂ * y₃ - 1) * (y₁ * y₂ * y₃ + 1) +
            2 * (y₁ * y₂ * y₃ - 1) := by ring
      _ = 0 := by rw [hQ', hw1]; ring
  have hsum : y₁ + y₂ + y₃ = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_zero,
      Complex.normSq_eq_zero] at hnorm_sum
    exact hnorm_sum
  have hsym2 : y₁ * y₂ + y₂ * y₃ + y₃ * y₁ = 0 := by
    have hconj : star (y₁ + y₂ + y₃) = 0 := by rw [hsum, star_zero]
    rw [star_add, star_add, hsy₁, hsy₂, hsy₃] at hconj
    linear_combination hconj
  have hy₁_cu : y₁ ^ 3 = 1 := by
    have h0 : y₁ ^ 3 - 1 = 0 := by
      linear_combination y₁ ^ 2 * hsum - y₁ * hsym2 + hw1
    exact sub_eq_zero.mp h0
  let r : ℂ := y₂ * y₁ ^ 2
  have hy₂_eq : y₂ = y₁ * r := by
    dsimp [r]
    linear_combination -y₂ * hy₁_cu
  have hquad : (r - Complex.ninthRootUnity ^ 3) * (r - Complex.ninthRootUnity ^ 6) = 0 := by
    have hsum_r : r ^ 2 + r + 1 = 0 := by
      dsimp [r]
      calc (y₂ * y₁ ^ 2) ^ 2 + y₂ * y₁ ^ 2 + 1
          = y₁ ^ 4 * ((y₁ + y₂) * (y₁ + y₂ + y₃) - (y₁ * y₂ + y₂ * y₃ + y₃ * y₁)) -
              (y₁ ^ 3 + y₂ * y₁ ^ 2 + 1) * (y₁ ^ 3 - 1) := by ring
        _ = 0 := by rw [hsum, hsym2, hy₁_cu]; ring
    have hφ := Complex.one_add_ninthRootUnity_pow_three_add_pow_six
    have h9 := Complex.ninthRootUnity_pow_nine
    calc (r - Complex.ninthRootUnity ^ 3) * (r - Complex.ninthRootUnity ^ 6)
        = (r ^ 2 + r + 1) - r * (1 + Complex.ninthRootUnity ^ 3 + Complex.ninthRootUnity ^ 6) +
            (Complex.ninthRootUnity ^ 9 - 1) := by ring
      _ = 0 := by rw [hsum_r, hφ, h9]; ring
  rcases mul_eq_zero.mp hquad with hr3 | hr6
  · left
    have hr : r = Complex.ninthRootUnity ^ 3 := sub_eq_zero.mp hr3
    have hy₂' : y₂ = y₁ * Complex.ninthRootUnity ^ 3 := by rw [hy₂_eq, hr]
    refine ⟨hy₂', ?_⟩
    linear_combination hsum - hy₂' - y₁ * Complex.one_add_ninthRootUnity_pow_three_add_pow_six
  · right
    have hr : r = Complex.ninthRootUnity ^ 6 := sub_eq_zero.mp hr6
    have hy₂' : y₂ = y₁ * Complex.ninthRootUnity ^ 6 := by rw [hy₂_eq, hr]
    refine ⟨hy₂', ?_⟩
    linear_combination hsum - hy₂' - y₁ * Complex.one_add_ninthRootUnity_pow_three_add_pow_six

/-- **Spectral flatness reduction on `cycleGraph 9`**: if `cycleGraph 9` exhibits uniform mixing
at time `t`, then normalizing `j ↦ 3 * (cycleGraph 9).quantumWalk t 0 j` produces one of the two
conjugate Sabeti symmetric first-row templates parameterized by a unit-modulus complex number `u`.
-/
theorem normalizedRow_quantumWalk_cycleGraph_nine_cases {t : ℝ}
    (hmix : (_root_.SimpleGraph.cycleGraph 9).HasUniformMixingAt t) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (Matrix.normalizedRow
          (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j) =
        ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
          Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u] ∨
       Matrix.normalizedRow
          (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j) =
        ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
          Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]) := by
  let y₁ : ℂ := _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 1 : ℂ) + 1))
  let y₂ : ℂ := _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 2 : ℂ) + 1))
  let y₃ : ℂ := _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 4 : ℂ) + 1))
  let w : ℂ := _root_.Complex.exp (3 * _root_.Complex.I * (t : ℂ))
  have hnorm_exp : ∀ θ : ℝ, ‖_root_.Complex.exp (_root_.Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [mul_comm, _root_.Complex.norm_exp_ofReal_mul_I]
  have hy₁_norm : ‖y₁‖ = 1 := by
    change ‖_root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 1 : ℂ) + 1))‖ = 1
    rw [show _root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 1 : ℂ) + 1) =
      _root_.Complex.I * ((t * (cycleNineEigenvalue 1 + 1) : ℝ) : ℂ) by push_cast; ring]
    exact hnorm_exp _
  have hy₂_norm : ‖y₂‖ = 1 := by
    change ‖_root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 2 : ℂ) + 1))‖ = 1
    rw [show _root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 2 : ℂ) + 1) =
      _root_.Complex.I * ((t * (cycleNineEigenvalue 2 + 1) : ℝ) : ℂ) by push_cast; ring]
    exact hnorm_exp _
  have hy₃_norm : ‖y₃‖ = 1 := by
    change ‖_root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 4 : ℂ) + 1))‖ = 1
    rw [show _root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 4 : ℂ) + 1) =
      _root_.Complex.I * ((t * (cycleNineEigenvalue 4 + 1) : ℝ) : ℂ) by push_cast; ring]
    exact hnorm_exp _
  have hw_eq : w = y₁ * y₂ * y₃ := by
    change _root_.Complex.exp (3 * _root_.Complex.I * (t : ℂ)) =
      _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 1 : ℂ) + 1)) *
      _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 2 : ℂ) + 1)) *
      _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 4 : ℂ) + 1))
    rw [← _root_.Complex.exp_add, ← _root_.Complex.exp_add]
    congr 1
    have hsum : (cycleNineEigenvalue 1 : ℂ) + (cycleNineEigenvalue 2 : ℂ) +
        (cycleNineEigenvalue 4 : ℂ) = 0 := by
      exact_mod_cast cycleNineEigenvalue_one_add_two_add_four
    calc (3 : ℂ) * _root_.Complex.I * (t : ℂ)
        = _root_.Complex.I * (t : ℂ) * (3 + ((cycleNineEigenvalue 1 : ℂ) +
            (cycleNineEigenvalue 2 : ℂ) + (cycleNineEigenvalue 4 : ℂ))) := by
          rw [hsum]; ring
      _ = _ := by ring
  have hy₁_ne : y₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₁_norm]; exact one_ne_zero)
  have hy₂_ne : y₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₂_norm]; exact one_ne_zero)
  have hy₃_ne : y₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₃_norm]; exact one_ne_zero)
  let d : Fin 9 → ℂ := ![w, y₁, y₂, 1, y₃, y₃, 1, y₂, y₁]
  have hd_eq : ∀ k : Fin 9,
      d k = _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) := by
    intro k
    rw [← _root_.Complex.exp_add,
      show _root_.Complex.I * (t : ℂ) +
          _root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ) =
        _root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue k : ℂ) + 1) by ring]
    fin_cases k
    · change w = _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 0 : ℂ) + 1))
      rw [cycleNineEigenvalue_zero]
      dsimp [w]; congr 1; ring
    · rfl
    · rfl
    · change (1 : ℂ) =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 3 : ℂ) + 1))
      rw [cycleNineEigenvalue_three]
      norm_num
    · rfl
    · change y₃ =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 5 : ℂ) + 1))
      have h5 : cycleNineEigenvalue 5 = cycleNineEigenvalue 4 := by
        simpa [show (-4 : Fin 9) = 5 by decide] using cycleNineEigenvalue_neg 4
      rw [h5]
    · change (1 : ℂ) =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 6 : ℂ) + 1))
      have h6 : cycleNineEigenvalue 6 = cycleNineEigenvalue 3 := by
        simpa [show (-3 : Fin 9) = 6 by decide] using cycleNineEigenvalue_neg 3
      rw [h6, cycleNineEigenvalue_three]
      norm_num
    · change y₂ =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 7 : ℂ) + 1))
      have h7 : cycleNineEigenvalue 7 = cycleNineEigenvalue 2 := by
        simpa [show (-2 : Fin 9) = 7 by decide] using cycleNineEigenvalue_neg 2
      rw [h7]
    · change y₁ =
        _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * ((cycleNineEigenvalue 8 : ℂ) + 1))
      have h8 : cycleNineEigenvalue 8 = cycleNineEigenvalue 1 := by
        simpa [show (-1 : Fin 9) = 8 by decide] using cycleNineEigenvalue_neg 1
      rw [h8]
  have hZ_eq : ∀ j : Fin 9,
      ∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) =
        9 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
          (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j := by
    intro j
    calc ∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)
        = _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
            ∑ k : Fin 9,
              _root_.Complex.exp (_root_.Complex.I * (t : ℂ) * (cycleNineEigenvalue k : ℂ)) *
                (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hd_eq k]; ring
      _ = _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
            (9 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j) := by
          rw [← nine_mul_quantumWalk_cycleGraph_nine_zero_apply]
      _ = 9 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
            (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j := by ring
  have hflat : ∀ j : Fin 9,
      (∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)) *
        star (∑ k : Fin 9, d k * (Complex.ninthRootUnity ^ (9 - j.val)) ^ (k : ℕ)) = 9 := by
    intro j
    rw [hZ_eq j, _root_.Complex.star_def, _root_.Complex.mul_conj,
      _root_.Complex.normSq_eq_norm_sq]
    have hnsq : ‖9 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
        (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j‖ ^ 2 = 9 := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hnorm_exp t, hmix.norm_sq_eq 0 j, Fintype.card_fin]
      norm_num
    exact_mod_cast hnsq
  have hstar_y₁ : star y₁ = y₁⁻¹ := star_eq_inv_of_norm_eq_one hy₁_norm
  have hstar_y₂ : star y₂ = y₂⁻¹ := star_eq_inv_of_norm_eq_one hy₂_norm
  have hstar_y₃ : star y₃ = y₃⁻¹ := star_eq_inv_of_norm_eq_one hy₃_norm
  have hw_norm : ‖w‖ = 1 := by
    rw [hw_eq, norm_mul, norm_mul, hy₁_norm, hy₂_norm, hy₃_norm, mul_one, mul_one]
  have hstar_w : star w = (y₁ * y₂ * y₃)⁻¹ := by
    rw [star_eq_inv_of_norm_eq_one hw_norm, hw_eq]
  have hP₁ : spectralPolyP y₁ y₂ y₃ = 0 := by
    have hs := sum_shift_mul_star_eq_zero_of_norm_sq_eq_nine hflat (s := 4) (by decide)
    have hmul : y₁ * y₂ * y₃ * ∑ l : Fin 9, d (l + 4) * star (d l) =
        spectralPolyP y₁ y₂ y₃ := by
      rw [Complex.sum_univ_nine]
      change y₁ * y₂ * y₃ * (y₃ * star w + y₃ * star y₁ + 1 * star y₂ + y₂ * star 1 +
        y₁ * star y₃ + w * star y₃ + y₁ * star 1 + y₂ * star y₂ + 1 * star y₁) =
        spectralPolyP y₁ y₂ y₃
      rw [star_one, hstar_y₁, hstar_y₂, hstar_y₃, hstar_w, hw_eq]
      dsimp [spectralPolyP]
      field_simp [hy₁_ne, hy₂_ne, hy₃_ne]
      ring
    rw [hs, mul_zero] at hmul
    exact hmul.symm
  have hP₂ : spectralPolyP y₂ y₃ y₁ = 0 := by
    have hs := sum_shift_mul_star_eq_zero_of_norm_sq_eq_nine hflat (s := 1) (by decide)
    have hmul : y₁ * y₂ * y₃ * ∑ l : Fin 9, d (l + 1) * star (d l) =
        spectralPolyP y₂ y₃ y₁ := by
      rw [Complex.sum_univ_nine]
      change y₁ * y₂ * y₃ * (y₁ * star w + y₂ * star y₁ + 1 * star y₂ + y₃ * star 1 +
        y₃ * star y₃ + 1 * star y₃ + y₂ * star 1 + y₁ * star y₂ + w * star y₁) =
        spectralPolyP y₂ y₃ y₁
      rw [star_one, hstar_y₁, hstar_y₂, hstar_y₃, hstar_w, hw_eq]
      dsimp [spectralPolyP]
      field_simp [hy₁_ne, hy₂_ne, hy₃_ne]
      ring
    rw [hs, mul_zero] at hmul
    exact hmul.symm
  have hP₃ : spectralPolyP y₃ y₁ y₂ = 0 := by
    have hs := sum_shift_mul_star_eq_zero_of_norm_sq_eq_nine hflat (s := 2) (by decide)
    have hmul : y₁ * y₂ * y₃ * ∑ l : Fin 9, d (l + 2) * star (d l) =
        spectralPolyP y₃ y₁ y₂ := by
      rw [Complex.sum_univ_nine]
      change y₁ * y₂ * y₃ * (y₂ * star w + 1 * star y₁ + y₃ * star y₂ + y₃ * star 1 +
        1 * star y₃ + y₂ * star y₃ + y₁ * star 1 + w * star y₂ + y₁ * star y₁) =
        spectralPolyP y₃ y₁ y₂
      rw [star_one, hstar_y₁, hstar_y₂, hstar_y₃, hstar_w, hw_eq]
      dsimp [spectralPolyP]
      field_simp [hy₁_ne, hy₂_ne, hy₃_ne]
      ring
    rw [hs, mul_zero] at hmul
    exact hmul.symm
  have hQ : spectralPolyQ y₁ y₂ y₃ = 0 := by
    have hs := sum_shift_mul_star_eq_zero_of_norm_sq_eq_nine hflat (s := 3) (by decide)
    have hmul : y₁ * y₂ * y₃ * ∑ l : Fin 9, d (l + 3) * star (d l) =
        spectralPolyQ y₁ y₂ y₃ := by
      rw [Complex.sum_univ_nine]
      change y₁ * y₂ * y₃ * (1 * star w + y₃ * star y₁ + y₃ * star y₂ + 1 * star 1 +
        y₂ * star y₃ + y₁ * star y₃ + w * star 1 + y₁ * star y₂ + y₂ * star y₁) =
        spectralPolyQ y₁ y₂ y₃
      rw [star_one, hstar_y₁, hstar_y₂, hstar_y₃, hstar_w, hw_eq]
      dsimp [spectralPolyQ]
      field_simp [hy₁_ne, hy₂_ne, hy₃_ne]
      ring
    rw [hs, mul_zero] at hmul
    exact hmul.symm
  rcases unit_roots_cubic_cases hy₁_norm hy₂_norm hy₃_norm hP₁ hP₂ hP₃ hQ with
      ⟨hy₂_eq, hy₃_eq⟩ | ⟨hy₂_eq, hy₃_eq⟩
  · let u : ℂ := y₁ * Complex.ninthRootUnity
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_mul, hy₁_norm, Complex.norm_ninthRootUnity, mul_one]
    let a₁ : Fin 9 → ℂ :=
      ![1, u, Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u,
        Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u, u]
    have hw1 : w = 1 := by
      have hnull := spectral_nullstellensatz_identity y₁ y₂ y₃
      rw [hP₁, hP₂, hP₃, hQ] at hnull
      simp only [mul_zero, add_zero] at hnull
      have hw_ne : 81 * (y₁ * y₂ * y₃) ^ 3 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero hy₁_ne hy₂_ne) hy₃_ne))
      rw [hw_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hw_ne)
    have heval : ∀ k : Fin 9,
        (Matrix.circulantPoly a₁).eval (Complex.ninthRootUnity ^ (k : ℕ)) = 3 * d k := by
      intro k
      rw [eval_circulantPoly_cycleNineRow_six_three_pow]
      have hu8 : 3 * u * Complex.ninthRootUnity ^ 8 = 3 * y₁ := by
        dsimp [u]
        linear_combination 3 * y₁ * Complex.ninthRootUnity_pow_nine
      have hu2 : 3 * u * Complex.ninthRootUnity ^ 2 = 3 * y₂ := by
        dsimp [u]; rw [hy₂_eq]; ring
      have hu5 : 3 * u * Complex.ninthRootUnity ^ 5 = 3 * y₃ := by
        dsimp [u]; rw [hy₃_eq]; ring
      fin_cases k <;> simp [d, hw1, hu8, hu2, hu5]
    have ha₁_eq : ∀ j : Fin 9,
        a₁ j = 3 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
          (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j := by
      intro j
      have h9 := nine_mul_apply_eq_sum_eval_circulantPoly a₁ j
      simp_rw [heval, mul_assoc, ← Finset.mul_sum, hZ_eq j] at h9
      linear_combination (1 / 9 : ℂ) * h9
    refine ⟨u, hu_norm, Or.inl ?_⟩
    ext j
    rw [Matrix.normalizedRow_apply]
    have hexp_ne : _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) ≠ 0 :=
      _root_.Complex.exp_ne_zero _
    have hrow : ∀ l : Fin 9,
        3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 l =
          a₁ l / _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) :=
      fun l ↦ eq_div_of_mul_eq hexp_ne (by linear_combination (ha₁_eq l).symm)
    rw [hrow j, hrow 0]
    have ha₁0 : a₁ 0 = 1 := rfl
    rw [ha₁0]
    field_simp [hexp_ne]
    rfl
  · let u : ℂ := y₁ * Complex.ninthRootUnity ^ 8
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_mul, norm_pow, hy₁_norm, Complex.norm_ninthRootUnity, one_pow, mul_one]
    let a₂ : Fin 9 → ℂ :=
      ![1, u, Complex.ninthRootUnity ^ 3 * u, 1, Complex.ninthRootUnity ^ 6 * u,
        Complex.ninthRootUnity ^ 6 * u, 1, Complex.ninthRootUnity ^ 3 * u, u]
    have hw1 : w = 1 := by
      have hnull := spectral_nullstellensatz_identity y₁ y₂ y₃
      rw [hP₁, hP₂, hP₃, hQ] at hnull
      simp only [mul_zero, add_zero] at hnull
      have hw_ne : 81 * (y₁ * y₂ * y₃) ^ 3 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero hy₁_ne hy₂_ne) hy₃_ne))
      rw [hw_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hw_ne)
    have heval : ∀ k : Fin 9,
        (Matrix.circulantPoly a₂).eval (Complex.ninthRootUnity ^ (k : ℕ)) = 3 * d k := by
      intro k
      rw [eval_circulantPoly_cycleNineRow_three_six_pow]
      have hu1 : 3 * u * Complex.ninthRootUnity = 3 * y₁ := by
        dsimp [u]
        linear_combination 3 * y₁ * Complex.ninthRootUnity_pow_nine
      have hu7 : 3 * u * Complex.ninthRootUnity ^ 7 = 3 * y₂ := by
        dsimp [u]; rw [hy₂_eq]
        linear_combination 3 * y₁ * Complex.ninthRootUnity ^ 6 * Complex.ninthRootUnity_pow_nine
      have hu4 : 3 * u * Complex.ninthRootUnity ^ 4 = 3 * y₃ := by
        dsimp [u]; rw [hy₃_eq]
        linear_combination 3 * y₁ * Complex.ninthRootUnity ^ 3 * Complex.ninthRootUnity_pow_nine
      fin_cases k <;> simp [d, hw1, hu1, hu7, hu4]
    have ha₂_eq : ∀ j : Fin 9,
        a₂ j = 3 * _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) *
          (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j := by
      intro j
      have h9 := nine_mul_apply_eq_sum_eval_circulantPoly a₂ j
      simp_rw [heval, mul_assoc, ← Finset.mul_sum, hZ_eq j] at h9
      linear_combination (1 / 9 : ℂ) * h9
    refine ⟨u, hu_norm, Or.inr ?_⟩
    ext j
    rw [Matrix.normalizedRow_apply]
    have hexp_ne : _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) ≠ 0 :=
      _root_.Complex.exp_ne_zero _
    have hrow : ∀ l : Fin 9,
        3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 l =
          a₂ l / _root_.Complex.exp (_root_.Complex.I * (t : ℂ)) :=
      fun l ↦ eq_div_of_mul_eq hexp_ne (by linear_combination (ha₂_eq l).symm)
    rw [hrow j, hrow 0]
    have ha₂0 : a₂ 0 = 1 := rfl
    rw [ha₂0]
    field_simp [hexp_ne]
    rfl

end SimpleGraph

end Papers.arxiv_2607_28345
