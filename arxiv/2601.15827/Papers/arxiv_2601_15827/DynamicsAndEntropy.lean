module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2601_15827.Preliminaries
public import Papers.arxiv_2601_15827.ToralCovering

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Translation Conjugacy and Topological Entropy of Affine Toral Automorphisms

This module formalizes the topological conjugacy and topological entropy results in Section 4
(before Subsection 4.2) of *Reversibility and symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`):

- **Translation conjugacy and non-conjugacy**: when `1` is not an eigenvalue of
  `A : GL (Fin 2) ℤ`, `affineTorusMap (mkAff A b)` and `matAct A.val` are topologically conjugate
  via a translation (`Homeomorph.addRight v`). Conversely, the parabolic shear `!![1, 1; 0, 1]`
  (`nonConjugateShearMat`) with irrational vertical shift `(0, α)` (or any nonzero vertical shift)
  is not topologically conjugate to its linear part.
- **Topological entropy of affine toral automorphisms**: for every `A : GL (Fin 2) ℤ` and
  `a : Torus2`, `coverEntropy (matAct A.val) Set.univ = coverEntropy (affineTorusMap (mkAff A a))
  Set.univ`, and both vanish whenever `1` is an eigenvalue of `A`.

## Main declarations

* `Papers.arxiv_2601_15827.matAct_eq_affineTorusMap_zero`,
  `Papers.arxiv_2601_15827.isTopologicalConjugacy_addRight_affineTorusMap`,
  `Papers.arxiv_2601_15827.isTopologicalConjugacy_addRight_of_fixedPt`
* `Papers.arxiv_2601_15827.exists_translation_isTopologicalConjugacy_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.exists_translation_isTopologicalConjugacy_affine_linear`,
  `Papers.arxiv_2601_15827.isTopologicallyConjugate_affine_linear_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.isTopologicallyConjugate_affine_linear`
* `Papers.arxiv_2601_15827.nonConjugateShearMat`,
  `Papers.arxiv_2601_15827.nonConjugateShearMat_def`,
  `Papers.arxiv_2601_15827.nonConjugateShearMat_val`,
  `Papers.arxiv_2601_15827.nonConjugateShearMat_det`,
  `Papers.arxiv_2601_15827.nonConjugateShearMat_one_eigenvalue`,
  `Papers.arxiv_2601_15827.not_isTopologicallyConjugate_shear_of_snd_ne_zero`,
  `Papers.arxiv_2601_15827.not_isTopologicallyConjugate_shear_irrational`,
  `Papers.arxiv_2601_15827.not_isTopologicallyConjugate_shear_irrational_symm`
* `Papers.arxiv_2601_15827.coverEntropy_eq_of_isTopologicallyConjugate`,
  `Papers.arxiv_2601_15827.coverEntropy_affine_eq_linear_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero`,
  `Papers.arxiv_2601_15827.coverEntropy_linear_eq_zero_of_det_sub_one_eq_zero`,
  `Papers.arxiv_2601_15827.coverEntropy_affine_eq_linear`,
  `Papers.arxiv_2601_15827.coverEntropy_affine_eq_linear_of_one_eigenvalue`

## Source correspondence

* `main.tex` (Section 4, before Subsection 4.2):
  - `\label{topological conjugacy}` (Definition 4.2): `Homeomorph.IsTopologicalConjugacy`,
    `Dynamics.IsTopologicallyConjugate` (from `PaperLib.Topology.Homeomorph.Conjugacy`).
  - `\label{conjugacy}` (Proposition 4.3):
    `exists_translation_isTopologicalConjugacy_affine_linear`,
    `isTopologicallyConjugate_affine_linear`.
  - Remark after Proposition 4.3: `nonConjugateShearMat`,
    `not_isTopologicallyConjugate_shear_of_snd_ne_zero`,
    `not_isTopologicallyConjugate_shear_irrational`.
  - `\label{top entrpy}` (Theorem 4.4, `main.tex:438-504`): `coverEntropy_affine_eq_linear`,
    `coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero`,
    `coverEntropy_linear_eq_zero_of_det_sub_one_eq_zero`,
    `coverEntropy_affine_eq_linear_of_one_eigenvalue`.

## Formalization Notes

In the source proof of Proposition `\ref{conjugacy}` (`main.tex:404-407`), the equation
$\bar{v} = A\bar{v} + \overline{b}$ has $|\det(A - I)|$ solutions in $\mathbb{T}^2$ (not a unique
solution in $\mathbb{T}^2$ when $|\det(A - I)| > 1$, e.g. $A = -I, \overline{b} = 0$), and when
$\bar{v} = A\bar{v} + \overline{b}$, it is $\bar{x} \mapsto \bar{x} - \bar{v}$ that conjugates
$f_{A,\overline{b}}$ to $f_A$ (equivalently $\bar{x} \mapsto \bar{x} + \bar{v}$ conjugates $f_A$
to $f_{A,\overline{b}}$).
-/

public section

noncomputable section

open Dynamics Filter Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2601_15827

/-! ### Translation Conjugacy and Non-Conjugacy on `Torus2` -/

/-- `matAct A.val` equals `affineTorusMap (mkAff A 0)`. -/
theorem matAct_eq_affineTorusMap_zero (A : GL (Fin 2) ℤ) :
    matAct A.val = affineTorusMap (mkAff A 0) := by
  ext x i
  simp [affineTorusMap_mkAff]

/-- If `matAct (A.val - 1) v = b`, then the translation `Homeomorph.addRight v` topologically
conjugates `affineTorusMap (mkAff A b)` to `matAct A.val`. -/
theorem isTopologicalConjugacy_addRight_affineTorusMap {A : GL (Fin 2) ℤ} {b v : Torus2}
    (hv : matAct (A.val - 1) v = b) :
    (Homeomorph.addRight v).IsTopologicalConjugacy
      (affineTorusMap (mkAff A b)) (matAct A.val) := by
  intro x
  have hAv : matAct A.val v = v + b := by
    rw [matAct_sub_matrix, matAct_one] at hv
    calc matAct A.val v = (matAct A.val v - v) + v := by abel
      _ = b + v := by rw [hv]
      _ = v + b := by abel
  change affineTorusMap (mkAff A b) x + v = matAct A.val (x + v)
  rw [affineTorusMap_mkAff, matAct_add, hAv]
  abel

/-- If `v` is a fixed point of `affineTorusMap (mkAff A b)`, then `Homeomorph.addRight (-v)`
topologically conjugates `affineTorusMap (mkAff A b)` to `matAct A.val`, and
`Homeomorph.addRight v` topologically conjugates `matAct A.val` to `affineTorusMap (mkAff A b)`.
-/
theorem isTopologicalConjugacy_addRight_of_fixedPt {A : GL (Fin 2) ℤ} {b v : Torus2}
    (hv : affineTorusMap (mkAff A b) v = v) :
    (Homeomorph.addRight (-v)).IsTopologicalConjugacy
        (affineTorusMap (mkAff A b)) (matAct A.val) ∧
      (Homeomorph.addRight v).IsTopologicalConjugacy
        (matAct A.val) (affineTorusMap (mkAff A b)) := by
  have hsub : matAct (A.val - 1) (-v) = b := by
    rw [matAct_neg, matAct_sub_matrix, matAct_one]
    have hv' : matAct A.val v + b = v := by simpa [affineTorusMap_mkAff] using hv
    calc -(matAct A.val v - v) = v - matAct A.val v := by abel
      _ = (matAct A.val v + b) - matAct A.val v := by rw [hv']
      _ = b := by abel
  have h1 := isTopologicalConjugacy_addRight_affineTorusMap hsub
  refine ⟨h1, ?_⟩
  have hsymm : (Homeomorph.addRight (-v)).symm = Homeomorph.addRight v := by
    ext x i
    change x i + -(-v i) = x i + v i
    simp
  rw [← hsymm]
  exact h1.symm

/-- Whenever `det(A - I) ≠ 0`, `affineTorusMap (mkAff A b)` is topologically conjugate to
`matAct A.val` via a translation `Homeomorph.addRight v`. -/
theorem exists_translation_isTopologicalConjugacy_of_det_sub_one_ne_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0) (b : Torus2) :
    ∃ v : Torus2, (Homeomorph.addRight v).IsTopologicalConjugacy
      (affineTorusMap (mkAff A b)) (matAct A.val) := by
  obtain ⟨v, hv⟩ := matAct_surjective hdet b
  exact ⟨v, isTopologicalConjugacy_addRight_affineTorusMap hv⟩

/-- Whenever `1` is not a real eigenvalue of `A : GL (Fin 2) ℤ`, `affineTorusMap (mkAff A b)`
and `matAct A.val` are topologically conjugate on `Torus2` via a translation. -/
theorem exists_translation_isTopologicalConjugacy_affine_linear
    {A : GL (Fin 2) ℤ} (h1 : ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v)
    (b : Torus2) :
    ∃ v : Torus2, (Homeomorph.addRight v).IsTopologicalConjugacy
      (affineTorusMap (mkAff A b)) (matAct A.val) :=
  exists_translation_isTopologicalConjugacy_of_det_sub_one_ne_zero
    ((one_eigenvalue_iff_det_sub_one_eq_zero A).not.mp h1) b

/-- Whenever `det(A - I) ≠ 0`, `affineTorusMap (mkAff A b)` and `matAct A.val` are
topologically conjugate on `Torus2`. -/
theorem isTopologicallyConjugate_affine_linear_of_det_sub_one_ne_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0) (b : Torus2) :
    IsTopologicallyConjugate (affineTorusMap (mkAff A b)) (matAct A.val) := by
  obtain ⟨v, hv⟩ := exists_translation_isTopologicalConjugacy_of_det_sub_one_ne_zero hdet b
  exact ⟨Homeomorph.addRight v, hv⟩

/-- Whenever `1` is not a real eigenvalue of `A : GL (Fin 2) ℤ`, `affineTorusMap (mkAff A b)`
and `matAct A.val` are topologically conjugate on `Torus2`. -/
theorem isTopologicallyConjugate_affine_linear
    {A : GL (Fin 2) ℤ} (h1 : ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v)
    (b : Torus2) :
    IsTopologicallyConjugate (affineTorusMap (mkAff A b)) (matAct A.val) :=
  isTopologicallyConjugate_affine_linear_of_det_sub_one_ne_zero
    ((one_eigenvalue_iff_det_sub_one_eq_zero A).not.mp h1) b

/-- The parabolic shear matrix `[[1, 1], [0, 1]]` in `GL (Fin 2) ℤ`. -/
abbrev nonConjugateShearMat : GL (Fin 2) ℤ := shearMat

/-- Definitional unfolding of `nonConjugateShearMat`. -/
theorem nonConjugateShearMat_def : nonConjugateShearMat.val = !![1, 1; 0, 1] :=
  rfl

/-- Underlying matrix of `nonConjugateShearMat`. -/
@[simp]
theorem nonConjugateShearMat_val : nonConjugateShearMat.val = !![1, 1; 0, 1] :=
  rfl

/-- `nonConjugateShearMat` has determinant `1`. -/
theorem nonConjugateShearMat_det : nonConjugateShearMat.val.det = 1 :=
  shearMat_det

/-- `1` is an eigenvalue of `nonConjugateShearMat`. -/
theorem nonConjugateShearMat_one_eigenvalue :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (nonConjugateShearMat.val.map Int.cast) *ᵥ v = v :=
  shearMat_one_eigenvalue

/-- For any translation `b : Torus2` with nonzero second coordinate `b 1 ≠ 0`,
`affineTorusMap (mkAff nonConjugateShearMat b)` is not topologically conjugate to
`matAct nonConjugateShearMat.val`. -/
theorem not_isTopologicallyConjugate_shear_of_snd_ne_zero {b : Torus2} (hb : b 1 ≠ 0) :
    ¬ IsTopologicallyConjugate (matAct nonConjugateShearMat.val)
      (affineTorusMap (mkAff nonConjugateShearMat b)) := by
  rintro ⟨h, hh⟩
  have hfix : affineTorusMap (mkAff nonConjugateShearMat b) (h 0) = h 0 := by
    rw [← hh.eq 0, matAct_map_zero]
  have h1 := congr_fun hfix 1
  simp only [affineTorusMap_mkAff, Pi.add_apply, matAct_apply, nonConjugateShearMat_val,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_zsmul, one_zsmul, zero_add] at h1
  exact hb (add_eq_left.mp h1)

/-- For any irrational `α : ℝ`, the linear shear `matAct nonConjugateShearMat.val` and the
shifted shear `affineTorusMap (mkAff nonConjugateShearMat ![0, (α : UnitAddCircle)])` are not
topologically conjugate on `Torus2`. -/
theorem not_isTopologicallyConjugate_shear_irrational {α : ℝ} (hα_irr : Irrational α) :
    ¬ IsTopologicallyConjugate (matAct nonConjugateShearMat.val)
      (affineTorusMap (mkAff nonConjugateShearMat ![0, (α : UnitAddCircle)])) := by
  refine not_isTopologicallyConjugate_shear_of_snd_ne_zero ?_
  intro h0
  change (α : UnitAddCircle) = 0 at h0
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  rw [zsmul_one] at hn
  exact hα_irr ⟨n, hn⟩

/-- Symmetric form: for any irrational `α : ℝ`, the affine shifted shear is not topologically
conjugate to the linear shear. -/
theorem not_isTopologicallyConjugate_shear_irrational_symm {α : ℝ} (hα_irr : Irrational α) :
    ¬ IsTopologicallyConjugate
      (affineTorusMap (mkAff nonConjugateShearMat ![0, (α : UnitAddCircle)]))
      (matAct nonConjugateShearMat.val) := fun h ↦
  not_isTopologicallyConjugate_shear_irrational hα_irr h.symm

/-! ### Topological Entropy of Affine Toral Automorphisms -/

/-- Full-space Bowen–Dinaburg topological entropy on a compact uniform space is invariant under
topological conjugacy. -/
theorem coverEntropy_eq_of_isTopologicallyConjugate {X Y : Type*}
    [UniformSpace X] [CompactSpace X] [UniformSpace Y] [CompactSpace Y]
    {f : X → X} {g : Y → Y} (h : IsTopologicallyConjugate f g) :
    coverEntropy f Set.univ = coverEntropy g Set.univ := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : coverEntropy g Set.univ ≤ coverEntropy f Set.univ := by
    have himg := coverEntropy_image_le_of_uniformContinuous hφ
      (CompactSpace.uniformContinuous_of_continuous φ.continuous) Set.univ
    rwa [Set.image_univ, φ.surjective.range_eq] at himg
  have h2 : coverEntropy f Set.univ ≤ coverEntropy g Set.univ := by
    have himg := coverEntropy_image_le_of_uniformContinuous hφ.symm
      (CompactSpace.uniformContinuous_of_continuous φ.symm.continuous) Set.univ
    rwa [Set.image_univ, φ.symm.surjective.range_eq] at himg
  exact le_antisymm h2 h1

/-- When `det(A - I) ≠ 0`, `affineTorusMap (mkAff A a)` and `matAct A.val` have equal
topological entropy. -/
theorem coverEntropy_affine_eq_linear_of_det_sub_one_ne_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0) (a : Torus2) :
    coverEntropy (affineTorusMap (mkAff A a)) Set.univ =
      coverEntropy (matAct A.val) Set.univ :=
  coverEntropy_eq_of_isTopologicallyConjugate
    (isTopologicallyConjugate_affine_linear_of_det_sub_one_ne_zero hdet a)

private lemma matrix_pow_entry_bound_of_det_sub_one_eq_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det = 0) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (i : Fin 2),
      ∑ j : Fin 2, |((A.val ^ k) i j : ℝ)| ≤ (C : ℝ) * (k + 1 : ℕ) := by
  rcases gl2_det_eq_one_or_neg_one A with hA | hA
  · have htr : A.val.trace = 2 := by
      have hd := det_sub_one_eq A
      omega
    let N : Matrix (Fin 2) (Fin 2) ℤ := A.val - 1
    have hN2 : N ^ 2 = 0 := by
      have hdetA : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hA
      have htrA : A.val 0 0 + A.val 1 1 = 2 := by
        simpa [Matrix.trace_fin_two] using htr
      have hd : A.val 1 1 = 2 - A.val 0 0 := by omega
      have hbc' : A.val 0 1 * A.val 1 0 = A.val 0 0 * A.val 1 1 - 1 := by linarith
      have h00 : (N * N) 0 0 = 0 := by
        simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
        norm_num; rw [hbc', hd]; ring
      have h01 : (N * N) 0 1 = 0 := by
        simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
        norm_num; rw [hd]; ring
      have h10 : (N * N) 1 0 = 0 := by
        simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
        norm_num; rw [hd]; ring
      have h11 : (N * N) 1 1 = 0 := by
        simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
        norm_num; rw [mul_comm (A.val 1 0), hbc', hd]; ring
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    have hpow : ∀ k : ℕ, A.val ^ k = 1 + (k : ℤ) • N := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hAN : A.val = 1 + N := by simp [N]
        have hstep : (1 + (k : ℤ) • N) * (1 + N) = 1 + ((k + 1 : ℕ) : ℤ) • N := by
          calc (1 + (k : ℤ) • N) * (1 + N)
              = 1 + N + (k : ℤ) • N + (k : ℤ) • (N ^ 2) := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, sq]
                abel
            _ = 1 + ((k + 1 : ℕ) : ℤ) • N := by
                rw [hN2, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
                abel
        rw [pow_succ, ih, hAN, hstep]
    let m : ℕ := (|N 0 0| + |N 0 1| + |N 1 0| + |N 1 1|).natAbs + 1
    refine ⟨m + 2, by omega, fun k i ↦ ?_⟩
    have hbound : ∀ j : Fin 2, |(A.val ^ k) i j| ≤ 1 + (k : ℤ) * |N i j| := fun j ↦ by
      rw [hpow k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans
        (add_le_add (by rw [Matrix.one_apply]; split_ifs <;> norm_num) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hsum_int : ∑ j : Fin 2, |(A.val ^ k) i j| ≤ ((m + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      have hm_eq : (m : ℤ) = |N 0 0| + |N 0 1| + |N 1 0| + |N 1 1| + 1 := by
        simp [m, Int.natAbs_of_nonneg (by positivity : 0 ≤ |N 0 0| + |N 0 1| + |N 1 0| + |N 1 1|)]
      have hm_row : |N i 0| + |N i 1| ≤ (m : ℤ) := by
        fin_cases i <;> dsimp <;>
          linarith [abs_nonneg (N 0 0), abs_nonneg (N 0 1), abs_nonneg (N 1 0), abs_nonneg (N 1 1)]
      have hb0 := hbound 0; have hb1 := hbound 1; have : (0 : ℤ) ≤ k := Nat.cast_nonneg k
      rw [Fin.sum_univ_two]; push_cast; nlinarith
    have hcast : ∑ j : Fin 2, |((A.val ^ k) i j : ℝ)| =
        ((∑ j : Fin 2, |(A.val ^ k) i j| : ℤ) : ℝ) := by simp [Int.cast_abs]
    rw [hcast]; exact_mod_cast hsum_int
  · have htr : A.val.trace = 0 := by
      have hd := det_sub_one_eq A
      omega
    have hA2 : A.val ^ 2 = 1 := by
      have hch := gl2_cayley_hamilton A
      rw [hA, htr, zero_smul, sub_zero, neg_one_smul] at hch
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hch)
    have hpow : ∀ k : ℕ, A.val ^ k = 1 ∨ A.val ^ k = A.val := fun k ↦ by
      induction k with
      | zero => exact Or.inl (pow_zero _)
      | succ k ih =>
        rcases ih with hk | hk
        · right; rw [pow_succ, hk, one_mul]
        · left; rw [pow_succ, hk, ← sq, hA2]
    let m : ℕ := (|A.val 0 0| + |A.val 0 1| + |A.val 1 0| + |A.val 1 1|).natAbs + 2
    refine ⟨m, by omega, fun k i ↦ ?_⟩
    have hm_eq : (m : ℤ) = |A.val 0 0| + |A.val 0 1| + |A.val 1 0| + |A.val 1 1| + 2 := by
      simp [m, Int.natAbs_of_nonneg (by positivity :
        0 ≤ |A.val 0 0| + |A.val 0 1| + |A.val 1 0| + |A.val 1 1|)]
    have hsum_int : ∑ j : Fin 2, |(A.val ^ k) i j| ≤ (m : ℤ) := by
      rcases hpow k with hk | hk <;> rw [hk, Fin.sum_univ_two]
      · fin_cases i <;> simp only [Matrix.one_apply, Fin.isValue] <;> norm_num <;>
          linarith [abs_nonneg (A.val 0 0), abs_nonneg (A.val 0 1),
            abs_nonneg (A.val 1 0), abs_nonneg (A.val 1 1)]
      · fin_cases i <;> dsimp <;>
          linarith [abs_nonneg (A.val 0 0), abs_nonneg (A.val 0 1),
            abs_nonneg (A.val 1 0), abs_nonneg (A.val 1 1)]
    have hle : (m : ℤ) ≤ (m : ℤ) * ((k + 1 : ℕ) : ℤ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) (by omega)
    have hcast : ∑ j : Fin 2, |((A.val ^ k) i j : ℝ)| =
        ((∑ j : Fin 2, |(A.val ^ k) i j| : ℤ) : ℝ) := by simp [Int.cast_abs]
    rw [hcast]; exact_mod_cast hsum_int.trans hle

private lemma affineTorusMap_iterate_sub (A : GL (Fin 2) ℤ) (a x y : Torus2) (k : ℕ) :
    ((affineTorusMap (mkAff A a))^[k]) x - ((affineTorusMap (mkAff A a))^[k]) y =
      matAct (A.val ^ k) (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [affineTorusMap_mkAff]
    calc (matAct A.val (((affineTorusMap (mkAff A a))^[k]) x) + a) -
          (matAct A.val (((affineTorusMap (mkAff A a))^[k]) y) + a)
        = matAct A.val (((affineTorusMap (mkAff A a))^[k]) x -
            ((affineTorusMap (mkAff A a))^[k]) y) := by
          rw [matAct_sub]; abel
      _ = matAct A.val (matAct (A.val ^ k) (x - y)) := by rw [ih]
      _ = matAct (A.val * A.val ^ k) (x - y) := (matAct_mul A.val (A.val ^ k) (x - y)).symm
      _ = matAct (A.val ^ (k + 1)) (x - y) := by rw [pow_succ']

private lemma exists_lift_norm_eq_of_unitAddCircle (z : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = z ∧ |r| = ‖z‖ := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨t - round t, ?_, ?_⟩
  · have hround : (((round t : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one (round t), AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    change ((t - (round t : ℝ) : ℝ) : UnitAddCircle) = z
    rw [QuotientAddGroup.mk_sub, ht, hround, sub_zero]
  · rw [← ht, UnitAddCircle.norm_eq]

private lemma exists_finset_ball_cover_torus2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset Torus2,
      (s.card : ℝ) ≤ (1 / δ + 2) ^ 2 ∧
      ∀ x : Torus2, ∃ y ∈ s, dist x y < δ := by
  let M : ℕ := Nat.ceil (1 / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_inv : (1 : ℝ) / M < δ := by
    have hceil : 1 / δ ≤ Nat.ceil (1 / δ) := Nat.le_ceil (1 / δ)
    have hlt : 1 / δ < (M : ℝ) := by
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    exact (div_lt_iff₀ hM_real).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hlt)
  have h1d : ∀ z : UnitAddCircle, ∃ m : Fin M,
      dist z (((m : ℝ) / M : ℝ) : UnitAddCircle) < δ := by
    intro z
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective z
    let f : ℝ := Int.fract t
    have hf_nonneg : 0 ≤ f := Int.fract_nonneg t
    have hf_lt : f < 1 := Int.fract_lt_one t
    have hf_coe : (f : UnitAddCircle) = z := by
      have hfloor : (((⌊t⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := by
        rw [← zsmul_one ⌊t⌋, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      change ((t - ⌊t⌋ : ℝ) : UnitAddCircle) = z
      rw [QuotientAddGroup.mk_sub, ht, hfloor, sub_zero]
    let mNat : ℕ := Nat.floor (f * M)
    have hm_lt : mNat < M := by
      rw [← Nat.cast_lt (α := ℝ)]
      have hfm : f * M < M := by nlinarith
      exact (Nat.floor_le (mul_nonneg hf_nonneg hM_real.le)).trans_lt hfm
    refine ⟨⟨mNat, hm_lt⟩, ?_⟩
    have hm_le : (mNat : ℝ) ≤ f * M := Nat.floor_le (mul_nonneg hf_nonneg hM_real.le)
    have hfm_lt : f * M < (mNat : ℝ) + 1 := Nat.lt_floor_add_one (f * M)
    have hdiff : |f - (mNat : ℝ) / M| < 1 / M := by
      have h0 : 0 ≤ f - (mNat : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hM_real]
        exact hm_le
      have h1 : f - (mNat : ℝ) / (M : ℝ) < 1 / (M : ℝ) := by
        rw [sub_lt_iff_lt_add, add_comm (1 / (M : ℝ)), ← add_div, lt_div_iff₀ hM_real]
        exact hfm_lt
      rwa [abs_of_nonneg h0]
    calc dist z (((mNat : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
        = ‖((f - (mNat : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)‖ := by
          rw [dist_eq_norm, ← hf_coe, ← QuotientAddGroup.mk_sub]
      _ ≤ |f - (mNat : ℝ) / (M : ℝ)| := QuotientAddGroup.norm_mk_le_norm
      _ < 1 / (M : ℝ) := hdiff
      _ < δ := hM_inv
  let pt : Fin M × Fin M → Torus2 := fun p i ↦
    if i = 0 then (((p.1.val : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
    else (((p.2.val : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
  refine ⟨Finset.univ.image pt, ?_, fun x ↦ ?_⟩
  · have hcard : (Finset.univ.image pt).card ≤ M ^ 2 := by
      refine Finset.card_image_le.trans ?_
      simp [sq]
    have hM_le : (M : ℝ) ≤ 1 / δ + 2 := by
      have hceil : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 :=
        Nat.ceil_lt_add_one (div_nonneg zero_le_one hδ.le)
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    exact (Nat.cast_le.mpr hcard).trans <| by
      push_cast
      nlinarith
  · obtain ⟨m0, hm0⟩ := h1d (x 0)
    obtain ⟨m1, hm1⟩ := h1d (x 1)
    refine ⟨pt (m0, m1), Finset.mem_image_of_mem pt (Finset.mem_univ _), ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simpa [pt] using hm0
    · simpa [pt] using hm1

private lemma expGrowthSup_poly_le_zero (B : ℝ≥0) :
    ExpGrowth.expGrowthSup (fun n : ℕ ↦ (B : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) ≤ 0 := by
  rw [ExpGrowth.expGrowthSup_le_iff]
  intro a ha
  rcases eq_or_lt_of_le (NNReal.coe_nonneg B) with hB0 | hBpos
  · have hB0' : B = 0 := NNReal.coe_eq_zero.mp hB0.symm
    filter_upwards with n
    simp [hB0']
  · rcases eq_top_or_lt_top a with rfl | ha_lt
    · refine Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
      rw [EReal.top_mul_of_pos hn_pos, EReal.exp_top]
      exact le_top
    · set r : ℝ := a.toReal
      have ha_ne_bot : a ≠ ⊥ := ne_of_gt (lt_trans (by norm_num) ha)
      have ha_eq : (r : EReal) = a := EReal.coe_toReal ha_lt.ne ha_ne_bot
      have hr_pos : 0 < r := by
        rw [← EReal.coe_lt_coe_iff, ha_eq]
        simpa using ha
      have hlim : Tendsto (fun x : ℝ ↦ (x + 1) ^ 2 / Real.exp (r * x)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun x : ℝ ↦ x ^ 2 / Real.exp (r * x)) atTop (𝓝 0) :=
          (isLittleO_pow_exp_pos_mul_atTop 2 hr_pos).tendsto_div_nhds_zero
        have hcomp := hpow.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hconv : (fun x : ℝ ↦ (x + 1) ^ 2 / Real.exp (r * x)) =
            fun x ↦ ((x + 1) ^ 2 / Real.exp (r * (x + 1))) * Real.exp r := by
          ext x
          rw [mul_add, mul_one, Real.exp_add, div_mul_eq_mul_div,
            mul_div_mul_right _ _ (Real.exp_pos r).ne']
        rw [hconv]
        simpa using hcomp.mul tendsto_const_nhds
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / Real.exp (r * n))
          atTop (𝓝 0) :=
        hlim.comp tendsto_natCast_atTop_atTop
      refine (htend.eventually (gt_mem_nhds (inv_pos.mpr hBpos))).mono fun n hn ↦ ?_
      have h1 : (B : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (r * n) := by
        have hn' : ((n : ℝ) + 1) ^ 2 < Real.exp (r * n) / (B : ℝ) := by
          have := (div_lt_iff₀ (Real.exp_pos (r * n))).mp hn
          simpa [div_eq_mul_inv, mul_comm] using this
        rw [lt_div_iff₀ hBpos, mul_comm] at hn'
        push_cast
        exact hn'.le
      have hcast : (B : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((B : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg B), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hcast]
      have hle := ENNReal.ofReal_le_ofReal h1
      have hexp : ENNReal.ofReal (Real.exp (r * n)) = EReal.exp (a * (n : ℕ)) := by
        rw [← ha_eq]
        have hmul : (r : EReal) * (n : ℕ) = ((r * (n : ℝ) : ℝ) : EReal) := by
          simp [EReal.coe_mul]
        rw [hmul, EReal.exp_coe]
      exact hle.trans_eq hexp

/-- Whenever `1` is an eigenvalue of `A : GL (Fin 2) ℤ` (`(A.val - 1).det = 0`), every affine
toral automorphism `affineTorusMap (mkAff A a)` has topological entropy `0`. -/
theorem coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det = 0) (a : Torus2) :
    coverEntropy (affineTorusMap (mkAff A a)) Set.univ = 0 := by
  let T := affineTorusMap (mkAff A a)
  refine le_antisymm ?_ (coverEntropy_nonneg T Set.univ_nonempty)
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist T Set.univ]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ := matrix_pow_entry_bound_of_det_sub_one_eq_zero hdet
  let B : ℝ≥0 := ⟨2 * (C : ℝ) / ε + 2, by positivity⟩
  have hcover : ∀ n : ℕ,
      (coverMincard T Set.univ {p : Torus2 × Torus2 | dist p.1 p.2 < ε} n : ℝ≥0∞) ≤
        (B ^ 2 : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := fun n ↦ by
    let δ : ℝ := ε / (2 * (C : ℝ) * (n + 1 : ℕ))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨s, hs_card, hs_cov⟩ := exists_finset_ball_cover_torus2 hδ_pos
    have hdyn : IsDynCoverOf T Set.univ {p : Torus2 × Torus2 | dist p.1 p.2 < ε} n s := by
      intro x _
      obtain ⟨y, hy, hxy⟩ := hs_cov x
      refine ⟨y, hy, ?_⟩
      rw [mem_dynEntourage]
      intro k hk
      change dist ((T^[k]) x) ((T^[k]) y) < ε
      have hdist_sub : ∀ j : Fin 2, ‖(x - y) j‖ < δ := fun j ↦ by
        simpa [Pi.sub_apply, dist_eq_norm] using (dist_pi_lt_iff hδ_pos).mp hxy j
      have hlift : ∀ j : Fin 2, ∃ r : ℝ, (r : UnitAddCircle) = (x - y) j ∧ |r| < δ := fun j ↦ by
        obtain ⟨r, hr1, hr2⟩ := exists_lift_norm_eq_of_unitAddCircle ((x - y) j)
        exact ⟨r, hr1, hr2.symm ▸ hdist_sub j⟩
      choose d hd_coe hd_abs using hlift
      have hdiff : (T^[k]) x - (T^[k]) y = matAct (A.val ^ k) (toTorus2 d) := by
        rw [affineTorusMap_iterate_sub]
        congr 1
        ext j
        exact (hd_coe j).symm
      rw [dist_pi_lt_iff hε]
      intro i
      rw [dist_eq_norm, ← Pi.sub_apply, hdiff, matAct_toTorus2, toTorus2_apply]
      have hnorm : ‖(((A.val ^ k).map (Int.cast : ℤ → ℝ) *ᵥ d) i : UnitAddCircle)‖ ≤
          |((A.val ^ k).map (Int.cast : ℤ → ℝ) *ᵥ d) i| :=
        QuotientAddGroup.norm_mk_le_norm
      have hlin : |((A.val ^ k).map (Int.cast : ℤ → ℝ) *ᵥ d) i| ≤
          (∑ j : Fin 2, |((A.val ^ k) i j : ℝ)|) * δ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.map_apply, abs_mul]
        exact mul_le_mul_of_nonneg_left (hd_abs j).le (abs_nonneg _)
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hk.le
      calc ‖(((A.val ^ k).map (Int.cast : ℤ → ℝ) *ᵥ d) i : UnitAddCircle)‖
          ≤ |((A.val ^ k).map (Int.cast : ℤ → ℝ) *ᵥ d) i| := hnorm
        _ ≤ (∑ j : Fin 2, |((A.val ^ k) i j : ℝ)|) * δ := hlin
        _ ≤ ((C : ℝ) * (k + 1 : ℕ)) * δ := mul_le_mul_of_nonneg_right (hC k i) hδ_pos.le
        _ ≤ ((C : ℝ) * (n + 1 : ℕ)) * δ := by
            gcongr
        _ = ε / 2 := by
            dsimp [δ]
            have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            field_simp [hC0, hn0]
        _ < ε := half_lt_self hε
    have hcard_le : (s.card : ℝ) ≤ (B : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1d : 1 / δ + 2 ≤ (B : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have hinv : 1 / δ = (2 * (C : ℝ) / ε) * ((n + 1 : ℕ) : ℝ) := by
          dsimp [δ]
          rw [one_div_div]
          ring
        have h2 : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hB_coe : (B : ℝ) = 2 * (C : ℝ) / ε + 2 := rfl
        rw [hinv, hB_coe]
        linarith
      refine hs_card.trans ?_
      have h1d_nonneg : 0 ≤ 1 / δ + 2 := by positivity
      calc (1 / δ + 2) ^ 2 ≤ ((B : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ h1d_nonneg h1d 2
        _ = (B : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hcard_enn : (s.card : ℝ≥0∞) ≤ ((B ^ 2 : ℝ≥0) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
      have hnat : (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) := by simp
      have hrhs : ((B ^ 2 : ℝ≥0) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((B : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (NNReal.coe_nonneg B),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        simp
      rw [hnat, hrhs]
      exact ENNReal.ofReal_le_ofReal hcard_le
    exact (ENat.toENNReal_mono hdyn.coverMincard_le_card).trans (by simpa using hcard_enn)
  have hpoly := expGrowthSup_poly_le_zero (B ^ 2)
  simp only [ENNReal.coe_pow] at hpoly
  exact (ExpGrowth.expGrowthSup_monotone hcover).trans hpoly

/-- Whenever `1` is an eigenvalue of `A : GL (Fin 2) ℤ` (`(A.val - 1).det = 0`), the linear
toral automorphism `matAct A.val` has topological entropy `0`. -/
theorem coverEntropy_linear_eq_zero_of_det_sub_one_eq_zero
    {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det = 0) :
    coverEntropy (matAct A.val) Set.univ = 0 := by
  rw [matAct_eq_affineTorusMap_zero]
  exact coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero hdet 0

/-- For every `A : GL (Fin 2) ℤ` and every `a : Torus2`, the linear toral automorphism
`matAct A.val` and the affine toral automorphism `affineTorusMap (mkAff A a)` have the same
topological entropy. -/
theorem coverEntropy_affine_eq_linear (A : GL (Fin 2) ℤ) (a : Torus2) :
    coverEntropy (matAct A.val) Set.univ =
      coverEntropy (affineTorusMap (mkAff A a)) Set.univ := by
  by_cases hdet : (A.val - 1).det = 0
  · rw [coverEntropy_linear_eq_zero_of_det_sub_one_eq_zero hdet,
      coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero hdet a]
  · exact (coverEntropy_affine_eq_linear_of_det_sub_one_ne_zero hdet a).symm

/-- Whenever `1` is a real eigenvalue of `A : GL (Fin 2) ℤ`, both `matAct A.val` and
`affineTorusMap (mkAff A a)` have topological entropy `0`. -/
theorem coverEntropy_affine_eq_linear_of_one_eigenvalue
    {A : GL (Fin 2) ℤ} (h1 : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v)
    (a : Torus2) :
    coverEntropy (matAct A.val) Set.univ = 0 ∧
      coverEntropy (affineTorusMap (mkAff A a)) Set.univ = 0 := by
  have hdet : (A.val - 1).det = 0 := (one_eigenvalue_iff_det_sub_one_eq_zero A).mp h1
  exact ⟨coverEntropy_linear_eq_zero_of_det_sub_one_eq_zero hdet,
    coverEntropy_affine_eq_zero_of_det_sub_one_eq_zero hdet a⟩

end Papers.arxiv_2601_15827
