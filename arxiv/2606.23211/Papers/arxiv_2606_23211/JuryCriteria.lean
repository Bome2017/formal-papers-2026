module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Discrete `2 × 2` Jury Criteria and Fully Discrete Turing Instability

Two-dimensional discrete Jury stability criteria, spectral-radius characterizations, eigenvalue
root-location mechanisms, and fully discrete Turing instability definitions for one-step splitting
integrators (`arXiv:2606.23211`, Section `\ref{sec:turing}`).

## Main declarations

* `juryOne`, `juryTwo`, `juryThree`, `juryOne_eq_det_one_sub`, `juryTwo_eq_det_one_add`,
  `juryOne_eq_eval_charpoly`, `juryTwo_eq_eval_charpoly`, `juryOne_add_juryTwo`,
  `juryTwo_sub_juryOne`, `juryOne_add_juryTwo_add_two_mul_juryThree`.
* `isSchurStable_iff_jury`, `realSpectralRadius_lt_one_iff_jury`, `spectralRadius_lt_one_iff_jury`,
  `jury_pos_iff_schur_triangle`, `isSchurStable_iff_schur_triangle`,
  `realSpectralRadius_lt_one_iff_schur_triangle`, `spectralRadius_le_one_iff_jury`,
  `realSpectralRadius_le_one_iff_jury`, `one_lt_realSpectralRadius_iff_jury`,
  `one_lt_spectralRadius_iff_jury`, `exists_eigenvalue_one_lt_norm_iff_jury`,
  `exists_charpoly_root_one_lt_norm_iff_jury`, `realSpectralRadius_eq_one_iff_jury`.
* `exists_real_gt_one_root_of_juryOne_neg`, `exists_real_lt_neg_one_root_of_juryTwo_neg`,
  `forall_root_norm_gt_one_of_juryOne_pos_of_juryThree_neg`,
  `forall_root_norm_gt_one_of_juryOne_neg_of_juryTwo_neg`,
  `exists_root_lt_and_gt_one_of_juryOne_neg_of_juryTwo_pos`,
  `exists_root_lt_and_gt_one_of_juryOne_pos_of_juryTwo_neg`,
  `juryOne_eq_zero_other_root_gt_one_iff`, `juryTwo_eq_zero_neg_one_multiplicity`.
* `IsStableOnMode`, `IsUnstableOnMode`, `HasDiscreteTuringInstability`,
  `HasDiscreteTuringInstabilityOn`, `hasDiscreteTuringInstability_iff_jury`,
  `hasDiscreteTuringInstabilityOn_iff_jury`, `exists_discrete_turing_instability_witnesses`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:turing}` (`\label{prop:jury_turing}`, `\eqref{eq:Jury_cond}`–`\eqref{eq:Jury}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23211

open Matrix Polynomial PaperLib
open scoped ENNReal NNReal

/-! ### 1. Discrete Jury Quantities and `2 × 2` Spectral-Radius Criteria -/

/-- First Jury quantity `J₁(G) = 1 - tr(G) + det(G)` of a `2 × 2` real matrix `G`. -/
def juryOne (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 - G.trace + G.det

/-- Definitional unfolding of `juryOne`. -/
theorem juryOne_def (G : Matrix (Fin 2) (Fin 2) ℝ) : juryOne G = 1 - G.trace + G.det := rfl

/-- Second Jury quantity `J₂(G) = 1 + tr(G) + det(G)` of a `2 × 2` real matrix `G`. -/
def juryTwo (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 + G.trace + G.det

/-- Definitional unfolding of `juryTwo`. -/
theorem juryTwo_def (G : Matrix (Fin 2) (Fin 2) ℝ) : juryTwo G = 1 + G.trace + G.det := rfl

/-- Third Jury quantity `J₃(G) = 1 - det(G)` of a `2 × 2` real matrix `G`. -/
def juryThree (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 - G.det

/-- Definitional unfolding of `juryThree`. -/
theorem juryThree_def (G : Matrix (Fin 2) (Fin 2) ℝ) : juryThree G = 1 - G.det := rfl

@[simp, grind =] theorem juryOne_zero : juryOne (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [juryOne_def]
@[simp, grind =] theorem juryTwo_zero : juryTwo (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [juryTwo_def]
@[simp, grind =] theorem juryThree_zero : juryThree (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [juryThree_def]
@[simp, grind =] theorem juryOne_one : juryOne (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [juryOne_def, Matrix.trace_one, Matrix.det_one, Fintype.card_fin]; norm_num
@[simp, grind =] theorem juryTwo_one : juryTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [juryTwo_def, Matrix.trace_one, Matrix.det_one, Fintype.card_fin]; norm_num
@[simp, grind =] theorem juryThree_one : juryThree (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [juryThree_def, Matrix.det_one, sub_self]
@[simp, grind =] theorem juryOne_transpose (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryOne Gᵀ = juryOne G := by
  rw [juryOne_def, juryOne_def, Matrix.trace_transpose, Matrix.det_transpose]
@[simp, grind =] theorem juryTwo_transpose (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryTwo Gᵀ = juryTwo G := by
  rw [juryTwo_def, juryTwo_def, Matrix.trace_transpose, Matrix.det_transpose]
@[simp, grind =] theorem juryThree_transpose (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryThree Gᵀ = juryThree G := by
  rw [juryThree_def, juryThree_def, Matrix.det_transpose]
@[simp, grind =] theorem juryOne_diagonal (d : Fin 2 → ℝ) :
    juryOne (Matrix.diagonal d) = (1 - d 0) * (1 - d 1) := by
  rw [juryOne_def, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two,
    Fin.prod_univ_two]; ring
@[simp, grind =] theorem juryTwo_diagonal (d : Fin 2 → ℝ) :
    juryTwo (Matrix.diagonal d) = (1 + d 0) * (1 + d 1) := by
  rw [juryTwo_def, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two,
    Fin.prod_univ_two]; ring
@[simp, grind =] theorem juryThree_diagonal (d : Fin 2 → ℝ) :
    juryThree (Matrix.diagonal d) = 1 - d 0 * d 1 := by
  rw [juryThree_def, Matrix.det_diagonal, Fin.prod_univ_two]
@[simp, grind =] theorem juryOne_neg (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryOne (-G) = juryTwo G := by
  rw [juryOne_def, juryTwo_def, Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin]; ring
@[simp, grind =] theorem juryTwo_neg (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryTwo (-G) = juryOne G := by
  rw [juryTwo_def, juryOne_def, Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin]; ring
@[simp, grind =] theorem juryThree_neg (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryThree (-G) = juryThree G := by
  rw [juryThree_def, juryThree_def, Matrix.det_neg, Fintype.card_fin]; ring

/-- Determinant identity `J₁(G) = det(I - G)`. -/
theorem juryOne_eq_det_one_sub (G : Matrix (Fin 2) (Fin 2) ℝ) : juryOne G = (1 - G).det := by
  rw [juryOne_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring

/-- Determinant identity `J₂(G) = det(I + G)`. -/
theorem juryTwo_eq_det_one_add (G : Matrix (Fin 2) (Fin 2) ℝ) : juryTwo G = (1 + G).det := by
  rw [juryTwo_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring

/-- Characteristic-polynomial identity `J₁(G) = charpoly(G)(1)`. -/
theorem juryOne_eq_eval_charpoly (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryOne G = G.charpoly.eval 1 := by
  rw [juryOne_def, Matrix.charpoly_fin_two]; simp [sub_eq_add_neg]

/-- Characteristic-polynomial identity `J₂(G) = charpoly(G)(-1)`. -/
theorem juryTwo_eq_eval_charpoly (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryTwo G = G.charpoly.eval (-1) := by
  rw [juryTwo_def, Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; ring

/-- Sum identity `J₁(G) + J₂(G) = 2 * (1 + det(G))`. -/
theorem juryOne_add_juryTwo (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryOne G + juryTwo G = 2 * (1 + G.det) := by
  rw [juryOne_def, juryTwo_def]; ring

/-- Difference identity `J₂(G) - J₁(G) = 2 * tr(G)`. -/
theorem juryTwo_sub_juryOne (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryTwo G - juryOne G = 2 * G.trace := by
  rw [juryOne_def, juryTwo_def]; ring

/-- Conservation identity `J₁(G) + J₂(G) + 2 * J₃(G) = 4`. -/
theorem juryOne_add_juryTwo_add_two_mul_juryThree (G : Matrix (Fin 2) (Fin 2) ℝ) :
    juryOne G + juryTwo G + 2 * juryThree G = 4 := by
  rw [juryOne_def, juryTwo_def, juryThree_def]; ring

private lemma jury_pos_iff_abs_det_lt_one (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 < juryOne G ∧ 0 < juryTwo G ∧ |G.det| < 1) ↔
      0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G := by
  rw [juryOne_def, juryTwo_def, juryThree_def]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith [(abs_lt.mp h3).2]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩⟩

private lemma jury_nonneg_iff_det_le_one (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (G.det ≤ 1 ∧ 0 ≤ 1 - G.trace + G.det ∧ 0 ≤ 1 + G.trace + G.det) ↔
      0 ≤ juryOne G ∧ 0 ≤ juryTwo G ∧ 0 ≤ juryThree G := by
  rw [juryOne_def, juryTwo_def, juryThree_def]
  exact ⟨fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h1, h2⟩⟩

/-- **Jury stability criterion (Schur stability form)**: `G` is Schur stable if and only if
`0 < juryOne G`, `0 < juryTwo G`, and `0 < juryThree G`. -/
theorem isSchurStable_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.IsSchurStable ↔ 0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G := by
  rw [Matrix.isSchurStable_fin_two_iff, ← juryOne_def, ← juryTwo_def,
    jury_pos_iff_abs_det_lt_one]

/-- **Jury stability criterion (real spectral radius form)**: `G.realSpectralRadius < 1` iff all
three Jury quantities are strictly positive. -/
theorem realSpectralRadius_lt_one_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.realSpectralRadius < 1 ↔ 0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G := by
  rw [← ENNReal.ofReal_lt_one, Matrix.ofReal_realSpectralRadius_eq,
    ← Matrix.isSchurStable_iff_spectralRadius_lt_one, isSchurStable_iff_jury]

/-- **Jury stability criterion (complex spectral radius form)**:
`spectralRadius ℂ (G.map Complex.ofRealHom) < 1` iff all three Jury quantities are positive. -/
theorem spectralRadius_lt_one_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    spectralRadius ℂ (G.map Complex.ofRealHom) < 1 ↔
      0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G := by
  rw [← Matrix.isSchurStable_iff_spectralRadius_lt_one, isSchurStable_iff_jury]

/-- Equivalence between positive Jury conditions and the Schur trace–determinant triangle
`|tr(G)| < 1 + det(G)` and `det(G) < 1`. -/
theorem jury_pos_iff_schur_triangle (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G) ↔ |G.trace| < 1 + G.det ∧ G.det < 1 := by
  rw [juryOne_def, juryTwo_def, juryThree_def, abs_lt]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨hl, hu⟩, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Schur trace–determinant triangle characterization of `Matrix.IsSchurStable` in `Fin 2`. -/
theorem isSchurStable_iff_schur_triangle (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.IsSchurStable ↔ |G.trace| < 1 + G.det ∧ G.det < 1 :=
  (isSchurStable_iff_jury G).trans (jury_pos_iff_schur_triangle G)

/-- Schur trace–determinant triangle characterization of `G.realSpectralRadius < 1`. -/
theorem realSpectralRadius_lt_one_iff_schur_triangle (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.realSpectralRadius < 1 ↔ |G.trace| < 1 + G.det ∧ G.det < 1 :=
  (realSpectralRadius_lt_one_iff_jury G).trans (jury_pos_iff_schur_triangle G)

/-- Closed unit-disk Jury criterion (complex spectral radius `≤ 1` form). -/
theorem spectralRadius_le_one_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    spectralRadius ℂ (G.map Complex.ofRealHom) ≤ 1 ↔
      0 ≤ juryOne G ∧ 0 ≤ juryTwo G ∧ 0 ≤ juryThree G := by
  let Gℂ : Matrix (Fin 2) (Fin 2) ℂ := G.map Complex.ofRealHom
  have hGℂ : Gℂ = G.map (algebraMap ℝ ℂ) := rfl
  have hspec : spectralRadius ℂ Gℂ ≤ 1 ↔
      ∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → G.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1 := by
    rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
    refine ⟨fun h z v hv hmv ↦ ?_, fun h z hz ↦ ?_⟩
    · have hzmem : z ∈ spectrum ℂ Gℂ := by
        rw [hGℂ, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]; exact ⟨v, hv, hmv⟩
      exact_mod_cast h z hzmem
    · rw [hGℂ, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
      obtain ⟨v, hv, hmv⟩ := hz; exact_mod_cast h z v hv hmv
  rw [hspec, Matrix.forall_eigenvalue_norm_le_one_iff_fin_two, jury_nonneg_iff_det_le_one]

/-- Closed unit-disk Jury criterion (`realSpectralRadius ≤ 1` form). -/
theorem realSpectralRadius_le_one_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.realSpectralRadius ≤ 1 ↔ 0 ≤ juryOne G ∧ 0 ≤ juryTwo G ∧ 0 ≤ juryThree G := by
  have hle : G.realSpectralRadius ≤ 1 ↔
      ENNReal.ofReal G.realSpectralRadius ≤ ENNReal.ofReal 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).symm
  rw [hle, Matrix.ofReal_realSpectralRadius_eq, ENNReal.ofReal_one,
    spectralRadius_le_one_iff_jury]

/-- **Discrete instability Jury criterion (`realSpectralRadius > 1` form)**:
`1 < G.realSpectralRadius` iff at least one of `juryOne G`, `juryTwo G`, `juryThree G` is `< 0`. -/
theorem one_lt_realSpectralRadius_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    1 < G.realSpectralRadius ↔ juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0 := by
  rw [lt_iff_not_ge, realSpectralRadius_le_one_iff_jury]; simp only [not_and_or, not_le]

/-- **Discrete instability Jury criterion (complex spectral radius `> 1` form)**. -/
theorem one_lt_spectralRadius_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 : ℝ≥0∞) < spectralRadius ℂ (G.map Complex.ofRealHom) ↔
      juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0 := by
  rw [lt_iff_not_ge, spectralRadius_le_one_iff_jury]; simp only [not_and_or, not_le]

/-- **Eigenvalue instability Jury criterion**: `G` has a complex eigenvalue `z` with `1 < ‖z‖` iff
`juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0`. -/
theorem exists_eigenvalue_one_lt_norm_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ G.map (algebraMap ℝ ℂ) *ᵥ v = z • v ∧ 1 < ‖z‖) ↔
      juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0 := by
  have hneg : ¬ (∀ (z : ℂ) (v : Fin 2 → ℂ),
        v ≠ 0 → G.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ↔
      ∃ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ G.map (algebraMap ℝ ℂ) *ᵥ v = z • v ∧ 1 < ‖z‖ := by
    push Not; rfl
  rw [← hneg, Matrix.forall_eigenvalue_norm_le_one_iff_fin_two, jury_nonneg_iff_det_le_one]
  simp only [not_and_or, not_le]

/-- Characteristic-polynomial root instability equivalence for `Fin 2` real matrices. -/
theorem exists_charpoly_root_one_lt_norm_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ z : ℂ, (G.map Complex.ofReal).charpoly.eval z = 0 ∧ 1 < ‖z‖) ↔
      juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0 := by
  rw [← exists_eigenvalue_one_lt_norm_iff_jury]
  refine exists_congr fun z ↦ ?_
  have hmem : (G.map Complex.ofReal).charpoly.eval z = 0 ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ G.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
    have hmap : G.map Complex.ofReal = G.map (algebraMap ℝ ℂ) := rfl
    rw [← Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, hmap,
      Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  rw [hmem]
  exact ⟨fun ⟨⟨v, hv, hmv⟩, hn⟩ ↦ ⟨v, hv, hmv, hn⟩, fun ⟨v, hv, hmv, hn⟩ ↦ ⟨⟨v, hv, hmv⟩, hn⟩⟩

/-! ### 2. Eigenvalue Root-Location Mechanisms and Boundary Cases -/

private lemma eval_charpoly_map_eq_quad (G : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (G.map Complex.ofReal).charpoly.eval z =
      z ^ 2 + ((-G.trace : ℝ) : ℂ) * z + (G.det : ℂ) := by
  have hmap : G.map Complex.ofReal = G.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, Matrix.charpoly_fin_two]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  change z ^ 2 - (G.trace : ℂ) * z + (G.det : ℂ) = _; push_cast; ring

private lemma monicQuadraticEval_one_eq_juryOne (G : Matrix (Fin 2) (Fin 2) ℝ) :
    Dynamics.monicQuadraticEval (-G.trace) G.det 1 = juryOne G := by
  rw [Dynamics.monicQuadraticEval_one, juryOne_def]; ring

private lemma monicQuadraticEval_neg_one_eq_juryTwo (G : Matrix (Fin 2) (Fin 2) ℝ) :
    Dynamics.monicQuadraticEval (-G.trace) G.det (-1) = juryTwo G := by
  rw [Dynamics.monicQuadraticEval_neg_one, juryTwo_def]; ring

/-- Existence of a Vieta root pair `(z₁, z₂)` for the characteristic polynomial of `G`. -/
theorem exists_isQuadraticRootPair_fin_two (G : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ z₁ z₂ : ℂ, Dynamics.IsQuadraticRootPair (-G.trace) G.det z₁ z₂ ∧
      ∀ z : ℂ, (G.map Complex.ofReal).charpoly.eval z = 0 ↔ z = z₁ ∨ z = z₂ := by
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (-G.trace) G.det
  exact ⟨z₁, z₂, hroots, fun z ↦ by rw [eval_charpoly_map_eq_quad, hroots.quad_eq_zero_iff]⟩

/-- Whenever `juryOne G < 0`, `G` admits a real eigenvalue strictly greater than `1`. -/
theorem exists_real_gt_one_root_of_juryOne_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : juryOne G < 0) :
    ∃ r : ℝ, 1 < r ∧ (G.map Complex.ofReal).charpoly.eval (r : ℂ) = 0 := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  obtain ⟨r₁, _, hr₁, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := Dynamics.jury_real_roots_of_neg hroots hJ1
  · exact ⟨r₁, hr₁, (heq (r₁ : ℂ)).mpr (Or.inl h1.symm)⟩
  · exact ⟨r₁, hr₁, (heq (r₁ : ℂ)).mpr (Or.inr h2.symm)⟩

/-- Whenever `juryTwo G < 0`, `G` admits a real eigenvalue strictly less than `-1`. -/
theorem exists_real_lt_neg_one_root_of_juryTwo_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ2 : juryTwo G < 0) :
    ∃ r : ℝ, r < -1 ∧ (G.map Complex.ofReal).charpoly.eval (r : ℂ) = 0 := by
  have hneg : juryOne (-G) < 0 := by simpa only [juryOne_neg] using hJ2
  obtain ⟨r, hr, hroot⟩ := exists_real_gt_one_root_of_juryOne_neg hneg
  refine ⟨-r, by linarith, ?_⟩
  rw [eval_charpoly_map_eq_quad, Complex.ofReal_neg] at hroot ⊢
  rw [Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin] at hroot
  push_cast at hroot ⊢; linear_combination hroot

/-- When `0 < juryOne G`, `0 < juryTwo G`, and `juryThree G < 0`, every complex eigenvalue `z` of
`G` satisfies `1 < ‖z‖`. -/
theorem forall_root_norm_gt_one_of_juryOne_pos_of_juryThree_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : 0 < juryOne G) (hJ2 : 0 < juryTwo G) (hJ3 : juryThree G < 0) :
    ∀ z : ℂ, (G.map Complex.ofReal).charpoly.eval z = 0 → 1 < ‖z‖ := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
  rw [juryThree_def] at hJ3
  obtain ⟨h1, h2⟩ := (Dynamics.jury_norm_gt_one_of_pos_iff hroots hJ1).mpr ⟨hJ2, by linarith⟩
  intro z hz; rcases (heq z).mp hz with rfl | rfl <;> assumption

/-- When `juryOne G < 0` and `juryTwo G < 0`, every eigenvalue `z` of `G` satisfies `1 < ‖z‖`. -/
theorem forall_root_norm_gt_one_of_juryOne_neg_of_juryTwo_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : juryOne G < 0) (hJ2 : juryTwo G < 0) :
    ∀ z : ℂ, (G.map Complex.ofReal).charpoly.eval z = 0 → 1 < ‖z‖ := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
  obtain ⟨h1, h2⟩ := (Dynamics.jury_norm_gt_one_of_neg_iff hroots hJ1).mpr hJ2
  intro z hz; rcases (heq z).mp hz with rfl | rfl <;> assumption

/-- Saddle root separation when `juryOne G < 0` and `0 < juryTwo G`. -/
theorem exists_root_lt_and_gt_one_of_juryOne_neg_of_juryTwo_pos {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : juryOne G < 0) (hJ2 : 0 < juryTwo G) :
    ∃ z₁ z₂ : ℂ, (G.map Complex.ofReal).charpoly.eval z₁ = 0 ∧
      (G.map Complex.ofReal).charpoly.eval z₂ = 0 ∧ ‖z₁‖ < 1 ∧ 1 < ‖z₂‖ := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
  rcases (Dynamics.jury_saddle_roots_of_neg_iff hroots hJ1).mpr hJ2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨z₁, z₂, (heq z₁).mpr (Or.inl rfl), (heq z₂).mpr (Or.inr rfl), h1, h2⟩
  · exact ⟨z₂, z₁, (heq z₂).mpr (Or.inr rfl), (heq z₁).mpr (Or.inl rfl), h2, h1⟩

/-- Saddle root separation when `0 < juryOne G` and `juryTwo G < 0`. -/
theorem exists_root_lt_and_gt_one_of_juryOne_pos_of_juryTwo_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : 0 < juryOne G) (hJ2 : juryTwo G < 0) :
    ∃ z₁ z₂ : ℂ, (G.map Complex.ofReal).charpoly.eval z₁ = 0 ∧
      (G.map Complex.ofReal).charpoly.eval z₂ = 0 ∧ ‖z₁‖ < 1 ∧ 1 < ‖z₂‖ := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
  rcases (Dynamics.jury_saddle_roots_of_pos_iff hroots hJ1).mpr hJ2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨z₁, z₂, (heq z₁).mpr (Or.inl rfl), (heq z₂).mpr (Or.inr rfl), h1, h2⟩
  · exact ⟨z₂, z₁, (heq z₂).mpr (Or.inr rfl), (heq z₁).mpr (Or.inl rfl), h2, h1⟩

/-- Boundary Jury criterion (`G.realSpectralRadius = 1`): all three Jury quantities are
nonnegative and at least one vanishes. -/
theorem realSpectralRadius_eq_one_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.realSpectralRadius = 1 ↔
      (0 ≤ juryOne G ∧ 0 ≤ juryTwo G ∧ 0 ≤ juryThree G) ∧
        (juryOne G = 0 ∨ juryTwo G = 0 ∨ juryThree G = 0) := by
  constructor
  · intro heq
    have hle : G.realSpectralRadius ≤ 1 := heq.le
    have hlt : ¬ (G.realSpectralRadius < 1) := by linarith
    rw [realSpectralRadius_le_one_iff_jury] at hle; rw [realSpectralRadius_lt_one_iff_jury] at hlt
    refine ⟨hle, ?_⟩
    by_contra hpos; push Not at hpos
    exact hlt ⟨lt_of_le_of_ne hle.1 (Ne.symm hpos.1),
      lt_of_le_of_ne hle.2.1 (Ne.symm hpos.2.1), lt_of_le_of_ne hle.2.2 (Ne.symm hpos.2.2)⟩
  · rintro ⟨hle, hzero⟩
    have hnot_lt : ¬ (G.realSpectralRadius < 1) := by
      rw [realSpectralRadius_lt_one_iff_jury]
      rcases hzero with h | h | h <;> intro ⟨h1, h2, h3⟩ <;> linarith
    exact le_antisymm ((realSpectralRadius_le_one_iff_jury G).mpr hle) (not_lt.mp hnot_lt)

/-- Boundary root classification when `juryOne G = 0`: `1` is an eigenvalue and the other
eigenvalue exceeds `1` in modulus if and only if `1 < |G.det|`. -/
theorem juryOne_eq_zero_other_root_gt_one_iff {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : juryOne G = 0) :
    (∃ z : ℂ, (G.map Complex.ofReal).charpoly.eval 1 = 0 ∧
        (G.map Complex.ofReal).charpoly.eval z = 0 ∧ 1 < ‖z‖) ↔ 1 < |G.det| := by
  obtain ⟨z₁, z₂, hroots, heq⟩ := exists_isQuadraticRootPair_fin_two G
  rw [← monicQuadraticEval_one_eq_juryOne] at hJ1
  have h1 : (G.map Complex.ofReal).charpoly.eval 1 = 0 := by
    rcases Dynamics.jury_one_root_other_eq hroots hJ1 with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
      exact (heq 1).mpr (by rw [hz]; first | exact Or.inl rfl | exact Or.inr rfl)
  rw [← Dynamics.jury_one_root_other_norm_gt_one_iff hroots hJ1]
  constructor
  · rintro ⟨z, _, hz, hnorm⟩
    rcases Dynamics.jury_one_root_other_eq hroots hJ1 with ⟨hz1, _⟩ | ⟨hz2, _⟩
    · rcases (heq z).mp hz with rfl | rfl
      · exfalso; rw [hz1] at hnorm; simp at hnorm
      · exact Or.inl ⟨hz1, hnorm⟩
    · rcases (heq z).mp hz with rfl | rfl
      · exact Or.inr ⟨hz2, hnorm⟩
      · exfalso; rw [hz2] at hnorm; simp at hnorm
  · rintro (⟨_, h2⟩ | ⟨_, h1'⟩)
    · exact ⟨z₂, h1, (heq z₂).mpr (Or.inr rfl), h2⟩
    · exact ⟨z₁, h1, (heq z₁).mpr (Or.inl rfl), h1'⟩

/-- Multiplicity classification of eigenvalue `-1` via `juryTwo G = 0`: `-1` is a simple root iff
`juryTwo G = 0 ∧ G.trace ≠ -2`, and a double root iff `juryTwo G = 0 ∧ G.trace = -2`. -/
theorem juryTwo_eq_zero_neg_one_multiplicity (G : Matrix (Fin 2) (Fin 2) ℝ) :
    ((∃ z₂ : ℂ, Dynamics.IsQuadraticRootPair (-G.trace) G.det (-1) z₂ ∧ z₂ ≠ -1) ↔
        juryTwo G = 0 ∧ G.trace ≠ -2) ∧
      (Dynamics.IsQuadraticRootPair (-G.trace) G.det (-1) (-1) ↔
        juryTwo G = 0 ∧ G.trace = -2) := by
  constructor
  · constructor
    · rintro ⟨z₂, hroots, hne⟩
      have h := (Dynamics.jury_neg_one_single_root_iff hroots).mp (Or.inl ⟨rfl, hne⟩)
      rw [monicQuadraticEval_neg_one_eq_juryTwo] at h
      exact ⟨h.1, fun ht ↦ h.2 (by linarith)⟩
    · rintro ⟨hJ2, htr⟩
      obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (-G.trace) G.det
      rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
      rcases (Dynamics.jury_neg_one_single_root_iff hroots).mpr ⟨hJ2, fun hb ↦ htr (by linarith)⟩
        with ⟨hz, hne⟩ | ⟨hz, hne⟩
      · rw [hz] at hroots; exact ⟨z₂, hroots, hne⟩
      · rw [hz] at hroots; exact ⟨z₁, hroots.symm, hne⟩
  · constructor
    · intro hroots
      have h := (Dynamics.jury_neg_one_double_root_iff hroots).mp ⟨rfl, rfl⟩
      rw [monicQuadraticEval_neg_one_eq_juryTwo] at h
      exact ⟨h.1, by linarith⟩
    · rintro ⟨hJ2, htr⟩
      obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (-G.trace) G.det
      rw [← monicQuadraticEval_neg_one_eq_juryTwo] at hJ2
      obtain ⟨hz1, hz2⟩ := (Dynamics.jury_neg_one_double_root_iff hroots).mpr ⟨hJ2, by linarith⟩
      rwa [hz1, hz2] at hroots

/-! ### 3. Fully Discrete Turing Instability -/

/-- Linear stability of a discrete modal amplification matrix `G`: `G.realSpectralRadius < 1`. -/
def IsStableOnMode (G : Matrix (Fin 2) (Fin 2) ℝ) : Prop := G.realSpectralRadius < 1

/-- Definitional unfolding of `IsStableOnMode`. -/
theorem isStableOnMode_def (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStableOnMode G = (G.realSpectralRadius < 1) := rfl

@[simp, grind =] theorem isStableOnMode_iff {G : Matrix (Fin 2) (Fin 2) ℝ} :
    IsStableOnMode G ↔ G.realSpectralRadius < 1 := Iff.rfl

/-- Jury characterization of `IsStableOnMode`. -/
theorem isStableOnMode_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStableOnMode G ↔ 0 < juryOne G ∧ 0 < juryTwo G ∧ 0 < juryThree G :=
  realSpectralRadius_lt_one_iff_jury G

/-- Schur-stability equivalence for `IsStableOnMode`. -/
theorem isStableOnMode_iff_isSchurStable (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStableOnMode G ↔ G.IsSchurStable := by
  rw [isStableOnMode_iff_jury, isSchurStable_iff_jury]

/-- Linear instability of a discrete modal amplification matrix `G`: `1 < G.realSpectralRadius`. -/
def IsUnstableOnMode (G : Matrix (Fin 2) (Fin 2) ℝ) : Prop := 1 < G.realSpectralRadius

/-- Definitional unfolding of `IsUnstableOnMode`. -/
theorem isUnstableOnMode_def (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsUnstableOnMode G = (1 < G.realSpectralRadius) := rfl

@[simp, grind =] theorem isUnstableOnMode_iff {G : Matrix (Fin 2) (Fin 2) ℝ} :
    IsUnstableOnMode G ↔ 1 < G.realSpectralRadius := Iff.rfl

/-- Jury characterization of `IsUnstableOnMode`. -/
theorem isUnstableOnMode_iff_jury (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsUnstableOnMode G ↔ juryOne G < 0 ∨ juryTwo G < 0 ∨ juryThree G < 0 :=
  one_lt_realSpectralRadius_iff_jury G

/-- Mutual exclusivity of `IsStableOnMode` and `IsUnstableOnMode`. -/
theorem IsStableOnMode.not_isUnstableOnMode {G : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsStableOnMode G) : ¬ IsUnstableOnMode G := by
  rw [isStableOnMode_iff] at h; rw [isUnstableOnMode_iff]; linarith

/-- Fully discrete Turing instability: `ρ(G(0)) < 1` and `∃ μ > 0, ρ(G(μ)) > 1`. -/
def HasDiscreteTuringInstability (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (G 0).realSpectralRadius < 1 ∧ ∃ μ > 0, 1 < (G μ).realSpectralRadius

/-- Definitional unfolding of `HasDiscreteTuringInstability`. -/
theorem hasDiscreteTuringInstability_def (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstability G =
      ((G 0).realSpectralRadius < 1 ∧ ∃ μ > 0, 1 < (G μ).realSpectralRadius) := rfl

@[simp, grind =] theorem hasDiscreteTuringInstability_iff {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    HasDiscreteTuringInstability G ↔
      (G 0).realSpectralRadius < 1 ∧ ∃ μ > 0, 1 < (G μ).realSpectralRadius := Iff.rfl

/-- Jury equivalence for `HasDiscreteTuringInstability`. -/
theorem hasDiscreteTuringInstability_iff_jury (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstability G ↔
      (0 < juryOne (G 0) ∧ 0 < juryTwo (G 0) ∧ 0 < juryThree (G 0)) ∧
        ∃ μ > 0, juryOne (G μ) < 0 ∨ juryTwo (G μ) < 0 ∨ juryThree (G μ) < 0 := by
  rw [hasDiscreteTuringInstability_iff, realSpectralRadius_lt_one_iff_jury]
  exact and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    one_lt_realSpectralRadius_iff_jury (G μ)

/-- Complex spectral-radius characterization of `HasDiscreteTuringInstability`. -/
theorem hasDiscreteTuringInstability_iff_spectralRadius (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstability G ↔
      spectralRadius ℂ ((G 0).map Complex.ofRealHom) < 1 ∧
        ∃ μ > 0, (1 : ℝ≥0∞) < spectralRadius ℂ ((G μ).map Complex.ofRealHom) := by
  rw [hasDiscreteTuringInstability_iff_jury, spectralRadius_lt_one_iff_jury]
  exact and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    (one_lt_spectralRadius_iff_jury (G μ)).symm

/-- Subset-restricted fully discrete Turing instability on `M : Set ℝ`. -/
def HasDiscreteTuringInstabilityOn (M : Set ℝ) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (G 0).realSpectralRadius < 1 ∧ ∃ μ ∈ M, 0 < μ ∧ 1 < (G μ).realSpectralRadius

/-- Definitional unfolding of `HasDiscreteTuringInstabilityOn`. -/
theorem hasDiscreteTuringInstabilityOn_def (M : Set ℝ) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstabilityOn M G =
      ((G 0).realSpectralRadius < 1 ∧ ∃ μ ∈ M, 0 < μ ∧ 1 < (G μ).realSpectralRadius) := rfl

@[simp, grind =] theorem hasDiscreteTuringInstabilityOn_iff {M : Set ℝ}
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} : HasDiscreteTuringInstabilityOn M G ↔
      (G 0).realSpectralRadius < 1 ∧ ∃ μ ∈ M, 0 < μ ∧ 1 < (G μ).realSpectralRadius := Iff.rfl

/-- Jury equivalence for `HasDiscreteTuringInstabilityOn`. -/
theorem hasDiscreteTuringInstabilityOn_iff_jury (M : Set ℝ) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstabilityOn M G ↔
      (0 < juryOne (G 0) ∧ 0 < juryTwo (G 0) ∧ 0 < juryThree (G 0)) ∧
        ∃ μ ∈ M, 0 < μ ∧ (juryOne (G μ) < 0 ∨ juryTwo (G μ) < 0 ∨ juryThree (G μ) < 0) := by
  rw [hasDiscreteTuringInstabilityOn_iff, realSpectralRadius_lt_one_iff_jury]
  exact and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ one_lt_realSpectralRadius_iff_jury (G μ)

/-- Monotonicity of `HasDiscreteTuringInstabilityOn` under inclusion of mode sets. -/
theorem hasDiscreteTuringInstabilityOn_mono {M₁ M₂ : Set ℝ} (hsub : M₁ ⊆ M₂)
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h : HasDiscreteTuringInstabilityOn M₁ G) :
    HasDiscreteTuringInstabilityOn M₂ G :=
  ⟨h.1, let ⟨μ, hμ, hpos, hrad⟩ := h.2; ⟨μ, hsub hμ, hpos, hrad⟩⟩

/-- Equivalence between `HasDiscreteTuringInstabilityOn Set.univ` and
`HasDiscreteTuringInstability`. -/
theorem hasDiscreteTuringInstabilityOn_univ_iff (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasDiscreteTuringInstabilityOn Set.univ G ↔ HasDiscreteTuringInstability G := by
  simp [hasDiscreteTuringInstabilityOn_iff, hasDiscreteTuringInstability_iff]

/-- Restriction to any mode subset implies unrestricted discrete Turing instability. -/
theorem HasDiscreteTuringInstabilityOn.hasDiscreteTuringInstability {M : Set ℝ}
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h : HasDiscreteTuringInstabilityOn M G) :
    HasDiscreteTuringInstability G :=
  (hasDiscreteTuringInstabilityOn_univ_iff G).mp
    (hasDiscreteTuringInstabilityOn_mono (Set.subset_univ M) h)

/-! ### 4. Discrete Amplification Non-Vacuity Witnesses -/

/-- Concrete non-diagonal discrete amplification families witnessing `HasDiscreteTuringInstability`
via `juryOne (G 1) < 0` and via `juryTwo (G 1) < 0`. -/
theorem exists_discrete_turing_instability_witnesses :
    (∃ G : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      G 0 0 1 ≠ 0 ∧ G 0 1 0 ≠ 0 ∧ HasDiscreteTuringInstability G ∧ juryOne (G 1) < 0) ∧
    (∃ G : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      G 0 0 1 ≠ 0 ∧ G 0 1 0 ≠ 0 ∧ HasDiscreteTuringInstability G ∧ juryTwo (G 1) < 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 2 else -4 / 5) else (if j = 0 then 4 / 5 else 1 / 10)
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -3 / 2 else -4 / 5) else (if j = 0 then 4 / 5 else -1 / 10)
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦
    Matrix.diagonal ![1 / (1 + μ / 10), 1 / (1 + 10 * μ)]
  let G₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ B μ * A₁
  let G₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ B μ * A₂
  have hB0 : B 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hG1_0 : G₁ 0 = A₁ := by dsimp [G₁]; rw [hB0, Matrix.one_mul]
  have hG2_0 : G₂ 0 = A₂ := by dsimp [G₂]; rw [hB0, Matrix.one_mul]
  have hJ1_at_1 : juryOne (G₁ 1) < 0 := by
    rw [juryOne_def, Matrix.trace_fin_two, Matrix.det_fin_two]; dsimp [G₁, B, A₁]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.isValue]; norm_num
  have hJ2_at_1 : juryTwo (G₂ 1) < 0 := by
    rw [juryTwo_def, Matrix.trace_fin_two, Matrix.det_fin_two]; dsimp [G₂, B, A₂]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.isValue]; norm_num
  refine ⟨⟨G₁, by rw [hG1_0]; norm_num [A₁], by rw [hG1_0]; norm_num [A₁], ?_, hJ1_at_1⟩,
    ⟨G₂, by rw [hG2_0]; norm_num [A₂], by rw [hG2_0]; norm_num [A₂], ?_, hJ2_at_1⟩⟩
  · rw [hasDiscreteTuringInstability_iff_jury, hG1_0]
    refine ⟨⟨?_, ?_, ?_⟩, 1, zero_lt_one, Or.inl hJ1_at_1⟩
    · rw [juryOne_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num [A₁]
    · rw [juryTwo_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num [A₁]
    · rw [juryThree_def, Matrix.det_fin_two]; norm_num [A₁]
  · rw [hasDiscreteTuringInstability_iff_jury, hG2_0]
    refine ⟨⟨?_, ?_, ?_⟩, 1, zero_lt_one, Or.inr (Or.inl hJ2_at_1)⟩
    · rw [juryOne_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num [A₂]
    · rw [juryTwo_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num [A₂]
    · rw [juryThree_def, Matrix.det_fin_two]; norm_num [A₂]

end Papers.arxiv_2606_23211
