module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2611_11442.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Average

/-!
# Discrete Stokes Schur Complement, Weighted Riesz Matrix, and Spectral Comparison

Formalizes the finite-dimensional matrix algebra, variational identities, zero-mean reduction, and
uniform discrete spectral comparison from Section 4 (`\label{sec:preconditioning}`, `main.tex`
lines 635--770) of Xin--Xie--Gong (`arXiv:2611.11442v2`) under standard Lean axioms:

* `stokesBlockMatrix`, `stokesBlockMatrix_solve_iff`:
  saddle-point block system and Schur elimination `S_h = B_h A_h⁻¹ B_hᵀ`.
* `discreteSchurMatrix`, `dotProduct_discreteSchurMatrix_eq_sSup`,
  `galerkin_discreteSchur_eq_sSup`: variational supremum identity for `qᵀ S_h q` and connection
  to conforming finite-element subspaces `V_h ⊆ H¹₀(Ω)^d`, `Q_{h,0} ⊆ L²₀(Ω)`.
* `discreteRieszMatrix`, `discreteRieszMatrix_posDef`, `discreteRieszMatrix_inv`,
  `dotProduct_discreteRieszMatrix_eq_sInf_isGLB`: weighted Riesz preconditioner
  `R_{δ,h} = (M_p⁻¹ + L_{p,δ_h}⁻¹)⁻¹`, additive inverse `P_δ⁻¹ = M_p⁻¹ + L_{p,δ_h}⁻¹`, and
  exact quadratic minimization identity attained at `φ_* = (M_p + L_p)⁻¹ M_p q`.
* `integral_sq_sub_setAverage_eq`, `kDeltaNormSq_eq_sInf_zeroMean` (`main.tex` lines 710--712):
  subtracting the domain mean from `φ ∈ ℋ_δ(Ω)` reduces `‖q - φ‖_{L²(Ω)}^2` for `q ∈ L²₀(Ω)`
  and leaves weighted gradient energies unchanged.
* `discrete_schur_comparison`, `spectrum_preconditioned_mem_Icc`,
  `conditionNumber_preconditioned_le`: uniform spectral
  bounds and condition number bound `κ(P_δ⁻¹ S_h) ≤ C / c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  WeightedSobolev
open scoped ENNReal InnerProductSpace Matrix

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section DiscreteSchur

/-- Discrete saddle-point Stokes block matrix `[A, Bᵀ; B, 0]`. -/
def stokesBlockMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A Bᵀ B 0

/-- Unfolding identity for `stokesBlockMatrix`. -/
theorem stokesBlockMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    stokesBlockMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by
  unfold stokesBlockMatrix; rfl

@[simp]
theorem stokesBlockMatrix_apply_inl_inl {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    stokesBlockMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by
  rw [stokesBlockMatrix_def, Matrix.fromBlocks_apply₁₁]

@[simp]
theorem stokesBlockMatrix_apply_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    stokesBlockMatrix A B (Sum.inl i) (Sum.inr j) = Bᵀ i j := by
  rw [stokesBlockMatrix_def, Matrix.fromBlocks_apply₁₂]

@[simp]
theorem stokesBlockMatrix_apply_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    stokesBlockMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by
  rw [stokesBlockMatrix_def, Matrix.fromBlocks_apply₂₁]

@[simp]
theorem stokesBlockMatrix_apply_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    stokesBlockMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by
  rw [stokesBlockMatrix_def, Matrix.fromBlocks_apply₂₂]; rfl

/-- Symmetry of the saddle-point block matrix `stokesBlockMatrix A B` when `A` is symmetric. -/
theorem stokesBlockMatrix_isSymm {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (B : Matrix (Fin n) (Fin m) ℝ) :
    (stokesBlockMatrix A B).IsSymm := by
  rw [stokesBlockMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq,
    Matrix.transpose_transpose, Matrix.transpose_zero]

/-- Discrete pressure Schur complement `S_h = B A⁻¹ Bᵀ`. -/
def discreteSchurMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B * A⁻¹ * Bᵀ

/-- Unfolding identity for `discreteSchurMatrix`. -/
theorem discreteSchurMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    discreteSchurMatrix A B = B * A⁻¹ * Bᵀ := by
  unfold discreteSchurMatrix; rfl

@[simp]
theorem discreteSchurMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    discreteSchurMatrix A B i j = (B * A⁻¹ * Bᵀ) i j := by
  rw [discreteSchurMatrix_def]

/-- Elimination of velocity in `stokesBlockMatrix`: solving `[A, Bᵀ; B, 0] (u, p) = (f, g)` is
equivalent to `u = A⁻¹ (f - Bᵀ p)` and `S p = B A⁻¹ f - g`. -/
theorem stokesBlockMatrix_solve_iff {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ)
    (f : Fin m → ℝ) (g : Fin n → ℝ) :
    stokesBlockMatrix A B *ᵥ Sum.elim u p = Sum.elim f g ↔
      u = A⁻¹ *ᵥ (f - Bᵀ *ᵥ p) ∧
      discreteSchurMatrix A B *ᵥ p = B *ᵥ (A⁻¹ *ᵥ f) - g := by
  let _ := hA.isUnit.invertible
  rw [stokesBlockMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have helim : (A *ᵥ (Sum.elim u p ∘ Sum.inl) + Bᵀ *ᵥ (Sum.elim u p ∘ Sum.inr)) ⊕ᵥ
      (B *ᵥ (Sum.elim u p ∘ Sum.inl)) = f ⊕ᵥ g ↔
      A *ᵥ u + Bᵀ *ᵥ p = f ∧ B *ᵥ u = g := by
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      exact funext (Sum.rec (congrFun h1) (congrFun h2))
  rw [helim]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = A⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := by
      have h1' : A *ᵥ u = f - Bᵀ *ᵥ p := eq_sub_of_add_eq h1
      calc u = (A⁻¹ * A) *ᵥ u := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = A⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := by rw [h1']
    refine ⟨hu, ?_⟩
    rw [discreteSchurMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have h1' : A⁻¹ *ᵥ (Bᵀ *ᵥ p) = A⁻¹ *ᵥ f - u := by
      rw [hu, Matrix.mulVec_sub]
      abel
    calc B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p))
        = B *ᵥ (A⁻¹ *ᵥ f - u) := by rw [h1']
      _ = B *ᵥ (A⁻¹ *ᵥ f) - B *ᵥ u := Matrix.mulVec_sub _ _ _
      _ = B *ᵥ (A⁻¹ *ᵥ f) - g := by rw [h2]
  · rintro ⟨hu, hp⟩
    have h1 : A *ᵥ u + Bᵀ *ᵥ p = f := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      abel
    have h2 : B *ᵥ u = g := by
      have hS : B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) = B *ᵥ (A⁻¹ *ᵥ f) - g := by
        simpa [discreteSchurMatrix_def, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hp
      calc B *ᵥ u = B *ᵥ (A⁻¹ *ᵥ (f - Bᵀ *ᵥ p)) := by rw [hu]
        _ = B *ᵥ (A⁻¹ *ᵥ f) - B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
        _ = B *ᵥ (A⁻¹ *ᵥ f) - (B *ᵥ (A⁻¹ *ᵥ f) - g) := by rw [hS]
        _ = g := by abel
    exact ⟨h1, h2⟩

/-- `discreteSchurMatrix A B` is Hermitian (hence symmetric) when `A.PosDef`. -/
theorem discreteSchurMatrix_isHermitian {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (discreteSchurMatrix A B).IsHermitian := by
  rw [discreteSchurMatrix_def]
  have hB : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
  rw [← hB]
  exact (hA.inv.posSemidef.mul_mul_conjTranspose_same B).isHermitian

/-- `discreteSchurMatrix A B` is positive semidefinite when `A.PosDef`. -/
theorem discreteSchurMatrix_posSemidef {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (discreteSchurMatrix A B).PosSemidef := by
  rw [discreteSchurMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial B]
  exact hA.inv.posSemidef.mul_mul_conjTranspose_same B

/-- `discreteSchurMatrix A B` is positive definite when `A.PosDef` and `Bᵀ` has trivial kernel. -/
theorem discreteSchurMatrix_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    (discreteSchurMatrix A B).PosDef := by
  rw [discreteSchurMatrix_def]
  have hBT : (Bᵀ)ᴴ = B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simpa only [hBT] using hA.inv.conjTranspose_mul_mul_same hB

private lemma dotProduct_mulVec_eq_transpose {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose M x]

private lemma mulVec_dotProduct_eq_transpose {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec_eq_transpose, dotProduct_comm]

/-- Quadratic form identity `qᵀ (B A⁻¹ Bᵀ) q = (Bᵀ q)ᵀ A⁻¹ (Bᵀ q)`. -/
theorem dotProduct_discreteSchurMatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → ℝ) :
    q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) =
      (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
  rw [discreteSchurMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq_transpose, ← Matrix.mulVec_mulVec]

/-- Cauchy--Schwarz upper bound for the discrete Schur variational quotient. -/
theorem sq_div_le_dotProduct_discreteSchurMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → ℝ)
    {v : Fin m → ℝ} (hv : v ≠ 0) :
    (q ⬝ᵥ (B *ᵥ v)) ^ 2 / (v ⬝ᵥ (A *ᵥ v)) ≤
      q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) := by
  let _ := hA.isUnit.invertible
  let w : Fin m → ℝ := A⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hAw : A *ᵥ w = Bᵀ *ᵥ q := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hqBv : q ⬝ᵥ (B *ᵥ v) = w ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec_eq_transpose, ← hAw, dotProduct_comm,
      dotProduct_mulVec_eq_transpose, show Aᵀ = A from hA.isHermitian.eq,
      dotProduct_comm]
  have hwAw : w ⬝ᵥ (A *ᵥ w) = q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) := by
    rw [dotProduct_discreteSchurMatrix_mulVec, ← hAw, dotProduct_comm,
      show A⁻¹ *ᵥ (A *ᵥ w) = w by
        rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]]
  have hcs := hA.star_dotProduct_mulVec_mul_le w v
  simp only [star_trivial] at hcs
  have hsq : (w ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (w ⬝ᵥ (A *ᵥ w)) * (v ⬝ᵥ (A *ᵥ v)) := by
    simpa only [sq] using hcs
  have hv_pos : 0 < v ⬝ᵥ (A *ᵥ v) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  rw [hqBv, div_le_iff₀ hv_pos, ← hwAw]
  exact hsq

/-- **Discrete Schur variational identity**:
`qᵀ (B A⁻¹ Bᵀ) q = sup_{v ≠ 0} (qᵀ B v)² / (vᵀ A v)`. -/
theorem dotProduct_discreteSchurMatrix_eq_sSup {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → ℝ) :
    q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) =
      sSup {r : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧
        r = (q ⬝ᵥ (B *ᵥ v)) ^ 2 / (v ⬝ᵥ (A *ᵥ v))} := by
  let S : Set ℝ := {r : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧
    r = (q ⬝ᵥ (B *ᵥ v)) ^ 2 / (v ⬝ᵥ (A *ᵥ v))}
  change q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) = sSup S
  let _ := hA.isUnit.invertible
  by_cases hBq : Bᵀ *ᵥ q = 0
  · have hS0 : q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) = 0 := by
      rw [dotProduct_discreteSchurMatrix_mulVec, hBq, zero_dotProduct]
    rw [hS0]
    by_cases hSne : S.Nonempty
    · refine le_antisymm ?_ (csSup_le hSne ?_)
      · rcases hSne with ⟨r, v, hv, rfl⟩
        have hr0 : (q ⬝ᵥ (B *ᵥ v)) ^ 2 / (v ⬝ᵥ (A *ᵥ v)) = 0 := by
          have h1 : q ⬝ᵥ (B *ᵥ v) = 0 := by
            rw [dotProduct_mulVec_eq_transpose, hBq, zero_dotProduct]
          simp [h1]
        rw [← hr0]
        refine le_csSup ⟨0, ?_⟩ ⟨v, hv, rfl⟩
        rintro _ ⟨w, _, rfl⟩
        have h1 : q ⬝ᵥ (B *ᵥ w) = 0 := by
          rw [dotProduct_mulVec_eq_transpose, hBq, zero_dotProduct]
        simp [h1]
      · rintro _ ⟨v, _, rfl⟩
        have h1 : q ⬝ᵥ (B *ᵥ v) = 0 := by
          rw [dotProduct_mulVec_eq_transpose, hBq, zero_dotProduct]
        simp [h1]
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]
  · let w : Fin m → ℝ := A⁻¹ *ᵥ (Bᵀ *ᵥ q)
    have hAw : A *ᵥ w = Bᵀ *ᵥ q := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hBq
      rw [← hAw, hw0, Matrix.mulVec_zero]
    have hwAw_pos : 0 < w ⬝ᵥ (A *ᵥ w) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_ne
    have hw_val :
        (q ⬝ᵥ (B *ᵥ w)) ^ 2 / (w ⬝ᵥ (A *ᵥ w)) =
          q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) := by
      have hqBw : q ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := by
        rw [dotProduct_mulVec_eq_transpose, ← hAw, dotProduct_comm,
          dotProduct_mulVec_eq_transpose, show Aᵀ = A from hA.isHermitian.eq,
          dotProduct_comm]
      have hwAw : w ⬝ᵥ (A *ᵥ w) = q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q) := by
        rw [dotProduct_discreteSchurMatrix_mulVec, ← hAw, dotProduct_comm,
          show A⁻¹ *ᵥ (A *ᵥ w) = w by
            rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]]
      rw [hqBw, sq, mul_div_cancel_right₀ _ hwAw_pos.ne', hwAw]
    refine le_antisymm ?_ (csSup_le ⟨_, w, hw_ne, rfl⟩ ?_)
    · rw [← hw_val]
      refine le_csSup ⟨q ⬝ᵥ (discreteSchurMatrix A B *ᵥ q), ?_⟩ ⟨w, hw_ne, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      exact sq_div_le_dotProduct_discreteSchurMatrix hA B q hv
    · rintro _ ⟨v, hv, rfl⟩
      exact sq_div_le_dotProduct_discreteSchurMatrix hA B q hv

/-- Velocity stiffness matrix `(A_h)_{ij} = ⟪∇φ_i, ∇φ_j⟫_{L²(Ω)}` for a finite basis
`φ : Fin m → SobolevH10Vec Ω`. -/
def stiffnessMatrix {d m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin m → SobolevH10Vec Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪sobolevGradL (sobolevH10VecInclL (φ i)),
    sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ

/-- Unfolding identity for `stiffnessMatrix`. -/
theorem stiffnessMatrix_def {d m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin m → SobolevH10Vec Ω) :
    stiffnessMatrix Ω φ = Matrix.of fun i j ↦
      ⟪sobolevGradL (sobolevH10VecInclL (φ i)),
        sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ := by
  unfold stiffnessMatrix; rfl

@[simp]
theorem stiffnessMatrix_apply {d m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin m → SobolevH10Vec Ω) (i j : Fin m) :
    stiffnessMatrix Ω φ i j = ⟪sobolevGradL (sobolevH10VecInclL (φ i)),
      sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ := by
  unfold stiffnessMatrix; rfl

private lemma inner_sobolevGradL_comm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH1Vec Ω) :
    ⟪sobolevGradL u, sobolevGradL v⟫_ℝ = ⟪sobolevGradL v, sobolevGradL u⟫_ℝ :=
  real_inner_comm _ _

private lemma sobolevH10VecInclL_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : SobolevH10Vec Ω) :
    sobolevH10VecInclL (c • u) = c • sobolevH10VecInclL u :=
  sobolevH10VecInclL.map_smul c u

private lemma sobolevDivH10L_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : SobolevH10Vec Ω) :
    sobolevDivH10L (c • u) = c • sobolevDivH10L u :=
  sobolevDivH10L.map_smul c u

private lemma sobolevH10VecInclL_sum_smul {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin m → SobolevH10Vec Ω) (v : Fin m → ℝ) :
    sobolevH10VecInclL (∑ j, v j • φ j) = ∑ j, v j • sobolevH10VecInclL (φ j) := by
  rw [_root_.map_sum sobolevH10VecInclL (fun j ↦ v j • φ j) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevH10VecInclL.map_smul]

private lemma sobolevGradL_sum_smul {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : Fin m → SobolevH1Vec Ω) (v : Fin m → ℝ) :
    sobolevGradL (∑ j, v j • g j) = ∑ j, v j • sobolevGradL (g j) := by
  rw [_root_.map_sum sobolevGradL (fun j ↦ v j • g j) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevGradL.map_smul]

private lemma sobolevGradL_incl_sum_smul {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin m → SobolevH10Vec Ω) (v : Fin m → ℝ) :
    sobolevGradL (sobolevH10VecInclL (∑ j, v j • φ j)) =
      ∑ j, v j • sobolevGradL (sobolevH10VecInclL (φ j)) := by
  rw [sobolevH10VecInclL_sum_smul, sobolevGradL_sum_smul]

private lemma sobolevDivH10L_sum_smul {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin m → SobolevH10Vec Ω) (v : Fin m → ℝ) :
    sobolevDivH10L (∑ j, v j • φ j) = ∑ j, v j • sobolevDivH10L (φ j) := by
  rw [_root_.map_sum sobolevDivH10L (fun j ↦ v j • φ j) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevDivH10L.map_smul]

private lemma dotProduct_mulVec_sum {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin n → ℝ) (v : Fin m → ℝ) :
    q ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, q i * (M i j * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma dotProduct_sobolevGradL_gram_mulVec {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : Fin m → SobolevH1Vec Ω) (v : Fin m → ℝ) :
    ∑ i, ∑ j, v i * (⟪sobolevGradL (g i), sobolevGradL (g j)⟫_ℝ * v j) =
      ‖∑ j, v j • sobolevGradL (g j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

private lemma dotProduct_lp2_gram_mulVec {d m n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (p : Fin n → Lp ℝ 2 μ) (u : Fin m → Lp ℝ 2 μ) (q : Fin n → ℝ) (v : Fin m → ℝ) :
    ∑ i, ∑ j, q i * (-⟪p i, u j⟫_ℝ * v j) = -⟪∑ i, q i • p i, ∑ j, v j • u j⟫_ℝ := by
  rw [sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Quadratic form of `stiffnessMatrix`: `vᵀ A_h v = ‖∇(∑ j, v_j φ_j)‖_{L²(Ω)}²`. -/
theorem dotProduct_stiffnessMatrix_mulVec {d m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (φ : Fin m → SobolevH10Vec Ω)
    (v : Fin m → ℝ) :
    v ⬝ᵥ (stiffnessMatrix Ω φ *ᵥ v) =
      ‖sobolevGradL (sobolevH10VecInclL (∑ j, v j • φ j))‖ ^ 2 := by
  rw [dotProduct_mulVec_sum, sobolevGradL_incl_sum_smul]
  have h1 : ∀ i j, stiffnessMatrix Ω φ i j =
      ⟪sobolevGradL (sobolevH10VecInclL (φ i)),
        sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ := stiffnessMatrix_apply Ω φ
  simp_rw [h1]
  exact dotProduct_sobolevGradL_gram_mulVec (fun j ↦ sobolevH10VecInclL (φ j)) v

/-- `stiffnessMatrix Ω φ` is positive semidefinite. -/
theorem stiffnessMatrix_posSemidef {d m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin m → SobolevH10Vec Ω) :
    (stiffnessMatrix Ω φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
      star_trivial]
    exact inner_sobolevGradL_comm _ _
  · rw [star_trivial, dotProduct_stiffnessMatrix_mulVec]
    exact sq_nonneg _

/-- `stiffnessMatrix Ω φ` is positive definite when `Ω` is bounded and `φ` is linearly
independent in `H¹₀(Ω)^d`. -/
theorem stiffnessMatrix_posDef {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : Fin m → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (stiffnessMatrix Ω φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (stiffnessMatrix_posSemidef Ω φ).isHermitian ?_
  intro v hv
  rw [star_trivial, dotProduct_stiffnessMatrix_mulVec]
  refine sq_pos_of_ne_zero ?_
  intro hgrad0
  have hlin : ∑ j, v j • φ j = 0 :=
    (sobolevGradL_sobolevH10VecInclL_eq_zero_iff hΩ_bdd _).mp (norm_eq_zero.mp hgrad0)
  exact hv (funext fun i ↦ linearIndependent_iff'.mp hφ Finset.univ v hlin i (Finset.mem_univ i))

/-- Pressure-velocity divergence coupling matrix `(B_h)_{ij} = -⟪ψ_i, ∇·φ_j⟫_{L²(Ω)}`. -/
def divergenceCouplingMatrix {d m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → l2ZeroMeanSubmodule Ω) (φ : Fin m → SobolevH10Vec Ω) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ -⟪((ψ i : l2ZeroMeanSubmodule Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
    sobolevDivH10L (φ j)⟫_ℝ

/-- Unfolding identity for `divergenceCouplingMatrix`. -/
theorem divergenceCouplingMatrix_def {d m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → l2ZeroMeanSubmodule Ω) (φ : Fin m → SobolevH10Vec Ω) :
    divergenceCouplingMatrix Ω ψ φ = Matrix.of fun i j ↦
      -⟪((ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (φ j)⟫_ℝ := by
  unfold divergenceCouplingMatrix; rfl

@[simp]
theorem divergenceCouplingMatrix_apply {d m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → l2ZeroMeanSubmodule Ω) (φ : Fin m → SobolevH10Vec Ω)
    (i : Fin n) (j : Fin m) :
    divergenceCouplingMatrix Ω ψ φ i j =
      -⟪((ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (φ j)⟫_ℝ := by
  unfold divergenceCouplingMatrix; rfl

/-- Bilinear evaluation `qᵀ B_h v = -⟪∑ i, q_i ψ_i, ∇·(∑ j, v_j φ_j)⟫_{L²(Ω)}`. -/
theorem dotProduct_divergenceCouplingMatrix_mulVec {d m n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ψ : Fin n → l2ZeroMeanSubmodule Ω)
    (φ : Fin m → SobolevH10Vec Ω) (q : Fin n → ℝ) (v : Fin m → ℝ) :
    q ⬝ᵥ (divergenceCouplingMatrix Ω ψ φ *ᵥ v) =
      -⟪((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (∑ j, v j • φ j)⟫_ℝ := by
  have hp : ((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q i • ((ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [dotProduct_mulVec_sum, hp, sobolevDivH10L_sum_smul φ v]
  have h1 : ∀ i j, divergenceCouplingMatrix Ω ψ φ i j =
      -⟪((ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (φ j)⟫_ℝ := divergenceCouplingMatrix_apply Ω ψ φ
  simp_rw [h1]
  exact dotProduct_lp2_gram_mulVec
    (fun i ↦ ((ψ i : l2ZeroMeanSubmodule Ω) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (fun j ↦ sobolevDivH10L (φ j)) q v

private lemma galerkin_schur_quot_eq {d m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → l2ZeroMeanSubmodule Ω) (φ : Fin m → SobolevH10Vec Ω)
    (q : Fin n → ℝ) (v : Fin m → ℝ) :
    (q ⬝ᵥ (divergenceCouplingMatrix Ω ψ φ *ᵥ v)) ^ 2 /
        (v ⬝ᵥ (stiffnessMatrix Ω φ *ᵥ v)) =
      (⟪((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (∑ j, v j • φ j)⟫_ℝ) ^ 2 /
        ‖sobolevGradL (sobolevH10VecInclL (∑ j, v j • φ j))‖ ^ 2 := by
  have h1 : (q ⬝ᵥ (divergenceCouplingMatrix Ω ψ φ *ᵥ v)) ^ 2 =
      (⟪((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevDivH10L (∑ j, v j • φ j)⟫_ℝ) ^ 2 := by
    rw [dotProduct_divergenceCouplingMatrix_mulVec Ω ψ φ q v, neg_sq]
  have h2 : v ⬝ᵥ (stiffnessMatrix Ω φ *ᵥ v) =
      ‖sobolevGradL (sobolevH10VecInclL (∑ j, v j • φ j))‖ ^ 2 :=
    dotProduct_stiffnessMatrix_mulVec Ω φ v
  exact congrArg₂ (· / ·) h1 h2

/-- **Galerkin discrete Schur variational identity**:
for a conforming velocity basis `φ` of `V_h ⊆ H¹₀(Ω)^d` and pressure basis `ψ` of
`Q_{h,0} ⊆ L²₀(Ω)`, `qᵀ (B_h A_h⁻¹ B_hᵀ) q` equals the supremum of
`(∫_Ω q_h ∇·v_h)² / ‖∇v_h‖²` over nonzero `v_h ∈ V_h`. -/
theorem galerkin_discreteSchur_eq_sSup {d m n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : Fin m → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    (ψ : Fin n → l2ZeroMeanSubmodule Ω) (q : Fin n → ℝ) :
    q ⬝ᵥ (discreteSchurMatrix (stiffnessMatrix Ω φ)
        (divergenceCouplingMatrix Ω ψ φ) *ᵥ q) =
      sSup {r : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧
        r = (⟪((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          sobolevDivH10L (∑ j, v j • φ j)⟫_ℝ) ^ 2 /
          ‖sobolevGradL (sobolevH10VecInclL (∑ j, v j • φ j))‖ ^ 2} := by
  rw [dotProduct_discreteSchurMatrix_eq_sSup (stiffnessMatrix_posDef hΩ_bdd hφ)]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  exact exists_congr fun v ↦ and_congr_right fun _ ↦
    (congrArg (r = ·) (galerkin_schur_quot_eq Ω ψ φ q v)).to_iff

end DiscreteSchur

section DiscreteRiesz

/-- Discrete distance-weighted Riesz preconditioner matrix `R_δ = (M_p⁻¹ + L_p⁻¹)⁻¹`. -/
def discreteRieszMatrix {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M_p⁻¹ + L_p⁻¹)⁻¹

/-- Unfolding identity for `discreteRieszMatrix`. -/
theorem discreteRieszMatrix_def {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ) :
    discreteRieszMatrix M_p L_p = (M_p⁻¹ + L_p⁻¹)⁻¹ := by
  unfold discreteRieszMatrix; rfl

@[simp]
theorem discreteRieszMatrix_apply {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    discreteRieszMatrix M_p L_p i j = (M_p⁻¹ + L_p⁻¹)⁻¹ i j := by
  rw [discreteRieszMatrix_def]

/-- `discreteRieszMatrix M_p L_p` is positive definite whenever `M_p` and `L_p` are. -/
theorem discreteRieszMatrix_posDef {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) :
    (discreteRieszMatrix M_p L_p).PosDef := by
  rw [discreteRieszMatrix_def]
  exact (hM.inv.add hL.inv).inv

/-- Additive inverse formula `R_δ⁻¹ = M_p⁻¹ + L_p⁻¹`. -/
theorem discreteRieszMatrix_inv {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) :
    (discreteRieszMatrix M_p L_p)⁻¹ = M_p⁻¹ + L_p⁻¹ := by
  let _ := (hM.inv.add hL.inv).isUnit.invertible
  rw [discreteRieszMatrix_def, Matrix.inv_inv_of_invertible]

/-- Parallel-sum factorization `R_δ = M_p * (M_p + L_p)⁻¹ * L_p`. -/
theorem discreteRieszMatrix_eq_mul_inv_mul {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) :
    discreteRieszMatrix M_p L_p = M_p * (M_p + L_p)⁻¹ * L_p := by
  let _ := hM.isUnit.invertible
  let _ := hL.isUnit.invertible
  let _ := (hM.add hL).isUnit.invertible
  let _ := (hM.inv.add hL.inv).isUnit.invertible
  rw [discreteRieszMatrix_def]
  refine Matrix.inv_eq_right_inv ?_
  calc (M_p⁻¹ + L_p⁻¹) * (M_p * (M_p + L_p)⁻¹ * L_p)
      = ((M_p⁻¹ * M_p + L_p⁻¹ * M_p) * (M_p + L_p)⁻¹) * L_p := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = ((1 + L_p⁻¹ * M_p) * (M_p + L_p)⁻¹) * L_p := by
          rw [Matrix.inv_mul_of_invertible]
    _ = ((L_p⁻¹ * L_p + L_p⁻¹ * M_p) * (M_p + L_p)⁻¹) * L_p := by
          rw [Matrix.inv_mul_of_invertible]
    _ = L_p⁻¹ * ((L_p + M_p) * (M_p + L_p)⁻¹) * L_p := by
          rw [← Matrix.mul_add]
          simp only [Matrix.mul_assoc]
    _ = L_p⁻¹ * ((M_p + L_p) * (M_p + L_p)⁻¹) * L_p := by
          rw [add_comm L_p M_p]
    _ = L_p⁻¹ * 1 * L_p := by
          rw [Matrix.mul_inv_of_invertible]
    _ = 1 := by
          rw [Matrix.mul_one, Matrix.inv_mul_of_invertible]

/-- Optimal splitting vector `φ_* = (M_p + L_p)⁻¹ M_p q` for the discrete K-functional. -/
def discreteRieszMinimizer {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : Fin n → ℝ :=
  (M_p + L_p)⁻¹ *ᵥ (M_p *ᵥ q)

/-- Unfolding identity for `discreteRieszMinimizer`. -/
theorem discreteRieszMinimizer_def {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) :
    discreteRieszMinimizer M_p L_p q = (M_p + L_p)⁻¹ *ᵥ (M_p *ᵥ q) := by
  unfold discreteRieszMinimizer; rfl

@[simp]
theorem discreteRieszMinimizer_apply {n : ℕ} (M_p L_p : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (i : Fin n) :
    discreteRieszMinimizer M_p L_p q i = ((M_p + L_p)⁻¹ *ᵥ (M_p *ᵥ q)) i := by
  rw [discreteRieszMinimizer_def]

/-- Euler--Lagrange balance identity `M_p (q - φ_*) = L_p φ_*` (`main.tex:720-721`). -/
theorem discreteRieszMinimizer_balance {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) (q : Fin n → ℝ) :
    M_p *ᵥ (q - discreteRieszMinimizer M_p L_p q) =
      L_p *ᵥ discreteRieszMinimizer M_p L_p q := by
  let _ := (hM.add hL).isUnit.invertible
  have hsum : (M_p + L_p) *ᵥ discreteRieszMinimizer M_p L_p q = M_p *ᵥ q := by
    rw [discreteRieszMinimizer_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
  rw [Matrix.add_mulVec] at hsum
  rw [Matrix.mulVec_sub]
  ext i
  have hi : (M_p *ᵥ discreteRieszMinimizer M_p L_p q) i +
      (L_p *ᵥ discreteRieszMinimizer M_p L_p q) i = (M_p *ᵥ q) i := congrFun hsum i
  change (M_p *ᵥ q) i - (M_p *ᵥ discreteRieszMinimizer M_p L_p q) i =
    (L_p *ᵥ discreteRieszMinimizer M_p L_p q) i
  linarith

private lemma dotProduct_symmetric_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec_eq_transpose, show Aᵀ = A from hA.eq, dotProduct_comm]

/-- Exact value of the discrete K-functional at `φ_*`. -/
theorem dotProduct_discreteRieszMatrix_eq_minimizer {n : ℕ}
    {M_p L_p : Matrix (Fin n) (Fin n) ℝ} (hM : M_p.PosDef) (hL : L_p.PosDef) (q : Fin n → ℝ) :
    (q - discreteRieszMinimizer M_p L_p q) ⬝ᵥ
        (M_p *ᵥ (q - discreteRieszMinimizer M_p L_p q)) +
      discreteRieszMinimizer M_p L_p q ⬝ᵥ (L_p *ᵥ discreteRieszMinimizer M_p L_p q) =
      q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) := by
  let _ := hM.isUnit.invertible
  let _ := hL.isUnit.invertible
  let _ := (hM.inv.add hL.inv).isUnit.invertible
  let φ_star := discreteRieszMinimizer M_p L_p q
  let t := L_p *ᵥ φ_star
  have hbal : M_p *ᵥ (q - φ_star) = t := discreteRieszMinimizer_balance hM hL q
  have hq_eq : (M_p⁻¹ + L_p⁻¹) *ᵥ t = q := by
    rw [Matrix.add_mulVec]
    have h1 : M_p⁻¹ *ᵥ t = q - φ_star := by
      rw [← hbal, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    have h2 : L_p⁻¹ *ᵥ t = φ_star := by
      dsimp [t]
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    rw [h1, h2]
    abel
  have ht_eq : t = discreteRieszMatrix M_p L_p *ᵥ q := by
    rw [discreteRieszMatrix_def, ← hq_eq, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  calc (q - φ_star) ⬝ᵥ (M_p *ᵥ (q - φ_star)) + φ_star ⬝ᵥ (L_p *ᵥ φ_star)
      = (q - φ_star) ⬝ᵥ t + φ_star ⬝ᵥ t := by rw [hbal]
    _ = ((q - φ_star) + φ_star) ⬝ᵥ t := (add_dotProduct _ _ _).symm
    _ = q ⬝ᵥ t := by simp only [sub_add_cancel]
    _ = q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) := by rw [ht_eq]

/-- Completing-the-square decomposition of the discrete K-functional around `φ_*`. -/
theorem discreteRieszEnergy_eq_minimizer_add {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) (q φ : Fin n → ℝ) :
    (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) + φ ⬝ᵥ (L_p *ᵥ φ) =
      q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) +
        (φ - discreteRieszMinimizer M_p L_p q) ⬝ᵥ
          ((M_p + L_p) *ᵥ (φ - discreteRieszMinimizer M_p L_p q)) := by
  let φ_star := discreteRieszMinimizer M_p L_p q
  let η := φ - φ_star
  have hqφ : q - φ = (q - φ_star) - η := by
    ext i; dsimp [η]; ring
  have hφ : φ = φ_star + η := by
    ext i; dsimp [η]; ring
  have h1 : (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) =
      (q - φ_star) ⬝ᵥ (M_p *ᵥ (q - φ_star)) - 2 * (η ⬝ᵥ (M_p *ᵥ (q - φ_star))) +
        η ⬝ᵥ (M_p *ᵥ η) := by
    rw [hqφ, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_symmetric_comm hM.isHermitian (q - φ_star) η]
    ring
  have h2 : φ ⬝ᵥ (L_p *ᵥ φ) =
      φ_star ⬝ᵥ (L_p *ᵥ φ_star) + 2 * (η ⬝ᵥ (L_p *ᵥ φ_star)) +
        η ⬝ᵥ (L_p *ᵥ η) := by
    rw [hφ, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_symmetric_comm hL.isHermitian φ_star η]
    ring
  have hcross : η ⬝ᵥ (M_p *ᵥ (q - φ_star)) = η ⬝ᵥ (L_p *ᵥ φ_star) := by
    rw [discreteRieszMinimizer_balance hM hL q]
  have hsum : η ⬝ᵥ ((M_p + L_p) *ᵥ η) =
      η ⬝ᵥ (M_p *ᵥ η) + η ⬝ᵥ (L_p *ᵥ η) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [h1, h2, hcross, ← dotProduct_discreteRieszMatrix_eq_minimizer hM hL q, hsum]
  dsimp [φ_star, η]
  ring

/-- Lower bound `qᵀ R_δ q ≤ (q - φ)ᵀ M_p (q - φ) + φᵀ L_p φ` for all `φ`. -/
theorem dotProduct_discreteRieszMatrix_le {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) (q φ : Fin n → ℝ) :
    q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ≤
      (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) + φ ⬝ᵥ (L_p *ᵥ φ) := by
  rw [discreteRieszEnergy_eq_minimizer_add hM hL q φ]
  have hnn : 0 ≤ (φ - discreteRieszMinimizer M_p L_p q) ⬝ᵥ
      ((M_p + L_p) *ᵥ (φ - discreteRieszMinimizer M_p L_p q)) := by
    simpa only [star_trivial] using
      (hM.add hL).posSemidef.dotProduct_mulVec_nonneg (φ - discreteRieszMinimizer M_p L_p q)
  linarith

/-- Uniqueness of the discrete Riesz minimizer `φ_*`. -/
theorem dotProduct_discreteRieszMatrix_eq_iff {n : ℕ} {M_p L_p : Matrix (Fin n) (Fin n) ℝ}
    (hM : M_p.PosDef) (hL : L_p.PosDef) (q φ : Fin n → ℝ) :
    (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) + φ ⬝ᵥ (L_p *ᵥ φ) =
        q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ↔
      φ = discreteRieszMinimizer M_p L_p q := by
  rw [discreteRieszEnergy_eq_minimizer_add hM hL q φ, add_eq_left]
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < (φ - discreteRieszMinimizer M_p L_p q) ⬝ᵥ
        ((M_p + L_p) *ᵥ (φ - discreteRieszMinimizer M_p L_p q)) := by
      simpa only [star_trivial] using
        (hM.add hL).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · intro h
    rw [h, sub_self, Matrix.mulVec_zero, dotProduct_zero]

/-- **Discrete K-functional minimization identity**: `qᵀ R_δ q` is the greatest lower bound (and
`sInf`) of
`(q - φ)ᵀ M_p (q - φ) + φᵀ L_p φ` over `φ : Fin n → ℝ`. -/
theorem dotProduct_discreteRieszMatrix_isGLB {n : ℕ}
    {M_p L_p : Matrix (Fin n) (Fin n) ℝ} (hM : M_p.PosDef) (hL : L_p.PosDef) (q : Fin n → ℝ) :
    IsGLB
        {r : ℝ | ∃ φ : Fin n → ℝ,
          r = (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) + φ ⬝ᵥ (L_p *ᵥ φ)}
        (q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact dotProduct_discreteRieszMatrix_le hM hL q φ
  · intro b hb
    exact hb ⟨discreteRieszMinimizer M_p L_p q,
      (dotProduct_discreteRieszMatrix_eq_minimizer hM hL q).symm⟩

/-- `sInf` form of the discrete K-functional minimization identity. -/
theorem dotProduct_discreteRieszMatrix_eq_sInf {n : ℕ}
    {M_p L_p : Matrix (Fin n) (Fin n) ℝ} (hM : M_p.PosDef) (hL : L_p.PosDef) (q : Fin n → ℝ) :
    q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) =
      sInf {r : ℝ | ∃ φ : Fin n → ℝ,
        r = (q - φ) ⬝ᵥ (M_p *ᵥ (q - φ)) + φ ⬝ᵥ (L_p *ᵥ φ)} :=
  (dotProduct_discreteRieszMatrix_isGLB hM hL q).csInf_eq
    ⟨_, discreteRieszMinimizer M_p L_p q, rfl⟩ |>.symm

/-- Pressure mass matrix `(M_p)_{ij} = ∫_Ω ψ_i ψ_j dx` on `Q_{h,0}`. -/
def pressureMassMatrix {d n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ i x * ψ j x

/-- Unfolding identity for `pressureMassMatrix`. -/
theorem pressureMassMatrix_def {d n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    pressureMassMatrix Ω ψ = Matrix.of fun i j ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ i x * ψ j x := by
  unfold pressureMassMatrix; rfl

@[simp]
theorem pressureMassMatrix_apply {d n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin n) :
    pressureMassMatrix Ω ψ i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ i x * ψ j x := by
  rw [pressureMassMatrix_def, Matrix.of_apply]

/-- Weighted pressure stiffness matrix
`(L_{p,δ_h})_{ij} = ∫_Ω δ_h² ⟪∇ψ_i, ∇ψ_j⟫ dx`. -/
def weightedPressureStiffnessMatrix {d n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (δ_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    δ_h x ^ 2 * ⟪locWeakGrad Ω (ψ i) x, locWeakGrad Ω (ψ j) x⟫_ℝ

/-- Unfolding identity for `weightedPressureStiffnessMatrix`. -/
theorem weightedPressureStiffnessMatrix_def {d n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (δ_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedPressureStiffnessMatrix Ω δ_h ψ = Matrix.of fun i j ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        δ_h x ^ 2 * ⟪locWeakGrad Ω (ψ i) x, locWeakGrad Ω (ψ j) x⟫_ℝ := by
  unfold weightedPressureStiffnessMatrix; rfl

@[simp]
theorem weightedPressureStiffnessMatrix_apply {d n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (δ_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin n) :
    weightedPressureStiffnessMatrix Ω δ_h ψ i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        δ_h x ^ 2 * ⟪locWeakGrad Ω (ψ i) x, locWeakGrad Ω (ψ j) x⟫_ℝ := by
  rw [weightedPressureStiffnessMatrix_def, Matrix.of_apply]

/-- Quadratic form of `pressureMassMatrix`: `rᵀ M_p r = ∫_Ω (∑ i, r_i ψ_i)²`. -/
theorem dotProduct_pressureMassMatrix_mulVec {d n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (r : Fin n → ℝ) :
    r ⬝ᵥ (pressureMassMatrix Ω ψ *ᵥ r) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (∑ i, r i * ψ i x) ^ 2 := by
  have hint : ∀ i j, Integrable (fun x ↦ r i * r j * (ψ i x * ψ j x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    ((hψ i).integrable_mul (hψ j)).const_mul (r i * r j)
  have hpt : (fun x ↦ (∑ i, r i * ψ i x) ^ 2) =
      fun x ↦ ∑ i, ∑ j, r i * r j * (ψ i x * ψ j x) := by
    funext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, pressureMassMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

private lemma locWeakGrad_finset_sum_ae {d n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ∀ i, MemW1pLoc 2 Ω (ψ i))
    (r : Fin n → ℝ) :
    locWeakGrad Ω (fun x ↦ ∑ i, r i * ψ i x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i, r i • locWeakGrad Ω (ψ i) x := by
  have hsum_raw : HasWeakFDerivOn volume Ω (fun x ↦ ∑ i, (r i • ψ i) x)
      (fun x ↦ ∑ i, r i • innerSL ℝ (locWeakGrad Ω (ψ i) x)) :=
    HasWeakFDerivOn.sum Finset.univ fun i _ ↦
      (hψ i).hasWeakFDerivOn.const_smul (r i)
  have hsum : HasWeakFDerivOn volume Ω (fun x ↦ ∑ i, r i * ψ i x)
      (fun x ↦ innerSL ℝ (∑ i, r i • locWeakGrad Ω (ψ i) x)) := by
    refine (hsum_raw.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    · simp [smul_eq_mul]
    · simp only [map_sum, map_smul]
  have hloc := locWeakGrad_ae_eq_of_hasWeakFDerivOn hsum
  filter_upwards [hloc] with x hx
  exact hx

/-- Quadratic form of `weightedPressureStiffnessMatrix`:
`φᵀ L_{p,δ_h} φ = ∫_Ω ‖δ_h • ∇(∑ i, φ_i ψ_i)‖²`. -/
theorem dotProduct_weightedPressureStiffnessMatrix_mulVec {d n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {δ_h : EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_loc : ∀ i, MemW1pLoc 2 Ω (ψ i))
    (hψ_grad : ∀ i, MemLp (fun x ↦ δ_h x • locWeakGrad Ω (ψ i) x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (r : Fin n → ℝ) :
    r ⬝ᵥ (weightedPressureStiffnessMatrix Ω δ_h ψ *ᵥ r) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖δ_h x • locWeakGrad Ω (fun y ↦ ∑ i, r i * ψ i y) x‖ ^ 2 := by
  have hgrad_ae := locWeakGrad_finset_sum_ae hψ_loc r
  have hint : ∀ i j, Integrable (fun x ↦ r i * r j *
      (δ_h x ^ 2 * ⟪locWeakGrad Ω (ψ i) x, locWeakGrad Ω (ψ j) x⟫_ℝ))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro i j
    have hnorm : Integrable (fun x ↦ ‖δ_h x • locWeakGrad Ω (ψ i) x‖ *
        ‖δ_h x • locWeakGrad Ω (ψ j) x‖)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hψ_grad i).norm.integrable_mul (hψ_grad j).norm
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪δ_h x • locWeakGrad Ω (ψ i) x,
        δ_h x • locWeakGrad Ω (ψ j) x⟫_ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hψ_grad i).aestronglyMeasurable.prodMk (hψ_grad j).aestronglyMeasurable)
    have hint_base : Integrable (fun x ↦ ⟪δ_h x • locWeakGrad Ω (ψ i) x,
        δ_h x • locWeakGrad Ω (ψ j) x⟫_ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hnorm.mono' hmeas (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
    refine (hint_base.const_mul (r i * r j)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hpt : (fun x ↦ ‖δ_h x • ∑ i, r i • locWeakGrad Ω (ψ i) x‖ ^ 2) =
      fun x ↦ ∑ i, ∑ j, r i * r j *
        (δ_h x ^ 2 * ⟪locWeakGrad Ω (ψ i) x, locWeakGrad Ω (ψ j) x⟫_ℝ) := by
    funext x
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hmul : ∀ (a b : ℝ) (f : Fin n → ℝ), a * (b * ∑ k, f k) = ∑ k, a * (b * f k) :=
      fun a b f ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcongr : (fun x ↦
        ‖δ_h x • locWeakGrad Ω (fun y ↦ ∑ i, r i * ψ i y) x‖ ^ 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖δ_h x • ∑ i, r i • locWeakGrad Ω (ψ i) x‖ ^ 2 := by
    filter_upwards [hgrad_ae] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, hpt,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, weightedPressureStiffnessMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- **Galerkin discrete weighted Riesz identity**: on a discrete pressure basis `ψ`, the
quadratic form
`qᵀ R_{δ,h} q` equals the minimum of `‖q_h - φ_h‖_{L²(Ω)}² + ‖δ_h ∇φ_h‖_{L²(Ω)}²`
over `φ : Fin n → ℝ`. -/
theorem galerkin_discreteRiesz_eq_sInf {d n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {δ_h : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_lp : ∀ i, MemLp (ψ i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hψ_loc : ∀ i, MemW1pLoc 2 Ω (ψ i))
    (hψ_grad : ∀ i, MemLp (fun x ↦ δ_h x • locWeakGrad Ω (ψ i) x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hM : (pressureMassMatrix Ω ψ).PosDef)
    (hL : (weightedPressureStiffnessMatrix Ω δ_h ψ).PosDef)
    (q : Fin n → ℝ) :
    q ⬝ᵥ (discreteRieszMatrix (pressureMassMatrix Ω ψ)
        (weightedPressureStiffnessMatrix Ω δ_h ψ) *ᵥ q) =
      sInf {r : ℝ | ∃ φ : Fin n → ℝ,
        r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ((∑ i, q i * ψ i x) - (∑ i, φ i * ψ i x)) ^ 2) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ‖δ_h x • locWeakGrad Ω (fun y ↦ ∑ i, φ i * ψ i y) x‖ ^ 2)} := by
  rw [dotProduct_discreteRieszMatrix_eq_sInf hM hL]
  refine congrArg sInf (Set.ext fun r ↦ ?_)
  change (∃ φ, r = _) ↔ ∃ φ, r = _
  refine exists_congr fun φ ↦ ?_
  have hsub : (fun x ↦ ((∑ i, q i * ψ i x) - (∑ i, φ i * ψ i x)) ^ 2) =
      fun x ↦ (∑ i, (q - φ) i * ψ i x) ^ 2 := by
    funext x
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, ← dotProduct_pressureMassMatrix_mulVec hψ_lp (q - φ),
    ← dotProduct_weightedPressureStiffnessMatrix_mulVec hψ_loc hψ_grad φ]

end DiscreteRiesz

section ZeroMeanReduction

variable {d : ℕ}

/-- Subtracting a constant preserves `IsWeightedEnergy Ω` on a bounded open set `Ω`. -/
theorem isWeightedEnergy_sub_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) (c : ℝ) :
    IsWeightedEnergy Ω (fun x ↦ φ x - c) := by
  have hsub : (fun x ↦ φ x - c) = φ + fun _ ↦ (-c) := by
    funext x; exact sub_eq_add_neg (φ x) c
  rw [hsub]
  exact hφ.add (isWeightedEnergy_const hΩ_bdd (-c))

/-- Subtracting the domain mean `⨍ x in Ω, φ x` preserves `IsWeightedEnergy Ω`. -/
theorem isWeightedEnergy_sub_setAverage {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) :
    IsWeightedEnergy Ω (fun x ↦ φ x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y) :=
  isWeightedEnergy_sub_const hΩ_bdd hφ _

/-- On a bounded nonempty open set `Ω`, subtracting the domain average gives integral zero. -/
theorem setIntegral_sub_setAverage_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_int : IntegrableOn φ (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  let c : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y
  have hc_int : IntegrableOn (fun _ ↦ c) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrableOn_const hΩ_bdd.measure_lt_top.ne
  rw [integral_sub hφ_int hc_int, setIntegral_const, smul_eq_mul, Measure.real_def]
  have havg : c * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y := by
    dsimp [c]
    rw [setAverage_eq, smul_eq_mul, Measure.real_def]
    field_simp [hvol_pos.ne']
  rw [mul_comm, havg, sub_self]

/-- **Orthogonal mean-reduction identity** (`main.tex:710-712`): for `q ∈ L²₀(Ω)` and
`φ ∈ ℋ_δ(Ω)` with domain mean `c = ⨍_Ω φ`,
`∫_Ω (q - (φ - c))² + c² |Ω| = ∫_Ω (q - φ)²`. -/
theorem integral_sq_sub_setAverage_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq0 : q ∈ l2ZeroMeanSubmodule Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) :
    let c : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - (φ x - c)) ^ 2) +
        c ^ 2 * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2 := by
  intro c
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hφ_mem := (isWeightedEnergy_iff Ω φ).mp hφ
  have hφ_int : IntegrableOn φ (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hφ_mem.1.integrable one_le_two
  have hq_int : IntegrableOn (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (Lp.memLp q).integrable one_le_two
  have hφ₀ : IsWeightedEnergy Ω (fun x ↦ φ x - c) := isWeightedEnergy_sub_const hΩ_bdd hφ c
  have hφ₀_mem := (isWeightedEnergy_iff Ω (fun x ↦ φ x - c)).mp hφ₀
  have hdiff_ml : MemLp (fun x ↦ q x - (φ x - c)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp q).sub hφ₀_mem.1
  have hdiff_sq : Integrable (fun x ↦ (q x - (φ x - c)) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hdiff_ml.integrable_sq
  have hdiff_int : Integrable (fun x ↦ q x - (φ x - c))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hdiff_ml.integrable one_le_two
  have hcross_int : Integrable (fun x ↦ 2 * c * (q x - (φ x - c)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hdiff_int.const_mul (2 * c)
  have hc_sq : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ c ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_const _
  have hq_zero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q : _ → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff q).mp hq0 |>.2
  have hφ₀_zero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ x - c) = 0 :=
    setIntegral_sub_setAverage_eq_zero hΩ_bdd hΩ_ne hφ_int
  have hcross_zero :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), 2 * c * (q x - (φ x - c)) = 0 := by
    rw [integral_const_mul, integral_sub hq_int (hφ₀_mem.1.integrable one_le_two),
      hq_zero, hφ₀_zero, sub_self, mul_zero]
  have hpt : (fun x ↦ (q x - φ x) ^ 2) =
      fun x ↦ ((q x - (φ x - c)) ^ 2 - 2 * c * (q x - (φ x - c))) + c ^ 2 := by
    funext x; ring
  have hadd : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((q x - (φ x - c)) ^ 2 - 2 * c * (q x - (φ x - c))) + c ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (q x - (φ x - c)) ^ 2 - 2 * c * (q x - (φ x - c))) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c ^ 2 :=
    integral_add (hdiff_sq.sub hcross_int) hc_sq
  have hsub : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (q x - (φ x - c)) ^ 2 - 2 * c * (q x - (φ x - c))) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - (φ x - c)) ^ 2) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), 2 * c * (q x - (φ x - c)) :=
    integral_sub hdiff_sq hcross_int
  rw [hpt, hadd, hsub, hcross_zero, sub_zero, setIntegral_const, smul_eq_mul, Measure.real_def]
  ring

/-- Removing the mean from `φ ∈ ℋ_δ(Ω)` weakly reduces `∫_Ω (q - φ)²` when
`q ∈ L²₀(Ω)`. -/
theorem integral_sq_sub_setAverage_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq0 : q ∈ l2ZeroMeanSubmodule Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (q x - (φ x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y)) ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2 := by
  have heq := integral_sq_sub_setAverage_eq hΩ_bdd hΩ_ne hq0 hφ
  have hnn : 0 ≤ (⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y) ^ 2 *
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    positivity
  linarith

/-- Removing a nonzero mean strictly reduces `∫_Ω (q - φ)²` when `q ∈ L²₀(Ω)` and `Ω` is
nonempty bounded open. -/
theorem integral_sq_sub_setAverage_lt {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq0 : q ∈ l2ZeroMeanSubmodule Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ)
    (hc : ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y ≠ 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (q x - (φ x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y)) ^ 2 <
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2 := by
  have heq := integral_sq_sub_setAverage_eq hΩ_bdd hΩ_ne hq0 hφ
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  have hpos : 0 < (⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y) ^ 2 *
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    mul_pos (sq_pos_of_ne_zero hc) hvol_pos
  linarith

/-- Subtracting a constant leaves any weighted gradient energy `∫_Ω ‖w • ∇φ‖²`
unchanged. -/
theorem integral_weighted_locWeakGrad_sub_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) (c : ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖w x • locWeakGrad Ω (fun y ↦ φ y - c) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖w x • locWeakGrad Ω φ x‖ ^ 2 := by
  have hsub : (fun y ↦ φ y - c) = φ + fun _ ↦ (-c) := by
    funext y; exact sub_eq_add_neg (φ y) c
  have hφ_mem := (isWeightedEnergy_iff Ω φ).mp hφ
  have hgrad : locWeakGrad Ω (fun y ↦ φ y - c) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] locWeakGrad Ω φ := by
    rw [hsub]
    exact locWeakGrad_ae_eq_of_hasWeakFDerivOn <|
      (hφ_mem.2.1.hasWeakFDerivOn.add (memW1pLoc_const 2 Ω (-c)).hasWeakFDerivOn).congr_ae_deriv
        ((locWeakGrad_const_ae Ω (-c)).mono fun x hx ↦ by simp [hx])
  refine integral_congr_ae ?_
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- Specialized to `w = boundaryDist Ω`, subtracting a constant leaves `∫_Ω ‖δ ∇φ‖²`
unchanged. -/
theorem integral_boundaryDist_locWeakGrad_sub_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) (c : ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω (fun y ↦ φ y - c) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2 :=
  integral_weighted_locWeakGrad_sub_const (boundaryDist Ω) hφ c

/-- **Zero-mean K-functional reduction** (`main.tex:710-712`): for `q ∈ L²₀(Ω)` on a bounded
nonempty open set `Ω`, restricting competitors `φ ∈ ℋ_δ(Ω)` to have zero domain mean leaves
`‖q‖_{K_δ}²` unchanged. -/
theorem kDeltaNormSq_eq_sInf_zeroMean {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq0 : q ∈ l2ZeroMeanSubmodule Ω) :
    kDeltaNormSq Ω q = sInf {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeightedEnergy Ω φ ∧ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ x = 0) ∧
      r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)} := by
  let S₀ : Set ℝ := {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    IsWeightedEnergy Ω φ ∧ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ x = 0) ∧
    r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)}
  have hS₀_ne : S₀.Nonempty := by
    refine ⟨_, 0, isWeightedEnergy_zero Ω, by simp, rfl⟩
  have hS₀_bdd : BddBelow S₀ :=
    ⟨0, by rintro _ ⟨φ, _, _, rfl⟩; positivity⟩
  rw [kDeltaNormSq_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₀_ne ?_
    rintro _ ⟨φ, hφ, _, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨ψ, _, rfl⟩; positivity⟩ ⟨φ, hφ, rfl⟩
  · refine le_csInf ⟨_, 0, isWeightedEnergy_zero Ω, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
    let c : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ y
    let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x - c
    have hφ₀_mem : IsWeightedEnergy Ω φ₀ := isWeightedEnergy_sub_setAverage hΩ_bdd hφ
    have hφ₀_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ₀ x = 0 :=
      setIntegral_sub_setAverage_eq_zero hΩ_bdd hΩ_ne
        (((isWeightedEnergy_iff Ω φ).mp hφ).1.integrable one_le_two)
    have hle1 := integral_sq_sub_setAverage_le hΩ_bdd hΩ_ne hq0 hφ
    have heq2 := integral_boundaryDist_locWeakGrad_sub_const hφ c
    have hmem : ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ₀ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ₀ x‖ ^ 2)) ∈ S₀ :=
      ⟨φ₀, hφ₀_mem, hφ₀_int, rfl⟩
    exact (csInf_le hS₀_bdd hmem).trans (by dsimp [φ₀, c]; linarith)

end ZeroMeanReduction

section SpectralComparison

/-- **Uniform discrete spectral comparison** (`\label{eq:discrete_schur_comparison}`,
`main.tex:743-758`): combining discrete-to-continuous comparison bounds for `S` (against
`gradNegNorm`) and `R` (against `kDeltaNorm`) with the continuous equivalence
`c_cont * ‖q‖_{K_δ}² ≤ ‖∇q‖_{-1,Ω}² ≤ C_cont * ‖q‖_{K_δ}²` yields
`(c₁ * c_cont / C₂) * qᵀ R q ≤ qᵀ S q ≤ (C₁ * C_cont / c₂) * qᵀ R q`. -/
theorem discrete_schur_comparison {d n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S R : Matrix (Fin n) (Fin n) ℝ)
    (Q_h : (Fin n → ℝ) → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {c₁ C₁ c₂ C₂ c_cont C_cont : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (hc_cont : 0 < c_cont) (hC_cont : 0 < C_cont)
    (hS : ∀ q : Fin n → ℝ,
      c₁ * gradNegNorm Ω (Q_h q) ^ 2 ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ C₁ * gradNegNorm Ω (Q_h q) ^ 2)
    (hR : ∀ q : Fin n → ℝ,
      c₂ * kDeltaNorm Ω (Q_h q) ^ 2 ≤ q ⬝ᵥ (R *ᵥ q) ∧
      q ⬝ᵥ (R *ᵥ q) ≤ C₂ * kDeltaNorm Ω (Q_h q) ^ 2)
    (hcont : ∀ q : Fin n → ℝ,
      c_cont * kDeltaNorm Ω (Q_h q) ^ 2 ≤ gradNegNorm Ω (Q_h q) ^ 2 ∧
      gradNegNorm Ω (Q_h q) ^ 2 ≤ C_cont * kDeltaNorm Ω (Q_h q) ^ 2)
    (q : Fin n → ℝ) :
    (c₁ * c_cont / C₂) * (q ⬝ᵥ (R *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ (C₁ * C_cont / c₂) * (q ⬝ᵥ (R *ᵥ q)) := by
  have hSq := hS q
  have hRq := hR q
  have hcq := hcont q
  refine ⟨?_, ?_⟩
  · have h1 : (q ⬝ᵥ (R *ᵥ q)) / C₂ ≤ kDeltaNorm Ω (Q_h q) ^ 2 := by
      rw [div_le_iff₀ hC₂]
      linarith [hRq.2]
    calc (c₁ * c_cont / C₂) * (q ⬝ᵥ (R *ᵥ q))
        = (c₁ * c_cont) * ((q ⬝ᵥ (R *ᵥ q)) / C₂) := by ring
      _ ≤ (c₁ * c_cont) * kDeltaNorm Ω (Q_h q) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c₁ * (c_cont * kDeltaNorm Ω (Q_h q) ^ 2) := by ring
      _ ≤ c₁ * gradNegNorm Ω (Q_h q) ^ 2 :=
          mul_le_mul_of_nonneg_left hcq.1 hc₁.le
      _ ≤ q ⬝ᵥ (S *ᵥ q) := hSq.1
  · have h1 : kDeltaNorm Ω (Q_h q) ^ 2 ≤ (q ⬝ᵥ (R *ᵥ q)) / c₂ := by
      rw [le_div_iff₀ hc₂]
      linarith [hRq.1]
    calc q ⬝ᵥ (S *ᵥ q)
        ≤ C₁ * gradNegNorm Ω (Q_h q) ^ 2 := hSq.2
      _ ≤ C₁ * (C_cont * kDeltaNorm Ω (Q_h q) ^ 2) :=
          mul_le_mul_of_nonneg_left hcq.2 hC₁.le
      _ = (C₁ * C_cont) * kDeltaNorm Ω (Q_h q) ^ 2 := by ring
      _ ≤ (C₁ * C_cont) * ((q ⬝ᵥ (R *ᵥ q)) / c₂) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C₁ * C_cont / c₂) * (q ⬝ᵥ (R *ᵥ q)) := by ring

/-- Every generalized eigenpair `S v = μ R v` (equivalently `(R⁻¹ S) v = μ v`, `v ≠ 0`)
under two-sided quadratic form comparison `c (qᵀ R q) ≤ qᵀ S q ≤ C (qᵀ R q)` satisfies
`c ≤ μ ≤ C`. -/
theorem generalizedEigenvalue_mem_Icc_of_quadratic_bounds {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {c C : ℝ}
    (hbound : ∀ q : Fin n → ℝ,
      c * (q ⬝ᵥ (R *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ C * (q ⬝ᵥ (R *ᵥ q)))
    {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (heig : (R⁻¹ * S) *ᵥ v = μ • v) :
    μ ∈ Icc c C := by
  let _ := hR.isUnit.invertible
  have hSR : S *ᵥ v = μ • (R *ᵥ v) := by
    calc S *ᵥ v = (R * (R⁻¹ * S)) *ᵥ v := by
          rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      _ = R *ᵥ ((R⁻¹ * S) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = R *ᵥ (μ • v) := by rw [heig]
      _ = μ • (R *ᵥ v) := Matrix.mulVec_smul _ _ _
  have hq : v ⬝ᵥ (S *ᵥ v) = μ * (v ⬝ᵥ (R *ᵥ v)) := by
    rw [hSR, dotProduct_smul, smul_eq_mul]
  have hvR_pos : 0 < v ⬝ᵥ (R *ᵥ v) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hv
  obtain ⟨hl, hu⟩ := hbound v
  rw [hq] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hvR_pos, le_of_mul_le_mul_right hu hvR_pos⟩

/-- Generalized Rayleigh quotient ratio bound
`(q₁ᵀ S q₁ / q₁ᵀ R q₁) / (q₂ᵀ S q₂ / q₂ᵀ R q₂) ≤ C / c` for nonzero `q₁, q₂`. -/
theorem rayleighRatio_le_of_quadratic_bounds {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {c C : ℝ}
    (hc : 0 < c)
    (hbound : ∀ q : Fin n → ℝ,
      c * (q ⬝ᵥ (R *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ C * (q ⬝ᵥ (R *ᵥ q)))
    {q₁ q₂ : Fin n → ℝ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ((q₁ ⬝ᵥ (S *ᵥ q₁)) / (q₁ ⬝ᵥ (R *ᵥ q₁))) /
      ((q₂ ⬝ᵥ (S *ᵥ q₂)) / (q₂ ⬝ᵥ (R *ᵥ q₂))) ≤ C / c := by
  have h1_pos : 0 < q₁ ⬝ᵥ (R *ᵥ q₁) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hq₁
  have h2_pos : 0 < q₂ ⬝ᵥ (R *ᵥ q₂) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hq₂
  have hu1 : (q₁ ⬝ᵥ (S *ᵥ q₁)) / (q₁ ⬝ᵥ (R *ᵥ q₁)) ≤ C :=
    (div_le_iff₀ h1_pos).2 (hbound q₁).2
  have hl2 : c ≤ (q₂ ⬝ᵥ (S *ᵥ q₂)) / (q₂ ⬝ᵥ (R *ᵥ q₂)) :=
    (le_div_iff₀ h2_pos).2 (hbound q₂).1
  have hnum_nn : 0 ≤ (q₁ ⬝ᵥ (S *ᵥ q₁)) / (q₁ ⬝ᵥ (R *ᵥ q₁)) := by
    have hS1_nn : 0 ≤ q₁ ⬝ᵥ (S *ᵥ q₁) :=
      le_trans (mul_nonneg hc.le h1_pos.le) (hbound q₁).1
    exact div_nonneg hS1_nn h1_pos.le
  have hC_nn : 0 ≤ C := le_trans hnum_nn hu1
  exact div_le_div₀ hC_nn hu1 hc hl2

private lemma spectrum_conj_eq {n : ℕ} {U T : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) :
    spectrum ℝ (U * T * U⁻¹) = spectrum ℝ T := by
  let u := hU.unit
  have hu : (u : Matrix (Fin n) (Fin n) ℝ) = U := rfl
  have hu_inv :
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) = U⁻¹ := by
    rw [← hu]
    exact (Matrix.inv_eq_left_inv u.inv_mul).symm
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  have hcomm : (u : Matrix (Fin n) (Fin n) ℝ) *
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Units.mul_inv]
  have heq : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - U * T * U⁻¹ =
      (u : Matrix (Fin n) (Fin n) ℝ) *
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - T) *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, hu, hu_inv]
  rw [heq]
  constructor
  · intro h
    have h1 := ((u⁻¹.isUnit).mul h).mul u.isUnit
    simp only [mul_assoc, Units.inv_mul, mul_one] at h1
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
  · intro h
    exact (u.isUnit.mul h).mul u⁻¹.isUnit

/-- **Full real spectrum enclosure for `R⁻¹ S`**:
for `R.PosDef` and Hermitian `S` satisfying `c (qᵀ R q) ≤ qᵀ S q ≤ C (qᵀ R q)`, every
eigenvalue `μ ∈ spectrum ℝ (R⁻¹ * S)` lies in `[c, C]`. -/
theorem spectrum_preconditioned_mem_Icc {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hR : R.PosDef)
    {c C : ℝ} (hbound : ∀ q : Fin n → ℝ,
      c * (q ⬝ᵥ (R *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ C * (q ⬝ᵥ (R *ᵥ q))) :
    ∀ μ ∈ spectrum ℝ (R⁻¹ * S), μ ∈ Icc c C := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hR.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul_star : U * star U = 1 := by simp [U]
  have hU_star_mul : star U * U = 1 := by simp [U]
  have hR_spec : R = U * diagonal (hR.isHermitian.eigenvalues) * star U := by
    have hs := hR.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using hs
  let dHalf : Fin n → ℝ := fun i ↦ Real.sqrt (hR.isHermitian.eigenvalues i)
  let dInvHalf : Fin n → ℝ := fun i ↦ (Real.sqrt (hR.isHermitian.eigenvalues i))⁻¹
  have hd_pos : ∀ i, 0 < Real.sqrt (hR.isHermitian.eigenvalues i) := fun i ↦
    Real.sqrt_pos.mpr (hR.eigenvalues_pos i)
  have hdiag_mi : diagonal (fun i ↦ dHalf i * dInvHalf i) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, dHalf, dInvHalf,
      mul_inv_cancel₀ (hd_pos i).ne']
  have hdiag_im : diagonal (fun i ↦ dInvHalf i * dHalf i) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, dHalf, dInvHalf,
      inv_mul_cancel₀ (hd_pos i).ne']
  have hdiag_sq : diagonal (fun i ↦ dHalf i * dHalf i) =
      diagonal (hR.isHermitian.eigenvalues) := by
    ext i j
    simp [Matrix.diagonal_apply, dHalf, Real.mul_self_sqrt (hR.eigenvalues_pos i).le]
  let Rhalf : Matrix (Fin n) (Fin n) ℝ := U * diagonal dHalf * star U
  let RinvHalf : Matrix (Fin n) (Fin n) ℝ := U * diagonal dInvHalf * star U
  have hR_half_mul_inv : Rhalf * RinvHalf = 1 := by
    dsimp [Rhalf, RinvHalf]
    calc (U * diagonal dHalf * star U) * (U * diagonal dInvHalf * star U)
        = U * diagonal dHalf * (star U * U) * diagonal dInvHalf * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal dHalf * diagonal dInvHalf) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * star U := by
            rw [diagonal_mul_diagonal, hdiag_mi, Matrix.mul_one]
      _ = 1 := hU_mul_star
  have hR_inv_mul_half : RinvHalf * Rhalf = 1 := by
    dsimp [Rhalf, RinvHalf]
    calc (U * diagonal dInvHalf * star U) * (U * diagonal dHalf * star U)
        = U * diagonal dInvHalf * (star U * U) * diagonal dHalf * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal dInvHalf * diagonal dHalf) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * star U := by
            rw [diagonal_mul_diagonal, hdiag_im, Matrix.mul_one]
      _ = 1 := hU_mul_star
  have hR_sq : Rhalf * Rhalf = R := by
    dsimp [Rhalf]
    calc (U * diagonal dHalf * star U) * (U * diagonal dHalf * star U)
        = U * diagonal dHalf * (star U * U) * diagonal dHalf * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal dHalf * diagonal dHalf) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * diagonal (hR.isHermitian.eigenvalues) * star U := by
            rw [diagonal_mul_diagonal, hdiag_sq]
      _ = R := hR_spec.symm
  have hRinvHalf_unit : IsUnit RinvHalf :=
    isUnit_iff_exists_inv'.mpr ⟨Rhalf, hR_half_mul_inv⟩
  have hRinvHalf_inv : RinvHalf⁻¹ = Rhalf :=
    Matrix.inv_eq_right_inv hR_inv_mul_half
  have hRinvHalf_herm : RinvHalf.IsHermitian := by
    have hdiag : (diagonal dInvHalf).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint dInvHalf (funext fun i ↦ rfl)
    dsimp [RinvHalf]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]
  have hRhalf_herm : Rhalf.IsHermitian := by
    have hdiag : (diagonal dHalf).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint dHalf (funext fun i ↦ rfl)
    dsimp [Rhalf]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]
  let T : Matrix (Fin n) (Fin n) ℝ := RinvHalf * S * RinvHalf
  have hT_herm : T.IsHermitian := by
    dsimp [T]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hRinvHalf_herm.eq, hS.eq,
      Matrix.mul_assoc]
  have hR_inv_eq : R⁻¹ = RinvHalf * RinvHalf := by
    refine Matrix.inv_eq_right_inv ?_
    calc R * (RinvHalf * RinvHalf) = (Rhalf * Rhalf) * (RinvHalf * RinvHalf) := by rw [hR_sq]
      _ = Rhalf * (Rhalf * RinvHalf) * RinvHalf := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR_half_mul_inv, Matrix.mul_one, hR_half_mul_inv]
  have hconj : R⁻¹ * S = RinvHalf * T * RinvHalf⁻¹ := by
    rw [hR_inv_eq, hRinvHalf_inv]
    dsimp [T]
    calc RinvHalf * RinvHalf * S
        = RinvHalf * RinvHalf * S * 1 := (Matrix.mul_one _).symm
      _ = RinvHalf * RinvHalf * S * (RinvHalf * Rhalf) := by rw [hR_inv_mul_half]
      _ = RinvHalf * (RinvHalf * S * RinvHalf) * Rhalf := by simp only [Matrix.mul_assoc]
  rw [hconj, spectrum_conj_eq hRinvHalf_unit, hT_herm.spectrum_real_eq_range_eigenvalues]
  rintro μ ⟨i, rfl⟩
  let vE : EuclideanSpace ℝ (Fin n) := hT_herm.eigenvectorBasis i
  let v : Fin n → ℝ := vE.ofLp
  have hv_norm : ‖vE‖ = 1 := hT_herm.eigenvectorBasis.orthonormal.1 i
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hv1 : ⟪vE, vE⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hv1
    exact hv1
  have hTeig : T *ᵥ v = hT_herm.eigenvalues i • v := hT_herm.mulVec_eigenvectorBasis i
  have hvTv : v ⬝ᵥ (T *ᵥ v) = hT_herm.eigenvalues i := by
    rw [hTeig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  let q : Fin n → ℝ := RinvHalf *ᵥ v
  have hqSq : q ⬝ᵥ (S *ᵥ q) = v ⬝ᵥ (T *ᵥ v) := by
    dsimp [q, T]
    rw [mulVec_dotProduct_eq_transpose, show RinvHalfᵀ = RinvHalf from hRinvHalf_herm.eq,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hqRq : q ⬝ᵥ (R *ᵥ q) = v ⬝ᵥ v := by
    dsimp [q]
    calc (RinvHalf *ᵥ v) ⬝ᵥ (R *ᵥ (RinvHalf *ᵥ v))
        = v ⬝ᵥ ((RinvHalf * (R * RinvHalf)) *ᵥ v) := by
            rw [mulVec_dotProduct_eq_transpose,
              show RinvHalfᵀ = RinvHalf from hRinvHalf_herm.eq,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
            rw [← hR_sq]
            have h1 : RinvHalf * (Rhalf * Rhalf * RinvHalf) = 1 := by
              calc RinvHalf * (Rhalf * Rhalf * RinvHalf)
                  = RinvHalf * (Rhalf * (Rhalf * RinvHalf)) := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hR_half_mul_inv, Matrix.mul_one, hR_inv_mul_half]
            rw [h1]
      _ = v ⬝ᵥ v := by rw [Matrix.one_mulVec]
  obtain ⟨hl, hu⟩ := hbound q
  rw [hqSq, hqRq, hv_dot, mul_one, hvTv] at hl hu
  exact ⟨hl, hu⟩

/-- **Condition number bound for the preconditioned Schur operator**
(`\label{eq:discrete_schur_comparison}`, `main.tex:754`): for any eigenvalues
`μ_max, μ_min ∈ spectrum ℝ (R⁻¹ * S)`, `μ_max / μ_min ≤ C / c`. -/
theorem conditionNumber_preconditioned_le {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hR : R.PosDef)
    {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ q : Fin n → ℝ,
      c * (q ⬝ᵥ (R *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ C * (q ⬝ᵥ (R *ᵥ q)))
    {μ_max μ_min : ℝ} (hmax : μ_max ∈ spectrum ℝ (R⁻¹ * S))
    (hmin : μ_min ∈ spectrum ℝ (R⁻¹ * S)) :
    μ_max / μ_min ≤ C / c := by
  have h1 := spectrum_preconditioned_mem_Icc hS hR hbound μ_max hmax
  have h2 := spectrum_preconditioned_mem_Icc hS hR hbound μ_min hmin
  have hC_nn : 0 ≤ C := le_trans hc.le (le_trans h1.1 h1.2)
  exact div_le_div₀ hC_nn h1.2 hc h2.1

end SpectralComparison

end Papers.arxiv_2611_11442
