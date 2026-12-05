module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Minimum-Norm EVD Pseudo-Gradient, Tikhonov Regularization, and Simple-Spectrum Differentiability

This module formalizes the eigenvalue decomposition (EVD) backward differentiation theory from
Section 5.2 and Appendix F of Parkina et al., *Fast Differentiable SVD on GPU via Polar
Decomposition* (`arXiv:2609.32505`):

1. **EVD pseudo-gradient optimization problem**: spectral inverse-gap mask `evdGapMask`,
   admissible skew-symmetric perturbations `IsEvdAdmissibleSkew`, feasible symmetric
   candidates `IsEvdPseudoGradCandidate`, and minimum-norm solutions `IsEvdPseudoGrad`
   with `IsLeast` characterization.
2. **Closed-form solution and Pythagorean uniqueness**: `evdPseudoGrad`, symmetry, the
   Lyapunov commutator identity $\Sigma S - S \Sigma = -B$, feasibility, the exact Frobenius
   norm-squared Pythagorean identity, uniqueness, and the SPD specialization.
3. **Tikhonov EVD regularization**: `evdRegGapMask`, `evdRegSkewBlock`, and `evdRegGrad`, joint
   $C^\infty$ smoothness for $\alpha > 0$, convergence to `evdPseudoGrad` as $\alpha \to 0^+$ and
   $\varepsilon \to 0^+$ (covering both $\alpha = \varepsilon^2$ and $\alpha = \varepsilon^{1/2}$),
   and explicit Tikhonov normal-equation and variational minimization optimality for
   $\Sigma S - S \Sigma = -B$.
4. **Classical Giles EVD gradient and simple-spectrum calculus**: `evdClassicalGrad`,
   `symmPart` agreement with `evdPseudoGrad`, local $C^\infty$ EVD branch construction via
   the scaled Cayley map and inverse function theorem
   (`exists_local_smooth_evd_of_injective`), and composite scalar loss differentiability
   (`hasFDerivAt_loss_of_simple_evd`).
5. **Explicit $2 \times 2$ SPD benchmarks**: repeated-eigenvalue strict norm-minimization witness
   and simple-spectrum asymmetric Giles vs. symmetric pseudo-gradient witness.

## Main declarations

* `evdGapMask`, `IsEvdAdmissibleSkew`, `IsEvdPseudoGradCandidate`,
  `IsEvdPseudoGrad`, `isEvdPseudoGrad_iff_isLeast`.
* `evdPseudoGrad`, `isSymm_evdPseudoGrad`, `isSymm_evdPseudoGrad_of_isDiag`,
  `evdSkewBlock_commutator_apply_of_ne`, `evdSkewBlock_commutator_of_injective`,
  `isEvdPseudoGradCandidate_evdPseudoGrad`,
  `frobenius_norm_sq_eq_evdPseudoGrad_add_sub`, `isEvdPseudoGrad_evdPseudoGrad`,
  `isEvdPseudoGrad_iff_eq_evdPseudoGrad`, `existsUnique_isEvdPseudoGrad`,
  `posDef_isEvdPseudoGrad_evdPseudoGrad`.
* `evdRegGapMask`, `evdRegSkewBlock`, `evdRegGrad`, `evdRegGrad_eq_evdRegSkewBlock`,
  `isSymm_evdRegSkewBlock`, `isSymm_evdRegGrad`, `contDiff_evdRegGrad`,
  `tendsto_evdRegGrad_nhdsGT_zero`, `tendsto_evdRegGrad_sq_nhdsGT_zero`,
  `tendsto_evdRegGrad_rpow_half_nhdsGT_zero`, `evdRegSkewBlock_tikhonov_normal_eq`,
  `evdRegSkewBlock_tikhonovObj_sub`, `isMinOn_evdRegSkewBlock_tikhonovObj`,
  `existsUnique_isMinOn_evdRegSkewBlock_tikhonovObj`.
* `evdClassicalGrad`, `evdGapMask_of_injective`, `symmPart_evdClassicalGrad`,
  `inner_evdClassicalGrad_eq_evdPseudoGrad`, `frobeniusGradCLM`,
  `exists_local_smooth_evd_of_injective`, `hasFDerivAt_loss_of_simple_evd`,
  `exists_local_smooth_evd_and_hasFDerivAt_loss`.
* `repeated_eigenvalue_evdPseudoGrad_strict_lt_fin2`,
  `distinct_eigenvalue_evdClassicalGrad_benchmark_fin2`.

## Source correspondence

* Section 5.2 (`\label{subsect:polar_svd}`, `text/backward_svd.tex`):
  `\label{def:minimum-norm-evd-gradient}`, `\label{thm:eigh_backward_blocks}`, commutator equation
  $\Sigma S - S \Sigma = -B$, and Tikhonov regularization (with `\label{alg:svd_pipeline}`).
* Appendix F (`\label{appendix:eigenvalue_dev}`, `appendix.tex`):
  `\label{prop:ed_gradient}`, `\eqref{eq:defK}`, and proof of `\label{thm:eigh_backward_blocks}`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. EVD Gap Mask and Minimum-Norm EVD Pseudo-Gradient Problem -/

section EvdPseudoGradProblem

/-- The spectral inverse-gap mask matrix $K$ associated with $\sigma : n \to \mathbb{R}$, with
entries $K_{ij} = (\sigma_i - \sigma_j)^{-1}$ if $\sigma_i \neq \sigma_j$ and $0$ otherwise. -/
noncomputable def evdGapMask {n : Type*} (σ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if σ i ≠ σ j then (σ i - σ j)⁻¹ else 0

theorem evdGapMask_def {n : Type*} (σ : n → ℝ) :
    evdGapMask σ = Matrix.of fun i j ↦ if σ i ≠ σ j then (σ i - σ j)⁻¹ else 0 := rfl

@[simp, grind =]
theorem evdGapMask_apply {n : Type*} (σ : n → ℝ) (i j : n) :
    evdGapMask σ i j = if σ i ≠ σ j then (σ i - σ j)⁻¹ else 0 := rfl

/-- Every diagonal entry of `evdGapMask` vanishes. -/
theorem evdGapMask_apply_self {n : Type*} (σ : n → ℝ) (i : n) : evdGapMask σ i i = 0 := by
  simp [evdGapMask_apply]

/-- `evdGapMask σ` vanishes on index pairs with equal eigenvalues. -/
theorem evdGapMask_apply_of_eq {n : Type*} {σ : n → ℝ} {i j : n} (h : σ i = σ j) :
    evdGapMask σ i j = 0 := by simp [evdGapMask_apply, h]

/-- On index pairs with distinct eigenvalues, `evdGapMask σ i j = (σ i - σ j)⁻¹`. -/
theorem evdGapMask_apply_of_ne {n : Type*} {σ : n → ℝ} {i j : n} (h : σ i ≠ σ j) :
    evdGapMask σ i j = (σ i - σ j)⁻¹ := by simp [evdGapMask_apply, h]

/-- `evdGapMask σ` is skew-symmetric: `(evdGapMask σ)ᵀ = -evdGapMask σ`. -/
theorem transpose_evdGapMask {n : Type*} (σ : n → ℝ) : (evdGapMask σ)ᵀ = -evdGapMask σ := by
  ext i j; rw [transpose_apply, Matrix.neg_apply]
  by_cases h : σ i = σ j
  · simp [evdGapMask_apply, h]
  · rw [evdGapMask_apply_of_ne (Ne.symm h), evdGapMask_apply_of_ne h,
      show σ j - σ i = -(σ i - σ j) by ring, inv_neg]

/-- When $\sigma$ is injective, `evdGapMask σ i j = if i ≠ j then (σ i - σ j)⁻¹ else 0`. -/
theorem evdGapMask_of_injective {n : Type*} [DecidableEq n] {σ : n → ℝ}
    (hσ : Function.Injective σ) (i j : n) :
    evdGapMask σ i j = if i ≠ j then (σ i - σ j)⁻¹ else 0 := by
  simp [evdGapMask_apply, hσ.ne_iff]

/-- Admissible EVD skew-symmetric perturbation: $\Omega^\top = -\Omega$ and $\Omega_{ij} = 0$
whenever $\sigma_i = \sigma_j$. -/
def IsEvdAdmissibleSkew {n : Type*} (σ : n → ℝ) (Ω : Matrix n n ℝ) : Prop :=
  Ωᵀ = -Ω ∧ ∀ i j, σ i = σ j → Ω i j = 0

theorem isEvdAdmissibleSkew_def {n : Type*} (σ : n → ℝ) (Ω : Matrix n n ℝ) :
    IsEvdAdmissibleSkew σ Ω = (Ωᵀ = -Ω ∧ ∀ i j, σ i = σ j → Ω i j = 0) := rfl

@[simp, grind =]
theorem isEvdAdmissibleSkew_iff {n : Type*} {σ : n → ℝ} {Ω : Matrix n n ℝ} :
    IsEvdAdmissibleSkew σ Ω ↔ Ωᵀ = -Ω ∧ ∀ i j, σ i = σ j → Ω i j = 0 := Iff.rfl

/-- The zero matrix is always an admissible EVD skew-symmetric perturbation. -/
theorem isEvdAdmissibleSkew_zero {n : Type*} (σ : n → ℝ) :
    IsEvdAdmissibleSkew σ (0 : Matrix n n ℝ) := ⟨by simp, fun _ _ _ ↦ rfl⟩

/-- Every admissible EVD skew-symmetric perturbation has zero diagonal entries. -/
theorem IsEvdAdmissibleSkew.apply_self {n : Type*} {σ : n → ℝ} {Ω : Matrix n n ℝ}
    (hΩ : IsEvdAdmissibleSkew σ Ω) (i : n) : Ω i i = 0 := hΩ.2 i i rfl

/-- Feasible symmetric candidate $G$ for the EVD pseudo-gradient at $(V, \sigma)$ with incoming
gradients $(\overline{V}, \overline{\Sigma})$: $G^\top = G$ and
$\langle G, V(\Omega \Sigma - \Sigma \Omega + D)V^\top \rangle_F =
\langle \overline{V}, V\Omega \rangle_F + \langle \overline{\Sigma}, D \rangle_F$ for all diagonal
$D$ and admissible skew-symmetric $\Omega$. -/
def IsEvdPseudoGradCandidate {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar G : Matrix n n ℝ) : Prop :=
  G.IsSymm ∧ ∀ D Ω : Matrix n n ℝ, D.IsDiag → IsEvdAdmissibleSkew σ Ω →
    ⟪G, V * (Ω * diagonal σ - diagonal σ * Ω + D) * Vᵀ⟫_ℝ = ⟪Vbar, V * Ω⟫_ℝ + ⟪Sbar, D⟫_ℝ

theorem isEvdPseudoGradCandidate_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar G : Matrix n n ℝ) :
    IsEvdPseudoGradCandidate V σ Vbar Sbar G =
      (G.IsSymm ∧ ∀ D Ω : Matrix n n ℝ, D.IsDiag → IsEvdAdmissibleSkew σ Ω →
        ⟪G, V * (Ω * diagonal σ - diagonal σ * Ω + D) * Vᵀ⟫_ℝ =
          ⟪Vbar, V * Ω⟫_ℝ + ⟪Sbar, D⟫_ℝ) := rfl

@[simp, grind =]
theorem isEvdPseudoGradCandidate_iff {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} {σ : n → ℝ} {Vbar Sbar G : Matrix n n ℝ} :
    IsEvdPseudoGradCandidate V σ Vbar Sbar G ↔
      G.IsSymm ∧ ∀ D Ω : Matrix n n ℝ, D.IsDiag → IsEvdAdmissibleSkew σ Ω →
        ⟪G, V * (Ω * diagonal σ - diagonal σ * Ω + D) * Vᵀ⟫_ℝ =
          ⟪Vbar, V * Ω⟫_ℝ + ⟪Sbar, D⟫_ℝ := Iff.rfl

/-- Minimum-Frobenius-norm EVD pseudo-gradient predicate at $(V, \sigma)$ for incoming gradients
$(\overline{V}, \overline{\Sigma})$. -/
def IsEvdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar Gstar : Matrix n n ℝ) : Prop :=
  IsEvdPseudoGradCandidate V σ Vbar Sbar Gstar ∧
    ∀ G, IsEvdPseudoGradCandidate V σ Vbar Sbar G → ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2

theorem isEvdPseudoGrad_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar Gstar : Matrix n n ℝ) :
    IsEvdPseudoGrad V σ Vbar Sbar Gstar =
      (IsEvdPseudoGradCandidate V σ Vbar Sbar Gstar ∧
        ∀ G, IsEvdPseudoGradCandidate V σ Vbar Sbar G → ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2) := rfl

@[simp, grind =]
theorem isEvdPseudoGrad_iff {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} {σ : n → ℝ} {Vbar Sbar Gstar : Matrix n n ℝ} :
    IsEvdPseudoGrad V σ Vbar Sbar Gstar ↔
      IsEvdPseudoGradCandidate V σ Vbar Sbar Gstar ∧
        ∀ G, IsEvdPseudoGradCandidate V σ Vbar Sbar G → ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2 := Iff.rfl

/-- Characterization of `IsEvdPseudoGrad` via `IsLeast` on candidate squared norms. -/
theorem isEvdPseudoGrad_iff_isLeast {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar Gstar : Matrix n n ℝ) :
    IsEvdPseudoGrad V σ Vbar Sbar Gstar ↔
      IsEvdPseudoGradCandidate V σ Vbar Sbar Gstar ∧
        IsLeast ((fun G ↦ ‖G‖ ^ 2) '' {G | IsEvdPseudoGradCandidate V σ Vbar Sbar G})
          (‖Gstar‖ ^ 2) := by
  refine ⟨fun ⟨hC, hmin⟩ ↦ ⟨hC, ⟨Gstar, hC, rfl⟩, ?_⟩, fun ⟨hC, _, hlb⟩ ↦ ⟨hC, fun G hG ↦ ?_⟩⟩
  · rintro _ ⟨G, hG, rfl⟩; exact hmin G hG
  · exact hlb ⟨G, hG, rfl⟩

end EvdPseudoGradProblem

/-! ### 2. Closed-Form EVD Pseudo-Gradient, Commutator Equation, and Pythagorean Uniqueness -/

section EvdPseudoGradFormula

private theorem real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private theorem isSymm_conj_right {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (V : Matrix n n ℝ) : (V * P * Vᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

private theorem isSymm_hadamard_skew {n : Type*} {A B : Matrix n n ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) : (A ⊙ B).IsSymm := by
  rw [IsSymm, transpose_hadamard, hA, hB]; ext i j; simp

/-- The closed-form EVD pseudo-gradient
$\overline{M}_\star = V \bigl(\frac{1}{2} K^\top \odot (V^\top \overline{V} - \overline{V}^\top V)
+ \overline{\Sigma}\bigr) V^\top$. -/
noncomputable def evdPseudoGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) : Matrix n n ℝ :=
  V * ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) + Sbar) * Vᵀ

theorem evdPseudoGrad_def {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) :
    evdPseudoGrad V σ Vbar Sbar =
      V * ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) + Sbar) * Vᵀ := rfl

/-- `evdPseudoGrad V σ Vbar Sbar` is symmetric whenever `Sbar` is symmetric. -/
theorem isSymm_evdPseudoGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsSymm) : (evdPseudoGrad V σ Vbar Sbar).IsSymm := by
  have hK : ((evdGapMask σ)ᵀ)ᵀ = -(evdGapMask σ)ᵀ := by
    rw [transpose_transpose, transpose_evdGapMask, neg_neg]
  have hB : (Vᵀ * Vbar - Vbarᵀ * V)ᵀ = -(Vᵀ * Vbar - Vbarᵀ * V) := by
    simp [transpose_sub, transpose_mul]
  exact isSymm_conj_right (((isSymm_hadamard_skew hK hB).smul (1 / 2 : ℝ)).add hSbar) V

/-- `evdPseudoGrad V σ Vbar Sbar` is symmetric whenever `Sbar` is diagonal. -/
theorem isSymm_evdPseudoGrad_of_isDiag {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) : (evdPseudoGrad V σ Vbar Sbar).IsSymm :=
  isSymm_evdPseudoGrad V σ Vbar hSbar.isSymm

/-- Entrywise commutator identity $(\Sigma S - S \Sigma)_{ij} = -B_{ij}$ whenever
$\sigma_i \neq \sigma_j$, for $S = \frac{1}{2} K^\top \odot (V^\top \overline{V} -
\overline{V}^\top V)$ and $B = \frac{1}{2}(V^\top \overline{V} - \overline{V}^\top V)$. -/
theorem evdSkewBlock_commutator_apply_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {i j : n} (hij : σ i ≠ σ j) :
    (diagonal σ * ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))) -
      ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))) * diagonal σ) i j =
      -(((1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)) i j) := by
  have hji : σ j ≠ σ i := Ne.symm hij
  have hsub : σ j - σ i ≠ 0 := sub_ne_zero.mpr hji
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, Matrix.smul_apply,
    hadamard_apply, transpose_apply, evdGapMask_apply_of_ne hji, smul_eq_mul, smul_eq_mul]
  field_simp [hsub]; ring

/-- Full matrix commutator identity $\Sigma S - S \Sigma = -B$ when $\sigma$ is injective. -/
theorem evdSkewBlock_commutator_of_injective {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) {σ : n → ℝ} (hσ : Function.Injective σ) (Vbar : Matrix n n ℝ) :
    diagonal σ * ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))) -
      ((1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))) * diagonal σ =
      -((1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : (Vbarᵀ * V) i i = (Vᵀ * Vbar) i i := by
      rw [← transpose_apply (Vbarᵀ * V) i i, transpose_mul, transpose_transpose]
    rw [Matrix.sub_apply, Matrix.neg_apply, diagonal_mul, mul_diagonal, mul_comm (σ i), sub_self,
      Matrix.smul_apply, Matrix.sub_apply, hdiag, sub_self, smul_zero, neg_zero]
  · rw [Matrix.neg_apply]; exact evdSkewBlock_commutator_apply_of_ne V σ Vbar (hσ.ne hij)

private theorem inner_conj_right_eq {n : Type*} [Fintype n] (G V A : Matrix n n ℝ) :
    ⟪G, V * A * Vᵀ⟫_ℝ = ⟪Vᵀ * G * V, A⟫_ℝ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc (Gᵀ) (V * A) Vᵀ, trace_mul_comm (Gᵀ * (V * A)) Vᵀ]
  simp only [Matrix.mul_assoc]

private theorem inner_commutator_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (σ : n → ℝ) (Ω : Matrix n n ℝ) :
    ⟪H, Ω * diagonal σ - diagonal σ * Ω⟫_ℝ = ⟪H * diagonal σ - diagonal σ * H, Ω⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
  ring

private theorem inner_skew_right_eq {n : Type*} [Fintype n]
    (V Vbar : Matrix n n ℝ) {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    ⟪Vbar, V * Ω⟫_ℝ = ⟪(1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V), Ω⟫_ℝ := by
  have h1 : ⟪Vbar, V * Ω⟫_ℝ = ⟪Vᵀ * Vbar, Ω⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  have h2 : ⟪Vbarᵀ * V, Ω⟫_ℝ = -⟪Vᵀ * Vbar, Ω⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hΩji : Ω j i = -Ω i j := by
      simpa [transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hΩ i) j
    have hVji : (Vbarᵀ * V) j i = (Vᵀ * Vbar) i j := by
      rw [← transpose_apply (Vbarᵀ * V) i j, transpose_mul, transpose_transpose]
    rw [hΩji, hVji]; ring
  rw [h1, frobenius_inner_smul_left, RCLike.conj_to_real, inner_sub_left, h2]; ring

/-- When $V \in O(n)$ and $\overline{\Sigma}$ is diagonal, `evdPseudoGrad V σ Vbar Sbar` is a
feasible symmetric candidate for the EVD pseudo-gradient problem. -/
theorem isEvdPseudoGradCandidate_evdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ)
    (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) :
    IsEvdPseudoGradCandidate V σ Vbar Sbar (evdPseudoGrad V σ Vbar Sbar) := by
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' _ _).mp hV
  set S : Matrix n n ℝ := (1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))
  refine ⟨isSymm_evdPseudoGrad_of_isDiag V σ Vbar hSbar, fun D Ω hD hΩ ↦ ?_⟩
  have hconj : Vᵀ * evdPseudoGrad V σ Vbar Sbar * V = S + Sbar := by
    rw [evdPseudoGrad_def]
    calc Vᵀ * (V * (S + Sbar) * Vᵀ) * V
        = (Vᵀ * V) * (S + Sbar) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = S + Sbar := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
  rw [inner_conj_right_eq, hconj, inner_add_right, inner_commutator_diagonal (S + Sbar),
    inner_skew_right_eq V Vbar hΩ.1]
  congr 1
  · rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hσij : σ i = σ j
    · rw [hΩ.2 i j hσij, mul_zero, mul_zero]
    · have hSij : ((S + Sbar) * diagonal σ - diagonal σ * (S + Sbar)) i j =
          -(diagonal σ * S - S * diagonal σ) i j := by
        rw [Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_diagonal,
          diagonal_mul, Matrix.add_apply, hSbar (fun h ↦ hσij (congrArg σ h))]; ring
      rw [hSij, evdSkewBlock_commutator_apply_of_ne V σ Vbar hσij, neg_neg]
  · rw [inner_add_left]
    have hSD : ⟪S, D⟫_ℝ = 0 := by
      rw [frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [S]
      · rw [hD hij, mul_zero]
    rw [hSD, zero_add]

/-- Exact Frobenius norm-squared Pythagorean identity over EVD pseudo-gradient candidates:
when $V \in O(n)$ and $\overline{\Sigma}$ is diagonal, every candidate $G$ satisfies
$\|G\|_F^2 = \|\overline{M}_\star\|_F^2 + \|G - \overline{M}_\star\|_F^2$. -/
theorem frobenius_norm_sq_eq_evdPseudoGrad_add_sub {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ)
    (Vbar : Matrix n n ℝ) {Sbar G : Matrix n n ℝ} (hSbar : Sbar.IsDiag)
    (hG : IsEvdPseudoGradCandidate V σ Vbar Sbar G) :
    ‖G‖ ^ 2 = ‖evdPseudoGrad V σ Vbar Sbar‖ ^ 2 + ‖G - evdPseudoGrad V σ Vbar Sbar‖ ^ 2 := by
  set Gstar := evdPseudoGrad V σ Vbar Sbar
  have hGstar := isEvdPseudoGradCandidate_evdPseudoGrad hV σ Vbar hSbar
  set B : Matrix n n ℝ := (1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)
  let Ωstar : Matrix n n ℝ := ((evdGapMask σ)ᵀ ⊙ (evdGapMask σ)ᵀ) ⊙ B
  have hΩstar : IsEvdAdmissibleSkew σ Ωstar := by
    refine ⟨?_, fun i j hσij ↦ by simp [Ωstar, evdGapMask_apply, hσij.symm]⟩
    ext i j
    have h1 : (Vᵀ * Vbar) j i = (Vbarᵀ * V) i j := by simp [Matrix.mul_apply, mul_comm]
    have h2 : (Vbarᵀ * V) j i = (Vᵀ * Vbar) i j := by simp [Matrix.mul_apply, mul_comm]
    have hBij : B j i = -B i j := by
      simp only [B, Matrix.smul_apply, Matrix.sub_apply, h1, h2, smul_eq_mul]; ring
    have hKij : evdGapMask σ i j = -evdGapMask σ j i := by
      simpa [transpose_apply, Matrix.neg_apply] using
        congr_fun (congr_fun (transpose_evdGapMask σ) j) i
    simp only [Ωstar, transpose_apply, Matrix.neg_apply, hadamard_apply, hKij, hBij]; ring
  have hcomm_eq : Ωstar * diagonal σ - diagonal σ * Ωstar + Sbar =
      (1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) + Sbar := by
    congr 1; ext i j
    by_cases hσij : σ i = σ j
    · simp [Ωstar, evdGapMask_apply, hσij.symm, mul_diagonal, diagonal_mul]
    · have hji : σ j ≠ σ i := Ne.symm hσij
      have hsub : σ j - σ i ≠ 0 := sub_ne_zero.mpr hji
      rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply]
      simp only [Ωstar, B, hadamard_apply, transpose_apply, Matrix.smul_apply,
        evdGapMask_apply_of_ne hji, smul_eq_mul]
      field_simp [hsub]
  have hVGstar : V * (Ωstar * diagonal σ - diagonal σ * Ωstar + Sbar) * Vᵀ = Gstar := by
    rw [hcomm_eq]; rfl
  have hinnerG := hG.2 Sbar Ωstar hSbar hΩstar
  have hinnerGstar := hGstar.2 Sbar Ωstar hSbar hΩstar
  rw [hVGstar] at hinnerG hinnerGstar
  have horth : ⟪Gstar, G - Gstar⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_comm G Gstar, hinnerG, hinnerGstar, sub_self]
  have hsplit : G = Gstar + (G - Gstar) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]; ring

/-- When $V \in O(n)$ and $\overline{\Sigma}$ is diagonal, `evdPseudoGrad V σ Vbar Sbar` solves
the EVD pseudo-gradient optimization problem. -/
theorem isEvdPseudoGrad_evdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ)
    (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) :
    IsEvdPseudoGrad V σ Vbar Sbar (evdPseudoGrad V σ Vbar Sbar) :=
  ⟨isEvdPseudoGradCandidate_evdPseudoGrad hV σ Vbar hSbar, fun G hG ↦ by
    rw [frobenius_norm_sq_eq_evdPseudoGrad_add_sub hV σ Vbar hSbar hG]
    linarith [sq_nonneg ‖G - evdPseudoGrad V σ Vbar Sbar‖]⟩

/-- When $V \in O(n)$ and $\overline{\Sigma}$ is diagonal, $G$ is an EVD pseudo-gradient if and
only if $G = \mathrm{evdPseudoGrad}(V, \sigma, \overline{V}, \overline{\Sigma})$. -/
theorem isEvdPseudoGrad_iff_eq_evdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ)
    (Vbar : Matrix n n ℝ) {Sbar G : Matrix n n ℝ} (hSbar : Sbar.IsDiag) :
    IsEvdPseudoGrad V σ Vbar Sbar G ↔ G = evdPseudoGrad V σ Vbar Sbar := by
  refine ⟨fun ⟨hC, hmin⟩ ↦ ?_, fun hEq ↦ hEq ▸ isEvdPseudoGrad_evdPseudoGrad hV σ Vbar hSbar⟩
  have hle := hmin (evdPseudoGrad V σ Vbar Sbar)
    (isEvdPseudoGradCandidate_evdPseudoGrad hV σ Vbar hSbar)
  have hpyth := frobenius_norm_sq_eq_evdPseudoGrad_add_sub hV σ Vbar hSbar hC
  have hsq0 : ‖G - evdPseudoGrad V σ Vbar Sbar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖G - evdPseudoGrad V σ Vbar Sbar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Existence and uniqueness of the EVD pseudo-gradient when $V \in O(n)$ and $\overline{\Sigma}$
is diagonal. -/
theorem existsUnique_isEvdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ)
    (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) :
    ∃! G : Matrix n n ℝ, IsEvdPseudoGrad V σ Vbar Sbar G :=
  ⟨evdPseudoGrad V σ Vbar Sbar, isEvdPseudoGrad_evdPseudoGrad hV σ Vbar hSbar,
    fun _ hG ↦ (isEvdPseudoGrad_iff_eq_evdPseudoGrad hV σ Vbar hSbar).mp hG⟩

/-- Symmetric positive-definite specialization: for $M \succ 0$ with orthogonal EVD
$M = V \mathrm{diag}(\sigma) V^\top$ and diagonal $\overline{\Sigma}$, all eigenvalues $\sigma_i$
are strictly positive and `evdPseudoGrad V σ Vbar Sbar` is the unique EVD pseudo-gradient. -/
theorem posDef_isEvdPseudoGrad_evdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {M V : Matrix n n ℝ} {σ : n → ℝ} (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hM : M.PosDef) (hV : V ∈ orthogonalGroup n ℝ) (hEVD : M = V * diagonal σ * Vᵀ)
    (hSbar : Sbar.IsDiag) :
    (∀ i, 0 < σ i) ∧
      IsEvdPseudoGrad V σ Vbar Sbar (evdPseudoGrad V σ Vbar Sbar) ∧
      (∃! G : Matrix n n ℝ, IsEvdPseudoGrad V σ Vbar Sbar G) :=
  ⟨posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV).mp (hEVD ▸ hM)),
    isEvdPseudoGrad_evdPseudoGrad hV σ Vbar hSbar,
    existsUnique_isEvdPseudoGrad hV σ Vbar hSbar⟩

end EvdPseudoGradFormula

/-! ### 3. Tikhonov EVD Regularization: Smoothness and Zero-Limit Convergence -/

section EvdRegularization

/-- Tikhonov-regularized spectral gap mask with entries
$(K_\alpha)_{ij} = (\sigma_i - \sigma_j) / ((\sigma_i - \sigma_j)^2 + \alpha)$. -/
noncomputable def evdRegGapMask {n : Type*} (σ : n → ℝ) (α : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (σ i - σ j) / ((σ i - σ j) ^ 2 + α)

theorem evdRegGapMask_def {n : Type*} (σ : n → ℝ) (α : ℝ) :
    evdRegGapMask σ α = Matrix.of fun i j ↦ (σ i - σ j) / ((σ i - σ j) ^ 2 + α) := rfl

@[simp, grind =]
theorem evdRegGapMask_apply {n : Type*} (σ : n → ℝ) (α : ℝ) (i j : n) :
    evdRegGapMask σ α i j = (σ i - σ j) / ((σ i - σ j) ^ 2 + α) := rfl

/-- Every diagonal entry of `evdRegGapMask` vanishes. -/
theorem evdRegGapMask_apply_self {n : Type*} (σ : n → ℝ) (α : ℝ) (i : n) :
    evdRegGapMask σ α i i = 0 := by simp [evdRegGapMask_apply]

/-- `evdRegGapMask σ α` is skew-symmetric: `(evdRegGapMask σ α)ᵀ = -evdRegGapMask σ α`. -/
theorem transpose_evdRegGapMask {n : Type*} (σ : n → ℝ) (α : ℝ) :
    (evdRegGapMask σ α)ᵀ = -evdRegGapMask σ α := by
  ext i j; rw [transpose_apply, Matrix.neg_apply, evdRegGapMask_apply, evdRegGapMask_apply]; ring

/-- Tikhonov-regularized EVD backward gradient
$\overline{M}_\alpha = V \bigl(\frac{1}{2} K_\alpha^\top \odot (V^\top \overline{V} -
\overline{V}^\top V) + \overline{\Sigma}\bigr) V^\top$. -/
noncomputable def evdRegGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  V * ((1 / 2 : ℝ) • ((evdRegGapMask σ α)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) + Sbar) * Vᵀ

theorem evdRegGrad_def {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) (α : ℝ) :
    evdRegGrad V σ Vbar Sbar α =
      V * ((1 / 2 : ℝ) • ((evdRegGapMask σ α)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) + Sbar) * Vᵀ := rfl

/-- `evdRegGrad V σ Vbar Sbar α` is symmetric whenever `Sbar` is symmetric. -/
theorem isSymm_evdRegGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsSymm) (α : ℝ) : (evdRegGrad V σ Vbar Sbar α).IsSymm := by
  have hK : ((evdRegGapMask σ α)ᵀ)ᵀ = -(evdRegGapMask σ α)ᵀ := by
    rw [transpose_transpose, transpose_evdRegGapMask, neg_neg]
  have hB : (Vᵀ * Vbar - Vbarᵀ * V)ᵀ = -(Vᵀ * Vbar - Vbarᵀ * V) := by
    simp [transpose_sub, transpose_mul]
  exact isSymm_conj_right (((isSymm_hadamard_skew hK hB).smul (1 / 2 : ℝ)).add hSbar) V

/-- `evdRegGrad V σ Vbar Sbar α` is symmetric whenever `Sbar` is diagonal. -/
theorem isSymm_evdRegGrad_of_isDiag {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) (α : ℝ) : (evdRegGrad V σ Vbar Sbar α).IsSymm :=
  isSymm_evdRegGrad V σ Vbar hSbar.isSymm α

private theorem contDiff_of_matrix_entries {n : Type*} [Fintype n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞} {F : E → Matrix n n ℝ}
    (hF : ∀ i j : n, ContDiff ℝ r (fun x ↦ F x i j)) : ContDiff ℝ r F := by
  let e : (n → n → ℝ) ≃L[ℝ] Matrix n n ℝ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hF i j)

private theorem contDiff_matrix_entry {n : Type*} [Fintype n] (i j : n) :
    ContDiff ℝ ⊤ (fun A : Matrix n n ℝ ↦ A i j) := by
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact L.toContinuousLinearMap.contDiff

private theorem contDiff_matrix_mul {n : Type*} [Fintype n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → Matrix n n ℝ}
    (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) : ContDiff ℝ ⊤ (fun x ↦ A x * B x) :=
  contDiff_of_matrix_entries fun i j ↦
    ContDiff.sum fun k _ ↦
      ((contDiff_matrix_entry i k).comp hA).mul ((contDiff_matrix_entry k j).comp hB)

private theorem contDiff_matrix_transpose {n : Type*} [Fintype n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix n n ℝ}
    (hA : ContDiff ℝ ⊤ A) : ContDiff ℝ ⊤ (fun x ↦ (A x)ᵀ) :=
  contDiff_of_matrix_entries fun i j ↦ (contDiff_matrix_entry j i).comp hA

private theorem contDiff_matrix_hadamard {n : Type*} [Fintype n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → Matrix n n ℝ}
    (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) : ContDiff ℝ ⊤ (fun x ↦ A x ⊙ B x) :=
  contDiff_of_matrix_entries fun i j ↦
    ((contDiff_matrix_entry i j).comp hA).mul ((contDiff_matrix_entry i j).comp hB)

/-- For any fixed $\alpha > 0$, `σ ↦ evdRegGapMask σ α` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_evdRegGapMask {n : Type*} [Fintype n] {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (fun σ : n → ℝ ↦ evdRegGapMask σ α) := by
  refine contDiff_of_matrix_entries fun i j ↦ ?_
  have hnum : ContDiff ℝ ⊤ (fun σ : n → ℝ ↦ σ i - σ j) :=
    (contDiff_apply ℝ (fun _ : n ↦ ℝ) i).sub (contDiff_apply ℝ (fun _ : n ↦ ℝ) j)
  exact hnum.div ((hnum.pow 2).add contDiff_const) fun σ ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hα)

/-- For any fixed $\alpha > 0$, `(V, σ, Vbar, Sbar) ↦ evdRegGrad V σ Vbar Sbar α` is jointly
$C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_evdRegGrad {n : Type*} [Fintype n] {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤
      (fun p : Matrix n n ℝ × (n → ℝ) × Matrix n n ℝ × Matrix n n ℝ ↦
        evdRegGrad p.1 p.2.1 p.2.2.1 p.2.2.2 α) := by
  let Dom := Matrix n n ℝ × (n → ℝ) × Matrix n n ℝ × Matrix n n ℝ
  have hV : ContDiff ℝ ⊤ (fun p : Dom ↦ p.1) := contDiff_fst
  have hσ : ContDiff ℝ ⊤ (fun p : Dom ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hVbar : ContDiff ℝ ⊤ (fun p : Dom ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hSbar : ContDiff ℝ ⊤ (fun p : Dom ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hKt := contDiff_matrix_transpose ((contDiff_evdRegGapMask (n := n) hα).comp hσ)
  have hSkew := (contDiff_matrix_mul (contDiff_matrix_transpose hV) hVbar).sub
    (contDiff_matrix_mul (contDiff_matrix_transpose hVbar) hV)
  have hMid := ((contDiff_matrix_hadamard hKt hSkew).const_smul (1 / 2 : ℝ)).add hSbar
  exact contDiff_matrix_mul (contDiff_matrix_mul hV hMid) (contDiff_matrix_transpose hV)

/-- As $\alpha \to 0^+$, `evdRegGapMask σ α` converges to `evdGapMask σ`. -/
theorem tendsto_evdRegGapMask_nhdsGT_zero {n : Type*} (σ : n → ℝ) :
    Tendsto (fun α : ℝ ↦ evdRegGapMask σ α) (𝓝[>] 0) (𝓝 (evdGapMask σ)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases h : σ i = σ j
  · have hzero : (fun α : ℝ ↦ evdRegGapMask σ α i j) = fun _ ↦ 0 := by
      funext α; simp [evdRegGapMask_apply, h]
    rw [hzero, evdGapMask_apply_of_eq h]; exact tendsto_const_nhds
  · have hsub : σ i - σ j ≠ 0 := sub_ne_zero.mpr h
    have hcont : ContinuousAt (fun α : ℝ ↦ (σ i - σ j) / ((σ i - σ j) ^ 2 + α)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by simpa using pow_ne_zero 2 hsub)
    have hlim : (σ i - σ j) / ((σ i - σ j) ^ 2 + 0) = evdGapMask σ i j := by
      rw [evdGapMask_apply_of_ne h, add_zero, sq, div_mul_eq_div_div, div_self hsub, one_div]
    exact hlim ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As $\alpha \to 0^+$, `evdRegGrad V σ Vbar Sbar α` converges to `evdPseudoGrad V σ Vbar Sbar`. -/
theorem tendsto_evdRegGrad_nhdsGT_zero {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) :
    Tendsto (fun α : ℝ ↦ evdRegGrad V σ Vbar Sbar α) (𝓝[>] 0)
      (𝓝 (evdPseudoGrad V σ Vbar Sbar)) := by
  have hKt : Tendsto (fun α : ℝ ↦ (evdRegGapMask σ α)ᵀ) (𝓝[>] 0) (𝓝 (evdGapMask σ)ᵀ) :=
    (continuous_id.matrix_transpose).continuousAt.tendsto.comp
      (tendsto_evdRegGapMask_nhdsGT_zero σ)
  have hHad : Tendsto (fun α : ℝ ↦ (evdRegGapMask σ α)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))
      (𝓝[>] 0) (𝓝 ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      (((continuous_apply_apply i j).tendsto _).comp hKt).mul tendsto_const_nhds
  have hH := (hHad.const_smul (1 / 2 : ℝ)).add (tendsto_const_nhds (x := Sbar))
  exact (tendsto_const_nhds.mul hH).mul tendsto_const_nhds

/-- As $\varepsilon \to 0^+$, `evdRegGrad V σ Vbar Sbar (ε ^ 2)` converges to
`evdPseudoGrad V σ Vbar Sbar`. -/
theorem tendsto_evdRegGrad_sq_nhdsGT_zero {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) :
    Tendsto (fun ε : ℝ ↦ evdRegGrad V σ Vbar Sbar (ε ^ 2)) (𝓝[>] 0)
      (𝓝 (evdPseudoGrad V σ Vbar Sbar)) := by
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using sq_pos_of_pos hε)
  exact (tendsto_evdRegGrad_nhdsGT_zero V σ Vbar Sbar).comp hsq

/-- As $\varepsilon \to 0^+$, `evdRegGrad V σ Vbar Sbar (ε ^ (1 / 2 : ℝ))` converges to
`evdPseudoGrad V σ Vbar Sbar`. -/
theorem tendsto_evdRegGrad_rpow_half_nhdsGT_zero {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) :
    Tendsto (fun ε : ℝ ↦ evdRegGrad V σ Vbar Sbar (ε ^ (1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (evdPseudoGrad V σ Vbar Sbar)) := by
  have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
      rwa [Real.zero_rpow (by norm_num)] at ht
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using Real.rpow_pos_of_pos hε _
  exact (tendsto_evdRegGrad_nhdsGT_zero V σ Vbar Sbar).comp hrpow

/-- Tikhonov-regularized EVD skew block
$S_\alpha = \frac{1}{2} K_\alpha^\top \odot (V^\top \overline{V} - \overline{V}^\top V)$ solving
the regularized commutator equation $\Sigma S - S \Sigma = -B$ with
$B = \frac{1}{2}(V^\top \overline{V} - \overline{V}^\top V)$. -/
noncomputable def evdRegSkewBlock {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • ((evdRegGapMask σ α)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V))

theorem evdRegSkewBlock_def {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) (α : ℝ) :
    evdRegSkewBlock V σ Vbar α =
      (1 / 2 : ℝ) • ((evdRegGapMask σ α)ᵀ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) := rfl

/-- Decomposition of `evdRegGrad` in terms of `evdRegSkewBlock`. -/
theorem evdRegGrad_eq_evdRegSkewBlock {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) (α : ℝ) :
    evdRegGrad V σ Vbar Sbar α = V * (evdRegSkewBlock V σ Vbar α + Sbar) * Vᵀ := rfl

/-- `evdRegSkewBlock V σ Vbar α` is always symmetric. -/
theorem isSymm_evdRegSkewBlock {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) (α : ℝ) :
    (evdRegSkewBlock V σ Vbar α).IsSymm := by
  have hK : ((evdRegGapMask σ α)ᵀ)ᵀ = -(evdRegGapMask σ α)ᵀ := by
    rw [transpose_transpose, transpose_evdRegGapMask, neg_neg]
  have hB : (Vᵀ * Vbar - Vbarᵀ * V)ᵀ = -(Vᵀ * Vbar - Vbarᵀ * V) := by
    simp [transpose_sub, transpose_mul]
  exact (isSymm_hadamard_skew hK hB).smul (1 / 2 : ℝ)

/-- Tikhonov normal equation for `evdRegSkewBlock` (`0 ≤ α`):
$C(C(S_\alpha)) + \alpha S_\alpha = -C(B)$ where
$C(X) = \mathrm{diag}(\sigma) X - X \mathrm{diag}(\sigma)$ and
$B = \frac{1}{2}(V^\top \overline{V} - \overline{V}^\top V)$. -/
theorem evdRegSkewBlock_tikhonov_normal_eq {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let B : Matrix n n ℝ := (1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)
    let S_α : Matrix n n ℝ := evdRegSkewBlock V σ Vbar α
    diagonal σ * (diagonal σ * S_α - S_α * diagonal σ) -
        (diagonal σ * S_α - S_α * diagonal σ) * diagonal σ + α • S_α =
      -(diagonal σ * B - B * diagonal σ) := by
  intro B S_α; ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.sub_apply,
    diagonal_mul, mul_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : σ i = σ j
  · simp only [S_α, evdRegSkewBlock_def, Matrix.smul_apply, hadamard_apply, transpose_apply,
      evdRegGapMask_apply, hij, sub_self, zero_div, zero_mul, mul_zero, smul_eq_mul]
    ring
  · have hden : (σ j - σ i) ^ 2 + α ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hij))) hα).ne'
    simp only [S_α, evdRegSkewBlock_def, B, Matrix.smul_apply, hadamard_apply, transpose_apply,
      evdRegGapMask_apply, smul_eq_mul]
    field_simp [hden]; ring

private theorem inner_diagonal_commutator_right {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (σ : n → ℝ) (R : Matrix n n ℝ) :
    ⟪X, diagonal σ * R - R * diagonal σ⟫_ℝ = ⟪diagonal σ * X - X * diagonal σ, R⟫_ℝ := by
  rw [← neg_sub (R * diagonal σ) (diagonal σ * R), inner_neg_right,
    inner_commutator_diagonal, ← inner_neg_left, neg_sub]

/-- Exact quadratic excess identity for the commutator Tikhonov objective (`0 ≤ α`). -/
theorem evdRegSkewBlock_tikhonovObj_sub {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar S : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let B : Matrix n n ℝ := (1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)
    let S_α : Matrix n n ℝ := evdRegSkewBlock V σ Vbar α
    (‖diagonal σ * S - S * diagonal σ + B‖ ^ 2 + α * ‖S‖ ^ 2) -
        (‖diagonal σ * S_α - S_α * diagonal σ + B‖ ^ 2 + α * ‖S_α‖ ^ 2) =
      ‖diagonal σ * (S - S_α) - (S - S_α) * diagonal σ‖ ^ 2 + α * ‖S - S_α‖ ^ 2 := by
  intro B S_α
  let R : Matrix n n ℝ := S - S_α
  let C : Matrix n n ℝ → Matrix n n ℝ := fun X ↦ diagonal σ * X - X * diagonal σ
  have hS_split : S = S_α + R := by simp only [R]; abel
  have hC_split : C S + B = (C S_α + B) + C R := by
    simp only [C, R, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hnorm1 : ‖C S + B‖ ^ 2 = ‖C S_α + B‖ ^ 2 + 2 * ⟪C S_α + B, C R⟫_ℝ + ‖C R‖ ^ 2 := by
    rw [hC_split, norm_add_sq_real]
  have hnorm2 : ‖S‖ ^ 2 = ‖S_α‖ ^ 2 + 2 * ⟪S_α, R⟫_ℝ + ‖R‖ ^ 2 := by
    conv_lhs => rw [hS_split]
    rw [norm_add_sq_real]
  have hC_add : diagonal σ * (C S_α + B) - (C S_α + B) * diagonal σ = C (C S_α) + C B := by
    simp only [C, Matrix.mul_add, Matrix.add_mul]; abel
  have hnorm_eq := evdRegSkewBlock_tikhonov_normal_eq V σ Vbar hα
  dsimp only at hnorm_eq
  have hzero : C (C S_α) + C B + α • S_α = 0 := by
    rw [add_right_comm]; change C (C S_α) + α • S_α + C B = 0
    change C (C S_α) + α • S_α = -C B at hnorm_eq
    rw [hnorm_eq, neg_add_cancel]
  have hsmul : α * ⟪S_α, R⟫_ℝ = ⟪α • S_α, R⟫_ℝ := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real]
  have hcross : ⟪C S_α + B, C R⟫_ℝ + α * ⟪S_α, R⟫_ℝ = 0 := by
    rw [inner_diagonal_commutator_right (C S_α + B) σ R, hC_add, hsmul, ← inner_add_left]
    exact (congrArg (fun M : Matrix n n ℝ ↦ ⟪M, R⟫_ℝ) hzero).trans (inner_zero_left R)
  change (‖C S + B‖ ^ 2 + α * ‖S‖ ^ 2) - (‖C S_α + B‖ ^ 2 + α * ‖S_α‖ ^ 2) =
    ‖C R‖ ^ 2 + α * ‖R‖ ^ 2
  calc (‖C S + B‖ ^ 2 + α * ‖S‖ ^ 2) - (‖C S_α + B‖ ^ 2 + α * ‖S_α‖ ^ 2)
      = (‖C S_α + B‖ ^ 2 + 2 * ⟪C S_α + B, C R⟫_ℝ + ‖C R‖ ^ 2 +
          α * (‖S_α‖ ^ 2 + 2 * ⟪S_α, R⟫_ℝ + ‖R‖ ^ 2)) -
          (‖C S_α + B‖ ^ 2 + α * ‖S_α‖ ^ 2) := by rw [hnorm1, hnorm2]
    _ = ‖C R‖ ^ 2 + α * ‖R‖ ^ 2 + 2 * (⟪C S_α + B, C R⟫_ℝ + α * ⟪S_α, R⟫_ℝ) := by ring
    _ = ‖C R‖ ^ 2 + α * ‖R‖ ^ 2 := by rw [hcross, mul_zero, add_zero]

/-- For `0 ≤ α`, `evdRegSkewBlock V σ Vbar α` globally minimizes the Tikhonov objective. -/
theorem isMinOn_evdRegSkewBlock_tikhonovObj {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let B : Matrix n n ℝ := (1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)
    IsMinOn (fun S : Matrix n n ℝ ↦
      ‖diagonal σ * S - S * diagonal σ + B‖ ^ 2 + α * ‖S‖ ^ 2)
      Set.univ (evdRegSkewBlock V σ Vbar α) := by
  intro B
  rw [isMinOn_iff]
  intro S _
  have hsub := evdRegSkewBlock_tikhonovObj_sub V σ Vbar S hα
  dsimp only at hsub ⊢
  linarith [sq_nonneg ‖diagonal σ * (S - evdRegSkewBlock V σ Vbar α) -
    (S - evdRegSkewBlock V σ Vbar α) * diagonal σ‖,
    mul_nonneg hα (sq_nonneg ‖S - evdRegSkewBlock V σ Vbar α‖)]

/-- For `0 < α`, `evdRegSkewBlock V σ Vbar α` is the unique global Tikhonov minimizer. -/
theorem existsUnique_isMinOn_evdRegSkewBlock_tikhonovObj {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {α : ℝ} (hα : 0 < α) :
    let B : Matrix n n ℝ := (1 / 2 : ℝ) • (Vᵀ * Vbar - Vbarᵀ * V)
    ∃! S : Matrix n n ℝ,
      IsMinOn (fun X : Matrix n n ℝ ↦
        ‖diagonal σ * X - X * diagonal σ + B‖ ^ 2 + α * ‖X‖ ^ 2) Set.univ S := by
  refine ⟨evdRegSkewBlock V σ Vbar α,
    isMinOn_evdRegSkewBlock_tikhonovObj V σ Vbar hα.le, fun S hS ↦ ?_⟩
  have hle := (isMinOn_iff.mp hS) (evdRegSkewBlock V σ Vbar α) (Set.mem_univ _)
  have hsub := evdRegSkewBlock_tikhonovObj_sub V σ Vbar S hα.le
  dsimp only at hle hsub
  have hnorm_le : α * ‖S - evdRegSkewBlock V σ Vbar α‖ ^ 2 ≤ 0 := by
    linarith [sq_nonneg ‖diagonal σ * (S - evdRegSkewBlock V σ Vbar α) -
      (S - evdRegSkewBlock V σ Vbar α) * diagonal σ‖]
  have hnorm0 : ‖S - evdRegSkewBlock V σ Vbar α‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hnorm_le hα) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end EvdRegularization

/-! ### 4. Classical Giles EVD Gradient and Simple-Spectrum Differentiability -/

section EvdClassicalGradAndCalculus

/-- The classical Giles EVD backward gradient
$V \bigl(K^\top \odot (V^\top \overline{V}) + \overline{\Sigma}\bigr) V^\top$. -/
noncomputable def evdClassicalGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) : Matrix n n ℝ :=
  V * ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar) + Sbar) * Vᵀ

theorem evdClassicalGrad_def {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar Sbar : Matrix n n ℝ) :
    evdClassicalGrad V σ Vbar Sbar = V * ((evdGapMask σ)ᵀ ⊙ (Vᵀ * Vbar) + Sbar) * Vᵀ := rfl

/-- The symmetric part of `evdClassicalGrad V σ Vbar Sbar` equals `evdPseudoGrad V σ Vbar Sbar`
whenever `Sbar` is symmetric. -/
theorem symmPart_evdClassicalGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsSymm) :
    symmPart (evdClassicalGrad V σ Vbar Sbar) = evdPseudoGrad V σ Vbar Sbar := by
  have htr : (evdClassicalGrad V σ Vbar Sbar)ᵀ =
      V * (-((evdGapMask σ)ᵀ ⊙ (Vbarᵀ * V)) + Sbar) * Vᵀ := by
    rw [evdClassicalGrad_def, transpose_mul, transpose_mul, transpose_transpose,
      transpose_add, transpose_hadamard, transpose_transpose, transpose_mul, transpose_transpose,
      hSbar.eq, Matrix.mul_assoc]
    congr 2; ext i j
    have hKij : evdGapMask σ i j = -evdGapMask σ j i := by
      simpa [transpose_apply, Matrix.neg_apply] using
        congr_fun (congr_fun (transpose_evdGapMask σ) j) i
    simp only [Matrix.add_apply, Matrix.neg_apply, hadamard_apply, transpose_apply, hKij]; ring
  rw [symmPart_def, htr, evdClassicalGrad_def, evdPseudoGrad_def,
    ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    hadamard_apply, smul_eq_mul]; ring

/-- Specialization of `symmPart_evdClassicalGrad` when `Sbar` is diagonal. -/
theorem symmPart_evdClassicalGrad_of_isDiag {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) :
    symmPart (evdClassicalGrad V σ Vbar Sbar) = evdPseudoGrad V σ Vbar Sbar :=
  symmPart_evdClassicalGrad V σ Vbar hSbar.isSymm

private theorem inner_symmPart_left_of_isSymm {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : B.IsSymm) : ⟪symmPart A, B⟫_ℝ = ⟪A, B⟫_ℝ := by
  have hAt : ⟪Aᵀ, B⟫_ℝ = ⟪A, B⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [transpose_apply, hB.apply j i]
  rw [symmPart_def, frobenius_inner_smul_left, RCLike.conj_to_real, inner_add_left, hAt]; ring

/-- Along every symmetric perturbation `dM`, the Frobenius inner product with
`evdClassicalGrad V σ Vbar Sbar` agrees with `evdPseudoGrad V σ Vbar Sbar` when `Sbar.IsSymm`. -/
theorem inner_evdClassicalGrad_eq_evdPseudoGrad {n : Type*} [Fintype n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (Vbar : Matrix n n ℝ) {Sbar dM : Matrix n n ℝ}
    (hSbar : Sbar.IsSymm) (hdM : dM.IsSymm) :
    ⟪evdClassicalGrad V σ Vbar Sbar, dM⟫_ℝ = ⟪evdPseudoGrad V σ Vbar Sbar, dM⟫_ℝ := by
  rw [← inner_symmPart_left_of_isSymm (evdClassicalGrad V σ Vbar Sbar) hdM,
    symmPart_evdClassicalGrad V σ Vbar hSbar]

/-- Continuous linear functional `X ↦ ⟪G, X⟫_ℝ` on `Matrix m n ℝ` representing an incoming
Frobenius gradient `G`. -/
noncomputable def frobeniusGradCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟪G, X⟫_ℝ
      map_add' := fun X Y ↦ inner_add_right G X Y
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, smul_eq_mul, frobenius_real_inner_eq_sum_mul,
          frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul]; ring }

theorem frobeniusGradCLM_def {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : (frobeniusGradCLM G : Matrix m n ℝ → ℝ) = fun X ↦ ⟪G, X⟫_ℝ := rfl

@[simp, grind =]
theorem frobeniusGradCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G X : Matrix m n ℝ) : frobeniusGradCLM G X = ⟪G, X⟫_ℝ := rfl

private noncomputable def symmPartCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨symmPart A, isSymm_symmPart A⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring }

private noncomputable def transposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨transpose, transpose_add⟩, transpose_smul⟩

private noncomputable def diagonalCLM (n : Type*) [Fintype n] [DecidableEq n] :
    (n → ℝ) →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨diagonal, fun d₁ d₂ ↦ (diagonal_add d₁ d₂).symm⟩, diagonal_smul⟩

private noncomputable def matrixMulRightCLM {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ X * B, fun X Y ↦ Matrix.add_mul X Y B⟩, fun c X ↦ Matrix.smul_mul c X B⟩

private noncomputable def matrixMulLeftCLM {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun Y ↦ A * Y, fun X Y ↦ Matrix.mul_add A X Y⟩, fun c X ↦ Matrix.mul_smul A c X⟩

private noncomputable def uncurryMatrixCLE (n : Type*) [Fintype n] :
    ((n × n) → ℝ) ≃L[ℝ] Matrix n n ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    ⟨⟨⟨fun f ↦ Matrix.of fun i j ↦ f (i, j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun A p ↦ A p.1 p.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem hasFDerivAt_matrix_mul {n : Type*} [Fintype n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → Matrix n n ℝ}
    {A' B' : E →L[ℝ] Matrix n n ℝ} {x₀ : E}
    (hA : HasFDerivAt A A' x₀) (hB : HasFDerivAt B B' x₀) :
    HasFDerivAt (fun x ↦ A x * B x)
      ((matrixMulLeftCLM (A x₀)).comp B' + (matrixMulRightCLM (B x₀)).comp A') x₀ := by
  let e := uncurryMatrixCLE n
  have hEntry (M : E → Matrix n n ℝ) (M' : E →L[ℝ] Matrix n n ℝ)
      (hM : HasFDerivAt M M' x₀) (r s : n) : HasFDerivAt (fun x ↦ M x r s)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ) (r, s)).comp
          (e.symm.toContinuousLinearMap.comp M')) x₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ) (r, s)).comp
      e.symm.toContinuousLinearMap).hasFDerivAt.comp x₀ hM
  have hcoord (p : n × n) : HasFDerivAt (fun x : E ↦ (A x * B x) p.1 p.2)
      (∑ k : n, (A x₀ p.1 k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ)
          (k, p.2)).comp (e.symm.toContinuousLinearMap.comp B')) +
        B x₀ k p.2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ)
          (p.1, k)).comp (e.symm.toContinuousLinearMap.comp A')))) x₀ :=
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hEntry A A' hA p.1 k).mul (hEntry B B' hB k p.2)
  have hpi : HasFDerivAt (fun x : E ↦ fun p : n × n ↦ (A x * B x) p.1 p.2)
      (e.symm.toContinuousLinearMap.comp
        ((matrixMulLeftCLM (A x₀)).comp B' + (matrixMulRightCLM (B x₀)).comp A')) x₀ := by
    refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ funext fun p ↦ ?_)
    change (∑ k : n, (A x₀ p.1 k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ)
        (k, p.2)).comp (e.symm.toContinuousLinearMap.comp B')) +
      B x₀ k p.2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ)
        (p.1, k)).comp (e.symm.toContinuousLinearMap.comp A')))) dx =
      (A x₀ * B' dx + A' dx * B x₀) p.1 p.2
    rw [sum_apply]
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A x₀ p.1 k * (B' dx) k p.2 + B x₀ k p.2 * (A' dx) p.1 k =
      A x₀ p.1 k * (B' dx) k p.2 + (A' dx) p.1 k * B x₀ k p.2
    ring
  exact (e.hasFDerivAt.comp x₀ hpi).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private theorem det_one_sub_ne_zero_of_skew {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : Aᵀ = -A) : (1 - A).det ≠ 0 := by
  have hpd : ((1 - A)ᵀ * (1 - A)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    · have hexp : (1 - A)ᵀ * (1 - A) = 1 + Aᵀ * A := by
        rw [transpose_sub, transpose_one, hA, sub_neg_eq_add]
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
      rw [hexp, add_mulVec, one_mulVec, dotProduct_add, star_trivial,
        ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      have hAx : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)
      linarith
  intro h0; have hpos := hpd.det_pos
  rw [det_mul, det_transpose, h0, zero_mul] at hpos; exact lt_irrefl 0 hpos

private noncomputable def skewCayley {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : skewAdjoint.submodule ℝ (Matrix n n ℝ)) : Matrix n n ℝ :=
  (1 + (1 / 2 : ℝ) • Ω.1) * (1 - (1 / 2 : ℝ) • Ω.1)⁻¹

private theorem skewCayley_zero {n : Type*} [Fintype n] [DecidableEq n] :
    skewCayley (0 : skewAdjoint.submodule ℝ (Matrix n n ℝ)) = 1 := by simp [skewCayley]

private theorem skewCayley_mul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : skewAdjoint.submodule ℝ (Matrix n n ℝ)) :
    skewCayley Ω * (1 - (1 / 2 : ℝ) • Ω.1) = 1 + (1 / 2 : ℝ) • Ω.1 := by
  have hΩ : Ω.1ᵀ = -Ω.1 := Ω.2
  have hA : ((1 / 2 : ℝ) • Ω.1)ᵀ = -((1 / 2 : ℝ) • Ω.1) := by rw [transpose_smul, hΩ, smul_neg]
  rw [skewCayley, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_skew hA)), Matrix.mul_one]

private theorem skewCayley_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : skewAdjoint.submodule ℝ (Matrix n n ℝ)) : skewCayley Ω ∈ orthogonalGroup n ℝ := by
  set A : Matrix n n ℝ := (1 / 2 : ℝ) • Ω.1
  have hΩ : Ω.1ᵀ = -Ω.1 := Ω.2
  have hA : Aᵀ = -A := by rw [transpose_smul, hΩ, smul_neg]
  have huM : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_skew hA)
  have huP : IsUnit (1 + A).det := by
    have hAn : (-A)ᵀ = -(-A) := by rw [transpose_neg, hA]
    simpa [sub_neg_eq_add] using isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_skew hAn)
  have hcomm : (1 + A) * (1 - A)⁻¹ = (1 - A)⁻¹ * (1 + A) := by
    have h1 : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
    calc (1 + A) * (1 - A)⁻¹ = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 - A)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ huM, Matrix.one_mul]
      _ = (1 - A)⁻¹ * (1 + A) * ((1 - A) * (1 - A)⁻¹) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = (1 - A)⁻¹ * (1 + A) := by rw [mul_nonsing_inv _ huM, Matrix.mul_one]
  rw [mem_orthogonalGroup_iff, skewCayley]
  change ((1 + A) * (1 - A)⁻¹) * ((1 + A) * (1 - A)⁻¹)ᵀ = 1
  have htr1 : (1 - A)ᵀ = 1 + A := by rw [transpose_sub, transpose_one, hA, sub_neg_eq_add]
  have htr2 : (1 + A)ᵀ = 1 - A := by rw [transpose_add, transpose_one, hA, ← sub_eq_add_neg]
  rw [transpose_mul, transpose_nonsing_inv, htr1, htr2, hcomm]
  calc (1 - A)⁻¹ * (1 + A) * ((1 + A)⁻¹ * (1 - A))
      = (1 - A)⁻¹ * ((1 + A) * (1 + A)⁻¹) * (1 - A) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ huP, Matrix.mul_one, nonsing_inv_mul _ huM]

private theorem contDiff_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    ContDiff ℝ ⊤ (Matrix.det : Matrix n n ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix n n ℝ → ℝ) =
      fun A ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, A (σ i) i := by
    funext A; simp [det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod (s : Finset n) : ContDiff ℝ ⊤ (fun A : Matrix n n ℝ ↦ ∏ i ∈ s, A (σ i) i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using (contDiff_const : ContDiff ℝ ⊤ fun _ : Matrix n n ℝ ↦ (1 : ℝ))
    | cons i s hi ih =>
      have hc : (fun A : Matrix n n ℝ ↦ ∏ j ∈ Finset.cons i s hi, A (σ j) j) =
          fun A ↦ A (σ i) i * ∏ j ∈ s, A (σ j) j := funext fun _ ↦ Finset.prod_cons hi
      rw [hc]; exact (contDiff_matrix_entry (σ i) i).mul ih
  exact hprod Finset.univ

private theorem contDiff_skewCayley {n : Type*} [Fintype n] [DecidableEq n] :
    ContDiff ℝ ⊤ (skewCayley : skewAdjoint.submodule ℝ (Matrix n n ℝ) → Matrix n n ℝ) := by
  let Skew := skewAdjoint.submodule ℝ (Matrix n n ℝ)
  have hOneSub : ContDiff ℝ ⊤ (fun Ω : Skew ↦ (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1) :=
    contDiff_const.sub (Skew.subtypeL.contDiff.const_smul (1 / 2 : ℝ))
  have hOneAdd : ContDiff ℝ ⊤ (fun Ω : Skew ↦ (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • Ω.1) :=
    contDiff_const.add (Skew.subtypeL.contDiff.const_smul (1 / 2 : ℝ))
  have hAdj : ContDiff ℝ ⊤ (fun A : Matrix n n ℝ ↦ A.adjugate) :=
    contDiff_of_matrix_entries fun i j ↦ by
      have heq : (fun A : Matrix n n ℝ ↦ A.adjugate i j) =
          fun A ↦ (A.updateRow j (Pi.single i 1)).det := funext fun A ↦ adjugate_apply A i j
      rw [heq]; refine contDiff_matrix_det.comp (contDiff_of_matrix_entries fun r s ↦ ?_)
      by_cases hr : r = j
      · subst hr
        have hc : (fun A : Matrix n n ℝ ↦ A.updateRow r (Pi.single i 1) r s) =
            fun _ ↦ (Pi.single (M := fun _ : n ↦ ℝ) i (1 : ℝ)) s := by funext A; simp
        rw [hc]; exact contDiff_const
      · have hc : (fun A : Matrix n n ℝ ↦ A.updateRow j (Pi.single i 1) r s) = fun A ↦ A r s := by
          funext A; simp [hr]
        rw [hc]; exact contDiff_matrix_entry r s
  have hInv : ContDiff ℝ ⊤ (fun Ω : Skew ↦ ((1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1)⁻¹) := by
    have heq : (fun Ω : Skew ↦ ((1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1)⁻¹) =
        fun Ω ↦ (((1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1).det)⁻¹ •
          ((1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1).adjugate := by
      funext Ω; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]; refine ((contDiff_matrix_det.comp hOneSub).inv fun Ω ↦ ?_).smul (hAdj.comp hOneSub)
    have hΩ : Ω.1ᵀ = -Ω.1 := Ω.2
    exact det_one_sub_ne_zero_of_skew (by rw [transpose_smul, hΩ, smul_neg])
  exact contDiff_matrix_mul hOneAdd hInv

private theorem hasFDerivAt_skewCayley_zero {n : Type*} [Fintype n] [DecidableEq n] :
    HasFDerivAt (skewCayley : skewAdjoint.submodule ℝ (Matrix n n ℝ) → Matrix n n ℝ)
      (skewAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL 0 := by
  let Skew := skewAdjoint.submodule ℝ (Matrix n n ℝ)
  have hdiff : DifferentiableAt ℝ (skewCayley : Skew → Matrix n n ℝ) 0 :=
    (contDiff_skewCayley (n := n)).contDiffAt.differentiableAt (by simp)
  let Q' := fderiv ℝ (skewCayley : Skew → Matrix n n ℝ) 0
  have hOneSub : HasFDerivAt (fun Ω : Skew ↦ (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • Ω.1)
      (-((1 / 2 : ℝ) • Skew.subtypeL)) 0 :=
    ((hasFDerivAt_const (1 : Matrix n n ℝ) (0 : Skew)).sub
      (Skew.subtypeL.hasFDerivAt.const_smul (1 / 2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun Ω ↦ Matrix.ext fun i j ↦ by
        change (0 : ℝ) - ((1 / 2 : ℝ) • Ω.1) i j = (-((1 / 2 : ℝ) • Ω.1)) i j; simp)
  have hOneAdd : HasFDerivAt (fun Ω : Skew ↦ (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • Ω.1)
      ((1 / 2 : ℝ) • Skew.subtypeL) 0 :=
    ((hasFDerivAt_const (1 : Matrix n n ℝ) (0 : Skew)).add
      (Skew.subtypeL.hasFDerivAt.const_smul (1 / 2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun Ω ↦ Matrix.ext fun i j ↦ by
        change (0 : ℝ) + ((1 / 2 : ℝ) • Ω.1) i j = ((1 / 2 : ℝ) • Ω.1) i j; simp)
  have huniq := (hasFDerivAt_matrix_mul hdiff.hasFDerivAt hOneSub).unique
    (hOneAdd.congr_of_eventuallyEq (Eventually.of_forall skewCayley_mul_one_sub))
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun Ω ↦ Matrix.ext fun i j ↦ ?_)
  have hmat : skewCayley 0 * (-((1 / 2 : ℝ) • Ω.1)) + Q' Ω * (1 - (1 / 2 : ℝ) • (0 : Skew).1) =
      (1 / 2 : ℝ) • Ω.1 := congrArg (fun L : Skew →L[ℝ] Matrix n n ℝ ↦ L Ω) huniq
  rw [skewCayley_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero, Matrix.one_mul,
    Matrix.mul_one] at hmat
  have hij := congr_fun (congr_fun hmat i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij
  change Q' Ω i j = Ω.1 i j; linarith

private noncomputable def evdDerivLinearEquiv {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ ∈ orthogonalGroup n ℝ) {σ₀ : n → ℝ}
    (hσ₀ : Function.Injective σ₀) :
    (skewAdjoint.submodule ℝ (Matrix n n ℝ) × (n → ℝ)) ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix n n ℝ) where
  toFun p :=
    ⟨V₀ * (p.1.1 * diagonal σ₀ - diagonal σ₀ * p.1.1 + diagonal p.2) * V₀ᵀ, by
      have hΩ : p.1.1ᵀ = -p.1.1 := p.1.2
      refine isSymm_conj_right ?_ V₀; ext i j
      have hΩij : p.1.1 j i = -p.1.1 i j := by
        simpa [transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hΩ i) j
      by_cases hij : i = j
      · subst hij; rw [transpose_apply]
      · simp [transpose_apply, Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
          diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij), hΩij]; ring⟩
  map_add' p q := Subtype.ext <| by
    have hd : diagonal (p.2 + q.2) = diagonal p.2 + diagonal q.2 := (diagonal_add p.2 q.2).symm
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, hd,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  map_smul' c p := Subtype.ext <| by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, diagonal_smul,
      RingHom.id_apply, ← smul_sub, ← smul_add, Matrix.smul_mul, Matrix.mul_smul]
  invFun Y :=
    (⟨(evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * Y.1 * V₀), by
      have hYs : Y.1.IsSymm := Y.2
      have hY : (V₀ᵀ * Y.1 * V₀).IsSymm := by
        simpa only [transpose_transpose] using isSymm_conj_right hYs V₀ᵀ
      change ((evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * Y.1 * V₀))ᵀ = -((evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * Y.1 * V₀))
      ext i j
      have hKij : evdGapMask σ₀ i j = -evdGapMask σ₀ j i := by
        simpa [transpose_apply, Matrix.neg_apply] using
          congr_fun (congr_fun (transpose_evdGapMask σ₀) j) i
      rw [transpose_apply, Matrix.neg_apply, hadamard_apply, hadamard_apply,
        transpose_apply, transpose_apply, hY.apply j i, hKij]; ring⟩,
      diag (V₀ᵀ * Y.1 * V₀))
  left_inv p := by
    have hVtV : V₀ᵀ * V₀ = 1 := (mem_orthogonalGroup_iff' _ _).mp hV₀
    have hΩ : p.1.1ᵀ = -p.1.1 := p.1.2
    let Z := p.1.1 * diagonal σ₀ - diagonal σ₀ * p.1.1 + diagonal p.2
    have hZ : V₀ᵀ * (V₀ * Z * V₀ᵀ) * V₀ = Z := by
      calc V₀ᵀ * (V₀ * Z * V₀ᵀ) * V₀
          = (V₀ᵀ * V₀) * Z * (V₀ᵀ * V₀) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
    ext1
    · ext i j; dsimp only; rw [hZ, hadamard_apply, transpose_apply]; dsimp only [Z]
      by_cases hij : i = j
      · subst hij
        have h := congr_fun (congr_fun hΩ i) i
        rw [transpose_apply, Matrix.neg_apply] at h
        rw [evdGapMask_apply_self, zero_mul]; linarith
      · have hσji : σ₀ j ≠ σ₀ i := hσ₀.ne (Ne.symm hij)
        rw [evdGapMask_apply_of_ne hσji, Matrix.add_apply, Matrix.sub_apply, mul_diagonal,
          diagonal_mul, diagonal_apply_ne _ hij, add_zero]
        field_simp [sub_ne_zero.mpr hσji]
    · ext i; dsimp only; rw [hZ]; dsimp only [Z]
      rw [diag_apply, Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
        diagonal_apply_eq]; ring
  right_inv Y := Subtype.ext <| by
    have hVVt : V₀ * V₀ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV₀
    set Yt := V₀ᵀ * Y.1 * V₀
    have hmid : ((evdGapMask σ₀)ᵀ ⊙ Yt) * diagonal σ₀ - diagonal σ₀ * ((evdGapMask σ₀)ᵀ ⊙ Yt) +
        diagonal (diag Yt) = Yt := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_diagonal, diagonal_mul]
      · have hσji : σ₀ j ≠ σ₀ i := hσ₀.ne (Ne.symm hij)
        rw [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, hadamard_apply,
          transpose_apply, evdGapMask_apply_of_ne hσji, diagonal_apply_ne _ hij, add_zero]
        field_simp [sub_ne_zero.mpr hσji]
    dsimp only; rw [hmid]
    calc V₀ * Yt * V₀ᵀ = (V₀ * V₀ᵀ) * Y.1 * (V₀ * V₀ᵀ) := by simp only [Yt, Matrix.mul_assoc]
      _ = Y.1 := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]

/-- Genuine smooth local EVD branch theorem on symmetric matrices: near any symmetric matrix
$M_0 = V_0 \mathrm{diag}(\sigma_0) V_0^\top$ with $V_0 \in O(n)$ and simple spectrum
(`Function.Injective σ₀`), there exist $C^\infty$-smooth local maps `(V_loc, σ_loc)` on
`selfAdjoint.submodule ℝ (Matrix n n ℝ)` passing through `(V₀, σ₀)` at `⟨M₀, hM₀⟩` such that
`V_loc M ∈ orthogonalGroup n ℝ` and locally `M.1 = V_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ`. -/
theorem exists_local_smooth_evd_of_injective {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {σ₀ : n → ℝ} (hM₀ : M₀.IsSymm)
    (hV₀ : V₀ ∈ orthogonalGroup n ℝ) (hσ₀ : Function.Injective σ₀)
    (hEVD : M₀ = V₀ * diagonal σ₀ * V₀ᵀ) :
    ∃ (V_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → Matrix n n ℝ)
      (σ_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → n → ℝ),
      V_loc ⟨M₀, hM₀⟩ = V₀ ∧ σ_loc ⟨M₀, hM₀⟩ = σ₀ ∧
      ContDiffAt ℝ ⊤ V_loc ⟨M₀, hM₀⟩ ∧ ContDiffAt ℝ ⊤ σ_loc ⟨M₀, hM₀⟩ ∧
      (∀ M, V_loc M ∈ orthogonalGroup n ℝ) ∧
      (∀ᶠ M in 𝓝 ⟨M₀, hM₀⟩, M.1 = V_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ) := by
  let Skew := skewAdjoint.submodule ℝ (Matrix n n ℝ)
  let Symm := selfAdjoint.submodule ℝ (Matrix n n ℝ)
  let x₀ : Symm := ⟨M₀, hM₀⟩
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let raw : Skew × (n → ℝ) → Matrix n n ℝ := fun p ↦
    V₀ * skewCayley p.1 * diagonal (σ₀ + p.2) * (skewCayley p.1)ᵀ * V₀ᵀ
  have hraw_symm (p : Skew × (n → ℝ)) : (raw p).IsSymm := by
    simpa only [raw, Matrix.mul_assoc] using
      isSymm_conj_right (isSymm_conj_right (isSymm_diagonal _) (skewCayley p.1)) V₀
  let Φ : Skew × (n → ℝ) → Symm := fun p ↦ symmPartCLM n (raw p)
  have hΦ_coe (p : Skew × (n → ℝ)) : (Φ p).1 = raw p := symmPart_eq_self_of_isSymm (hraw_symm p)
  have hΦ_zero : Φ (0, 0) = x₀ := Subtype.ext <| by
    rw [hΦ_coe]; simp [raw, skewCayley_zero, hEVD, x₀]
  let skewFst : Skew × (n → ℝ) →L[ℝ] Matrix n n ℝ :=
    Skew.subtypeL.comp (ContinuousLinearMap.fst ℝ Skew (n → ℝ))
  let diagSnd : Skew × (n → ℝ) →L[ℝ] Matrix n n ℝ :=
    (diagonalCLM n).comp (ContinuousLinearMap.snd ℝ Skew (n → ℝ))
  have hQ_smooth : ContDiff ℝ ⊤ (fun p : Skew × (n → ℝ) ↦ skewCayley p.1) :=
    contDiff_skewCayley.comp contDiff_fst
  have hdiag_eq : (fun p : Skew × (n → ℝ) ↦ diagonal (σ₀ + p.2)) =
      fun p ↦ diagonal σ₀ + diagSnd p := funext fun p ↦ (diagonal_add σ₀ p.2).symm
  have hdiag_smooth : ContDiff ℝ ⊤ (fun p : Skew × (n → ℝ) ↦ diagonal (σ₀ + p.2)) := by
    rw [hdiag_eq]; exact contDiff_const.add diagSnd.contDiff
  have hraw_smooth : ContDiff ℝ ⊤ raw :=
    contDiff_matrix_mul (contDiff_matrix_mul
      (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const hQ_smooth) hdiag_smooth)
      (contDiff_matrix_transpose hQ_smooth)) contDiff_const
  have hΦ_smooth : ContDiffAt ℝ ⊤ Φ (0, 0) :=
    ((symmPartCLM n).contDiff.comp hraw_smooth).contDiffAt
  have hQ_deriv : HasFDerivAt (fun p : Skew × (n → ℝ) ↦ skewCayley p.1) skewFst (0, 0) := by
    have h := HasFDerivAt.comp ((0 : Skew), (0 : n → ℝ)) (hasFDerivAt_skewCayley_zero (n := n))
      (ContinuousLinearMap.fst ℝ Skew (n → ℝ)).hasFDerivAt
    exact h
  have hQT_deriv := (transposeCLM n).hasFDerivAt.comp ((0 : Skew), (0 : n → ℝ)) hQ_deriv
  have hdiag_deriv : HasFDerivAt (fun p : Skew × (n → ℝ) ↦ diagonal (σ₀ + p.2)) diagSnd (0, 0) := by
    rw [hdiag_eq]
    exact ((hasFDerivAt_const (diagonal σ₀) (0, 0)).add diagSnd.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ Matrix.ext fun i j ↦ by
        change (0 : ℝ) + (diagSnd p) i j = (diagSnd p) i j; simp)
  let f' : (Skew × (n → ℝ)) ≃L[ℝ] Symm := (evdDerivLinearEquiv hV₀ hσ₀).toContinuousLinearEquiv
  have hΦ_deriv : HasFDerivAt Φ (f' : Skew × (n → ℝ) →L[ℝ] Symm) (0, 0) := by
    have hm1 := hasFDerivAt_matrix_mul (hasFDerivAt_const V₀ ((0 : Skew), (0 : n → ℝ))) hQ_deriv
    have hm2 := hasFDerivAt_matrix_mul hm1 hdiag_deriv
    have hm3 := hasFDerivAt_matrix_mul hm2 hQT_deriv
    have hm4 := hasFDerivAt_matrix_mul hm3 (hasFDerivAt_const (V₀ᵀ) ((0 : Skew), (0 : n → ℝ)))
    refine ((symmPartCLM n).hasFDerivAt.comp (0, 0) hm4).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ Subtype.ext ?_)
    have hΩ : p.1.1ᵀ = -p.1.1 := p.1.2
    set D0 := (V₀ * skewCayley 0 * diagonal (σ₀ + 0) * (skewCayley 0)ᵀ) * 0 +
      ((V₀ * skewCayley 0 * diagonal (σ₀ + 0)) * (p.1.1)ᵀ +
        ((V₀ * skewCayley 0) * diagonal p.2 +
          (V₀ * p.1.1 + 0 * skewCayley 0) * diagonal (σ₀ + 0)) * (skewCayley 0)ᵀ) * V₀ᵀ
    change symmPart D0 = V₀ * (p.1.1 * diagonal σ₀ - diagonal σ₀ * p.1.1 + diagonal p.2) * V₀ᵀ
    have hin : D0 = V₀ * (p.1.1 * diagonal σ₀ - diagonal σ₀ * p.1.1 + diagonal p.2) * V₀ᵀ := by
      simp only [D0, skewCayley_zero, add_zero, transpose_one, Matrix.mul_one, Matrix.mul_zero,
        zero_add, hΩ, Matrix.mul_neg]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.neg_mul, Matrix.mul_assoc]
      ext r s; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
    rw [hin]; exact symmPart_eq_self_of_isSymm (f' p).2
  let Ψ : Symm → Skew × (n → ℝ) := hΦ_smooth.localInverse hΦ_deriv htop
  have hΨ_at : Ψ x₀ = (0, 0) := by
    rw [← hΦ_zero]; exact hΦ_smooth.localInverse_apply_image hΦ_deriv htop
  have hΨ_smooth : ContDiffAt ℝ ⊤ Ψ x₀ := by
    rw [← hΦ_zero]; exact hΦ_smooth.to_localInverse hΦ_deriv htop
  have hΨ_right : ∀ᶠ M in 𝓝 x₀, Φ (Ψ M) = M := by
    rw [← hΦ_zero]; exact (hΦ_smooth.hasStrictFDerivAt hΦ_deriv htop).eventually_right_inverse
  let V_loc : Symm → Matrix n n ℝ := fun M ↦ V₀ * skewCayley (Ψ M).1
  let σ_loc : Symm → n → ℝ := fun M ↦ σ₀ + (Ψ M).2
  refine ⟨V_loc, σ_loc, by simp [V_loc, hΨ_at, skewCayley_zero, x₀], by simp [σ_loc, hΨ_at, x₀],
    ((matrixMulLeftCLM V₀).contDiff.comp (contDiff_skewCayley.comp contDiff_fst)).contDiffAt.comp
      x₀ hΨ_smooth,
    contDiffAt_const.add ((ContinuousLinearMap.snd ℝ Skew (n → ℝ)).contDiff.contDiffAt.comp
      x₀ hΨ_smooth),
    fun M ↦ Submonoid.mul_mem _ hV₀ (skewCayley_mem_orthogonalGroup (Ψ M).1), ?_⟩
  filter_upwards [hΨ_right] with M hM
  have hval := congrArg Subtype.val hM
  rw [hΦ_coe] at hval
  simpa only [raw, V_loc, σ_loc, transpose_mul, Matrix.mul_assoc] using hval.symm

/-- For any differentiable local EVD selection `(V_loc, σ_loc)` on symmetric matrices near a
simple-spectrum matrix `M₀ = V₀ * diagonal σ₀ * V₀ᵀ` and any scalar loss `ℓ` differentiable at
`(V₀, diagonal σ₀)` with Frobenius partial gradients `(Vbar, Sbar)` where `Sbar` is diagonal, the
composite loss `M ↦ ℓ (V_loc M, diagonal (σ_loc M))` on `selfAdjoint.submodule ℝ (Matrix n n ℝ)`
has Fréchet derivative at `⟨M₀, hM₀⟩` represented in Frobenius inner product both by
`evdClassicalGrad V₀ σ₀ Vbar Sbar` and by `evdPseudoGrad V₀ σ₀ Vbar Sbar`. -/
theorem hasFDerivAt_loss_of_simple_evd {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ Vbar Sbar : Matrix n n ℝ} {σ₀ : n → ℝ}
    (hM₀ : M₀.IsSymm) (hV₀ : V₀ ∈ orthogonalGroup n ℝ) (hσ₀ : Function.Injective σ₀)
    (hSbar : Sbar.IsDiag)
    {V_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → Matrix n n ℝ}
    {σ_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → n → ℝ}
    (hV_at : V_loc ⟨M₀, hM₀⟩ = V₀) (hσ_at : σ_loc ⟨M₀, hM₀⟩ = σ₀)
    (hV_diff : DifferentiableAt ℝ V_loc ⟨M₀, hM₀⟩)
    (hσ_diff : DifferentiableAt ℝ σ_loc ⟨M₀, hM₀⟩)
    (hV_orth : ∀ᶠ M in 𝓝 ⟨M₀, hM₀⟩, V_loc M ∈ orthogonalGroup n ℝ)
    (hM_evd : ∀ᶠ M in 𝓝 ⟨M₀, hM₀⟩, M.1 = V_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ)
    {ℓ : Matrix n n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Vbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Sbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (V₀, diagonal σ₀)) :
    HasFDerivAt (fun M ↦ ℓ (V_loc M, diagonal (σ_loc M)))
      ((frobeniusGradCLM (evdClassicalGrad V₀ σ₀ Vbar Sbar)).comp
        (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL) ⟨M₀, hM₀⟩ ∧
    HasFDerivAt (fun M ↦ ℓ (V_loc M, diagonal (σ_loc M)))
      ((frobeniusGradCLM (evdPseudoGrad V₀ σ₀ Vbar Sbar)).comp
        (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL) ⟨M₀, hM₀⟩ := by
  let Symm := selfAdjoint.submodule ℝ (Matrix n n ℝ)
  let x₀ : Symm := ⟨M₀, hM₀⟩
  have hVtV : V₀ᵀ * V₀ = 1 := (mem_orthogonalGroup_iff' _ _).mp hV₀
  have hVVt : V₀ * V₀ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV₀
  let V' : Symm →L[ℝ] Matrix n n ℝ := fderiv ℝ V_loc x₀
  let σ' : Symm →L[ℝ] (n → ℝ) := fderiv ℝ σ_loc x₀
  have hVT_deriv := (transposeCLM n).hasFDerivAt.comp x₀ hV_diff.hasFDerivAt
  have hdiag_deriv := (diagonalCLM n).hasFDerivAt.comp x₀ hσ_diff.hasFDerivAt
  have horth_eq : (fun M : Symm ↦ V_loc M * (V_loc M)ᵀ) =ᶠ[𝓝 x₀] fun _ ↦ (1 : Matrix n n ℝ) :=
    hV_orth.mono fun M hM ↦ (mem_orthogonalGroup_iff _ _).mp hM
  have horth_uniq := (hasFDerivAt_matrix_mul hV_diff.hasFDerivAt hVT_deriv).unique
    ((hasFDerivAt_const (1 : Matrix n n ℝ) x₀).congr_of_eventuallyEq horth_eq)
  have hevd_uniq :=
    (hasFDerivAt_matrix_mul (hasFDerivAt_matrix_mul hV_diff.hasFDerivAt hdiag_deriv)
      hVT_deriv).unique
      (Symm.subtypeL.hasFDerivAt.congr_of_eventuallyEq (hM_evd.mono fun M hM ↦ hM.symm))
  have hsolve (dM : Symm) :
      V' dM = V₀ * ((evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * dM.1 * V₀)) ∧ σ' dM = diag (V₀ᵀ * dM.1 * V₀) := by
    let Ω : Matrix n n ℝ := V₀ᵀ * V' dM
    have h0 : V₀ * (V' dM)ᵀ + V' dM * V₀ᵀ = 0 := by
      have h : V_loc x₀ * (V' dM)ᵀ + V' dM * (V_loc x₀)ᵀ = 0 :=
        congrArg (fun L : Symm →L[ℝ] Matrix n n ℝ ↦ L dM) horth_uniq
      rwa [hV_at] at h
    have hΩ_skew : Ωᵀ = -Ω := by
      have hmul : V₀ᵀ * (V₀ * (V' dM)ᵀ + V' dM * V₀ᵀ) * V₀ = 0 := by
        rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hexp : V₀ᵀ * (V₀ * (V' dM)ᵀ + V' dM * V₀ᵀ) * V₀ = Ωᵀ + Ω := by
        simp only [Ω, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
          ← Matrix.mul_assoc V₀ᵀ V₀, hVtV, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one]
      exact eq_neg_of_add_eq_zero_left (hexp ▸ hmul)
    have hVdM : V' dM = V₀ * Ω := by simp only [Ω, ← Matrix.mul_assoc, hVVt, Matrix.one_mul]
    have h1 : (V₀ * diagonal σ₀) * (V' dM)ᵀ +
        (V₀ * diagonal (σ' dM) + V' dM * diagonal σ₀) * V₀ᵀ = dM.1 := by
      have h : (V_loc x₀ * diagonal (σ_loc x₀)) * (V' dM)ᵀ +
          (V_loc x₀ * diagonal (σ' dM) + V' dM * diagonal (σ_loc x₀)) * (V_loc x₀)ᵀ = dM.1 :=
        congrArg (fun L : Symm →L[ℝ] Matrix n n ℝ ↦ L dM) hevd_uniq
      rwa [hV_at, hσ_at] at h
    have hVdMT : (V' dM)ᵀ = -Ω * V₀ᵀ := by rw [hVdM, transpose_mul, hΩ_skew, Matrix.neg_mul]
    have hlhs : (V₀ * diagonal σ₀) * (V' dM)ᵀ +
        (V₀ * diagonal (σ' dM) + V' dM * diagonal σ₀) * V₀ᵀ =
        V₀ * (Ω * diagonal σ₀ - diagonal σ₀ * Ω + diagonal (σ' dM)) * V₀ᵀ := by
      rw [hVdMT, hVdM]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
    rw [hlhs] at h1
    let p_cand : skewAdjoint.submodule ℝ (Matrix n n ℝ) × (n → ℝ) := (⟨Ω, hΩ_skew⟩, σ' dM)
    have hinv := congrArg (evdDerivLinearEquiv hV₀ hσ₀).symm
      (Subtype.ext h1 : evdDerivLinearEquiv hV₀ hσ₀ p_cand = dM)
    rw [LinearEquiv.symm_apply_apply] at hinv
    exact ⟨hVdM.trans (congrArg (V₀ * ·) (congrArg (fun q ↦ q.1.1) hinv)),
      congrArg Prod.snd hinv⟩
  have hpt : (V_loc x₀, diagonal (σ_loc x₀)) = (V₀, diagonal σ₀) := by rw [hV_at, hσ_at]
  have hcomp := (hpt ▸ hℓ).comp x₀ (hV_diff.hasFDerivAt.prodMk hdiag_deriv)
  have hClassical : HasFDerivAt (fun M : Symm ↦ ℓ (V_loc M, diagonal (σ_loc M)))
      ((frobeniusGradCLM (evdClassicalGrad V₀ σ₀ Vbar Sbar)).comp Symm.subtypeL) x₀ := by
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dM ↦ ?_)
    obtain ⟨hVdM, hσdM⟩ := hsolve dM
    change ⟪Vbar, V' dM⟫_ℝ + ⟪Sbar, diagonal (σ' dM)⟫_ℝ =
      ⟪evdClassicalGrad V₀ σ₀ Vbar Sbar, dM.1⟫_ℝ
    rw [hVdM, hσdM]
    set Yt := V₀ᵀ * dM.1 * V₀
    have hterm1 : ⟪Vbar, V₀ * ((evdGapMask σ₀)ᵀ ⊙ Yt)⟫_ℝ =
        ⟪(evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * Vbar), Yt⟫_ℝ := by
      have hV0 : ⟪Vbar, V₀ * ((evdGapMask σ₀)ᵀ ⊙ Yt)⟫_ℝ =
          ⟪V₀ᵀ * Vbar, (evdGapMask σ₀)ᵀ ⊙ Yt⟫_ℝ := by
        rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
          transpose_transpose, Matrix.mul_assoc]
      rw [hV0, frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hadamard_apply, hadamard_apply]; ring
    have hterm2 : ⟪Sbar, diagonal (diag Yt)⟫_ℝ = ⟪Sbar, Yt⟫_ℝ := by
      rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [hSbar hij, zero_mul, zero_mul]
    rw [hterm1, hterm2, ← inner_add_left, evdClassicalGrad_def,
      real_inner_comm Yt ((evdGapMask σ₀)ᵀ ⊙ (V₀ᵀ * Vbar) + Sbar),
      ← inner_conj_right_eq dM.1 V₀, real_inner_comm]
  exact ⟨hClassical, hClassical.congr_fderiv (ContinuousLinearMap.ext fun dM ↦
    inner_evdClassicalGrad_eq_evdPseudoGrad V₀ σ₀ Vbar hSbar.isSymm dM.2)⟩

/-- Direct simple-spectrum EVD differentiation theorem combining local smooth EVD branch existence
with the composite-loss Fréchet derivative formulas for `evdClassicalGrad` and `evdPseudoGrad`. -/
theorem exists_local_smooth_evd_and_hasFDerivAt_loss {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ Vbar Sbar : Matrix n n ℝ} {σ₀ : n → ℝ}
    (hM₀ : M₀.IsSymm) (hV₀ : V₀ ∈ orthogonalGroup n ℝ) (hσ₀ : Function.Injective σ₀)
    (hEVD : M₀ = V₀ * diagonal σ₀ * V₀ᵀ) (hSbar : Sbar.IsDiag)
    {ℓ : Matrix n n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Vbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Sbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (V₀, diagonal σ₀)) :
    ∃ (V_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → Matrix n n ℝ)
      (σ_loc : selfAdjoint.submodule ℝ (Matrix n n ℝ) → n → ℝ),
      V_loc ⟨M₀, hM₀⟩ = V₀ ∧ σ_loc ⟨M₀, hM₀⟩ = σ₀ ∧
      ContDiffAt ℝ ⊤ V_loc ⟨M₀, hM₀⟩ ∧ ContDiffAt ℝ ⊤ σ_loc ⟨M₀, hM₀⟩ ∧
      (∀ M, V_loc M ∈ orthogonalGroup n ℝ) ∧
      (∀ᶠ M in 𝓝 ⟨M₀, hM₀⟩, M.1 = V_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ) ∧
      HasFDerivAt (fun M ↦ ℓ (V_loc M, diagonal (σ_loc M)))
        ((frobeniusGradCLM (evdClassicalGrad V₀ σ₀ Vbar Sbar)).comp
          (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL) ⟨M₀, hM₀⟩ ∧
      HasFDerivAt (fun M ↦ ℓ (V_loc M, diagonal (σ_loc M)))
        ((frobeniusGradCLM (evdPseudoGrad V₀ σ₀ Vbar Sbar)).comp
          (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL) ⟨M₀, hM₀⟩ := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨V_loc, σ_loc, hV_at, hσ_at, hV_sm, hσ_sm, hV_orth, hM_evd⟩ :=
    exists_local_smooth_evd_of_injective hM₀ hV₀ hσ₀ hEVD
  obtain ⟨hClassical, hPseudo⟩ :=
    hasFDerivAt_loss_of_simple_evd hM₀ hV₀ hσ₀ hSbar hV_at hσ_at
      (hV_sm.differentiableAt htop) (hσ_sm.differentiableAt htop)
      (Eventually.of_forall hV_orth) hM_evd hℓ
  exact ⟨V_loc, σ_loc, hV_at, hσ_at, hV_sm, hσ_sm, hV_orth, hM_evd, hClassical, hPseudo⟩

end EvdClassicalGradAndCalculus

/-! ### 5. Non-Vacuity Benchmarks on $2 \times 2$ SPD Matrices -/

section EvdBenchmarks

/-- Repeated-eigenvalue $2 \times 2$ SPD benchmark ($M = 2 I_2$, $\sigma = (2, 2)$):
`evdPseudoGrad` solves the pseudo-gradient problem and has strictly smaller squared Frobenius norm
than another feasible symmetric candidate (`10 < 12`). -/
theorem repeated_eigenvalue_evdPseudoGrad_strict_lt_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![2, 2]
    let Vbar : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
    let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
    let Galt : Matrix (Fin 2) (Fin 2) ℝ := Sbar + single 0 1 1 + single 1 0 1
    M.PosDef ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧ M = V * diagonal σ * Vᵀ ∧
      IsEvdPseudoGrad V σ Vbar Sbar (evdPseudoGrad V σ Vbar Sbar) ∧
      IsEvdPseudoGradCandidate V σ Vbar Sbar Galt ∧
      ‖evdPseudoGrad V σ Vbar Sbar‖ ^ 2 < ‖Galt‖ ^ 2 := by
  dsimp only
  have hEVD : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      1 * diagonal (![2, 2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hEVD, transpose_one, Matrix.one_mul, Matrix.mul_one, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hSbar : (diagonal (![3, -1] : Fin 2 → ℝ)).IsDiag := isDiag_diagonal _
  have hPG := isEvdPseudoGrad_evdPseudoGrad hV ![2, 2] (single 0 1 1) hSbar
  have hPG_eq : evdPseudoGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 2]
      (single 0 1 1) (diagonal ![3, -1]) = diagonal ![3, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [evdPseudoGrad_def, evdGapMask_apply]
  set Galt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1] + single 0 1 1 + single 1 0 1
  have hGalt_cand : IsEvdPseudoGradCandidate 1 ![2, 2] (single 0 1 1) (diagonal ![3, -1]) Galt := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Galt], fun D Ω hD hΩ ↦ ?_⟩
    have hΩ0 : Ω = 0 := Matrix.ext fun i j ↦ hΩ.2 i j (by fin_cases i <;> fin_cases j <;> rfl)
    simp only [hΩ0, transpose_one, Matrix.mul_zero, Matrix.zero_mul, sub_self, zero_add,
      Matrix.one_mul, Matrix.mul_one, frobenius_real_inner_eq_sum_mul]
    simp [Galt, Fin.sum_univ_two, hD (by decide : (0 : Fin 2) ≠ 1),
      hD (by decide : (1 : Fin 2) ≠ 0)]
  have hlt : ‖evdPseudoGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 2]
      (single 0 1 1) (diagonal ![3, -1])‖ ^ 2 < ‖Galt‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_evdPseudoGrad_add_sub hV ![2, 2] (single 0 1 1) hSbar hGalt_cand]
    have hdiff_ne : Galt - evdPseudoGrad 1 ![2, 2] (single 0 1 1) (diagonal ![3, -1]) ≠ 0 := by
      rw [hPG_eq]; intro h0; have h01 := congr_fun (congr_fun h0 0) 1; simp [Galt] at h01
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)]
  exact ⟨hM, hV, hEVD, hPG, hGalt_cand, hlt⟩

/-- Distinct-eigenvalue $2 \times 2$ SPD benchmark ($M = \mathrm{diag}(3, 1)$, $\sigma = (3, 1)$):
for $\overline{V} = E_{01}(4)$, `evdClassicalGrad` is asymmetric yet its `symmPart` equals
`evdPseudoGrad` (which is non-diagonal). -/
theorem distinct_eigenvalue_evdClassicalGrad_benchmark_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![3, 1]
    let Vbar : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 4
    let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
    M.PosDef ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧ Function.Injective σ ∧
      M = V * diagonal σ * Vᵀ ∧ ¬ (evdClassicalGrad V σ Vbar Sbar).IsSymm ∧
      symmPart (evdClassicalGrad V σ Vbar Sbar) = evdPseudoGrad V σ Vbar Sbar ∧
      evdPseudoGrad V σ Vbar Sbar ≠ Sbar := by
  dsimp only
  have hM : (diagonal (![3, 1] : Fin 2 → ℝ)).PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hσ : Function.Injective (![3, 1] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hNotSymm : ¬ (evdClassicalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1]
      (single 0 1 4) (diagonal ![2, 5])).IsSymm := by
    intro hsym; have h01 := hsym.apply 0 1
    simp [evdClassicalGrad_def, evdGapMask_apply] at h01; norm_num at h01
  have hSymmEq := symmPart_evdClassicalGrad_of_isDiag 1 ![3, 1] (single 0 1 4)
    (isDiag_diagonal (![2, 5] : Fin 2 → ℝ))
  have hNe : evdPseudoGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1]
      (single 0 1 4) (diagonal ![2, 5]) ≠ diagonal ![2, 5] := by
    intro heq; have h01 := congr_fun (congr_fun heq 0) 1
    simp [evdPseudoGrad_def, evdGapMask_apply] at h01; norm_num at h01
  exact ⟨hM, hV, hσ, by simp, hNotSymm, hSymmEq, hNe⟩

end EvdBenchmarks

end Papers.arxiv_2609_32505
