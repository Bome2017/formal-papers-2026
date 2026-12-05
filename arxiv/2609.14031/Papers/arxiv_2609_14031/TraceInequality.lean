module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Trace Inequality for Matrix Square Roots

This module formalizes Lemma 1 of Ahmed and Smith,
*No cardinality bound for squashed entanglement* (`arXiv:2609.14031v1`), together with the
positive-semidefinite trace product inequalities and rectangular matrix generalization used in
the proof of the main theorem (`main.tex` line 129).

For any two complex matrices $A_0, A_1$, the trace inequality asserts that
$$2 |\mathrm{Tr}(A_0 A_1^\dagger)| \le
  \mathrm{Tr}\!\left(\sqrt{A_0 A_0^\dagger}\sqrt{A_1 A_1^\dagger}\right) +
  \mathrm{Tr}\!\left(\sqrt{A_0^\dagger A_0}\sqrt{A_1^\dagger A_1}\right).$$
Following the paper's proof, we establish the inequality for square matrices on `Fin k` via the
singular value decomposition (`Matrix.exists_unitary_mul_diagonal_mul_unitary`), the Frobenius
Cauchy-Schwarz inequality, and the arithmetic-geometric mean inequality, transport it to arbitrary
finite index types `n`, and extend it to rectangular matrices `Matrix m n ℂ` by block embedding
into `Matrix (m ⊕ n) (m ⊕ n) ℂ`.

## Main declarations

* `Papers.arxiv_2609_14031.re_trace_mul_nonneg_of_posSemidef` — for positive-semidefinite
  matrices $P_0, P_1$, $\mathrm{Re}\,\mathrm{Tr}(P_0 P_1) \ge 0$.
* `Papers.arxiv_2609_14031.im_trace_mul_eq_zero_of_posSemidef` — for positive-semidefinite
  matrices $P_0, P_1$, $\mathrm{Im}\,\mathrm{Tr}(P_0 P_1) = 0$.
* `Papers.arxiv_2609_14031.trace_mul_eq_ofReal_re_of_posSemidef` — for positive-semidefinite
  matrices $P_0, P_1$, $\mathrm{Tr}(P_0 P_1)$ equals its real part coerced to $\mathbb{C}$, and
  `Papers.arxiv_2609_14031.norm_trace_mul_eq_re_of_posSemidef` identifies
  $\|\mathrm{Tr}(P_0 P_1)\|$ with $\mathrm{Re}\,\mathrm{Tr}(P_0 P_1)$.
* `Papers.arxiv_2609_14031.re_trace_mul_le_sqrt_mul_of_posSemidef` — Cauchy-Schwarz inequality
  $\mathrm{Re}\,\mathrm{Tr}(P_0 P_1) \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(P_0^2)\,
  \mathrm{Re}\,\mathrm{Tr}(P_1^2)}$ for positive-semidefinite $P_0, P_1$.
* `two_mul_norm_trace_mul_conjTranspose_le_re_trace_add` — Lemma 1 for square matrices $A_0, A_1
  \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$
  stated with the real part of the trace on the right-hand side.
* `two_mul_norm_trace_mul_conjTranspose_le_norm_trace_add` — Lemma 1 for square matrices $A_0,
  A_1 \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$
  stated with the norm of the trace on the right-hand side.
* `Papers.arxiv_2609_14031.two_mul_norm_trace_mul_conjTranspose_le` — rectangular generalization
  of Lemma 1 to $A_0, A_1 \in \mathrm{Matrix}\,m\,n\,\mathbb{C}$ (`main.tex` line 129).

## Source correspondence

* Lemma 1 (`\label{lem: tr-ineq}`, `main.tex` lines 56–79) ↔
  `Papers.arxiv_2609_14031.two_mul_norm_trace_mul_conjTranspose_le_re_trace_add`,
  `Papers.arxiv_2609_14031.two_mul_norm_trace_mul_conjTranspose_le_norm_trace_add`,
  `Papers.arxiv_2609_14031.two_mul_norm_trace_mul_conjTranspose_le`.
* Positive-semidefinite trace bounds (`main.tex` line 129) ↔
  `Papers.arxiv_2609_14031.re_trace_mul_nonneg_of_posSemidef`,
  `Papers.arxiv_2609_14031.trace_mul_eq_ofReal_re_of_posSemidef`,
  `Papers.arxiv_2609_14031.re_trace_mul_le_sqrt_mul_of_posSemidef`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2609_14031

/-- Local instance providing the non-unital continuous functional calculus on complex square
matrices without requiring a `DecidableEq` binder in theorem signatures. -/
local instance instNonUnitalContinuousFunctionalCalculusMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint := by
  classical
  infer_instance

section FrobeniusCauchySchwarz

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- For any complex matrix $X$, the real part of $\mathrm{Tr}(X^\dagger X)$ equals the squared
Frobenius norm $\|X\|_F^2$. -/
private lemma re_trace_conjTranspose_mul_self (X : Matrix m n ℂ) :
    RCLike.re (Xᴴ * X).trace = ‖X‖ ^ 2 := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq]

/-- The real part of $\mathrm{Tr}(X^\dagger X)$ is nonnegative for any complex matrix $X$. -/
private lemma re_trace_conjTranspose_mul_self_nonneg (X : Matrix m n ℂ) :
    0 ≤ RCLike.re (Xᴴ * X).trace := by
  rw [re_trace_conjTranspose_mul_self]
  positivity

/-- Cauchy-Schwarz inequality for the Frobenius trace inner product:
$\|\mathrm{Tr}(X^\dagger Y)\| \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(X^\dagger X)\,
\mathrm{Re}\,\mathrm{Tr}(Y^\dagger Y)}$. -/
private lemma norm_trace_conjTranspose_mul_le_sqrt (X Y : Matrix m n ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤
      Real.sqrt (RCLike.re (Xᴴ * X).trace * RCLike.re (Yᴴ * Y).trace) := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, re_trace_conjTranspose_mul_self,
    re_trace_conjTranspose_mul_self, Real.sqrt_mul (sq_nonneg ‖X‖),
    Real.sqrt_sq (norm_nonneg X), Real.sqrt_sq (norm_nonneg Y)]
  exact norm_inner_le_norm X Y

end FrobeniusCauchySchwarz

section PosSemidefTrace

variable {n : Type*} [Fintype n]

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$, the trace $\mathrm{Tr}(P_0 P_1)$ is
nonnegative in the complex order (hence real and nonnegative). -/
private lemma trace_mul_nonneg_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    0 ≤ (P₀ * P₁).trace := by
  classical
  have hsqrt₀ : (CFC.sqrt P₀).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P₀)
  have hsand : (CFC.sqrt P₀ * P₁ * CFC.sqrt P₀).PosSemidef := by
    have := hP₁.conjTranspose_mul_mul_same (CFC.sqrt P₀)
    rwa [hsqrt₀.isHermitian.eq] at this
  rw [trace_mul_comm, ← hP₀.trace_sqrt_mul_mul_sqrt P₁]
  exact hsand.trace_nonneg

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$,
$\mathrm{Re}\,\mathrm{Tr}(P_0 P_1) \ge 0$. -/
theorem re_trace_mul_nonneg_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    0 ≤ RCLike.re (P₀ * P₁).trace :=
  (RCLike.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hP₀ hP₁)).1

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$,
$\mathrm{Im}\,\mathrm{Tr}(P_0 P_1) = 0$. -/
theorem im_trace_mul_eq_zero_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    RCLike.im (P₀ * P₁).trace = 0 :=
  (RCLike.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hP₀ hP₁)).2

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$, $\mathrm{Tr}(P_0 P_1)$ is equal to
its real part coerced to $\mathbb{C}$. -/
theorem trace_mul_eq_ofReal_re_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    (P₀ * P₁).trace = (RCLike.re (P₀ * P₁).trace : ℂ) := by
  apply Complex.ext
  · rfl
  · exact im_trace_mul_eq_zero_of_posSemidef hP₀ hP₁

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$, $\|\mathrm{Tr}(P_0 P_1)\|$ equals
$\mathrm{Re}\,\mathrm{Tr}(P_0 P_1)$. -/
theorem norm_trace_mul_eq_re_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    ‖(P₀ * P₁).trace‖ = RCLike.re (P₀ * P₁).trace := by
  conv_lhs => rw [trace_mul_eq_ofReal_re_of_posSemidef hP₀ hP₁]
  rw [Complex.norm_real, Real.norm_of_nonneg (re_trace_mul_nonneg_of_posSemidef hP₀ hP₁)]

/-- For positive-semidefinite complex matrices $P_0$ and $P_1$,
$\mathrm{Re}\,\mathrm{Tr}(P_0 P_1) \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(P_0^2)\,
\mathrm{Re}\,\mathrm{Tr}(P_1^2)}$ (`main.tex` line 129). -/
theorem re_trace_mul_le_sqrt_mul_of_posSemidef {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    RCLike.re (P₀ * P₁).trace ≤
      Real.sqrt (RCLike.re (P₀ * P₀).trace * RCLike.re (P₁ * P₁).trace) := by
  rw [← norm_trace_mul_eq_re_of_posSemidef hP₀ hP₁]
  simpa only [hP₀.isHermitian.eq, hP₁.isHermitian.eq] using
    norm_trace_conjTranspose_mul_le_sqrt P₀ P₁

end PosSemidefTrace

section SquareTraceInequality

/-- Arithmetic-geometric mean inequality $2\sqrt{ab} \le a + b$ for nonnegative real numbers. -/
private lemma two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt a - Real.sqrt b) ^ 2 = a - 2 * Real.sqrt (a * b) + b := by
    calc (Real.sqrt a - Real.sqrt b) ^ 2
        = Real.sqrt a ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 := by ring
      _ = a - 2 * Real.sqrt (a * b) + b := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb, ← Real.sqrt_mul ha]
  linarith

variable {ι : Type*}

/-- A diagonal complex matrix with nonnegative real entries is positive semidefinite. -/
private lemma posSemidef_diagonal_ofReal [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
  PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)

/-- A diagonal complex matrix with real entries is Hermitian. -/
private lemma conjTranspose_diagonal_ofReal [DecidableEq ι] (d : ι → ℝ) :
    (diagonal (fun i ↦ (d i : ℂ)))ᴴ = diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j
  rw [conjTranspose_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : j ≠ i := Ne.symm h
    simp [diagonal, h, h']

variable [Fintype ι]

/-- Trace cyclicity identity (`main.tex` lines 69–70):
$\mathrm{Tr}((W_0 S_0^2 W_0^\dagger)(W_1 S_1^2 W_1^\dagger)) = \mathrm{Tr}(X^\dagger X)$
for $X = S_1 W_1^\dagger W_0 S_0$ and Hermitian $S_0, S_1$. -/
private lemma trace_conj_mul_conj_eq_trace_conjTranspose_mul
    (W₀ W₁ S₀ S₁ : Matrix ι ι ℂ) (hS₀ : S₀ᴴ = S₀) (hS₁ : S₁ᴴ = S₁) :
    ((W₀ * (S₀ * S₀) * W₀ᴴ) * (W₁ * (S₁ * S₁) * W₁ᴴ)).trace =
      ((S₁ * W₁ᴴ * W₀ * S₀)ᴴ * (S₁ * W₁ᴴ * W₀ * S₀)).trace := by
  calc ((W₀ * (S₀ * S₀) * W₀ᴴ) * (W₁ * (S₁ * S₁) * W₁ᴴ)).trace
      = ((W₀ * (S₀ * S₀)) * (W₀ᴴ * (W₁ * (S₁ * S₁) * W₁ᴴ))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((W₀ᴴ * (W₁ * (S₁ * S₁) * W₁ᴴ)) * (W₀ * (S₀ * S₀))).trace :=
          trace_mul_comm _ _
    _ = ((W₀ᴴ * (W₁ * (S₁ * S₁) * W₁ᴴ) * (W₀ * S₀)) * S₀).trace := by
          simp only [Matrix.mul_assoc]
    _ = (S₀ * (W₀ᴴ * (W₁ * (S₁ * S₁) * W₁ᴴ) * (W₀ * S₀))).trace :=
          trace_mul_comm _ _
    _ = ((S₁ * W₁ᴴ * W₀ * S₀)ᴴ * (S₁ * W₁ᴴ * W₀ * S₀)).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS₀, hS₁, Matrix.mul_assoc]

/-- Trace cyclicity identity (`main.tex` lines 75–76):
for $X = S_1 U_1^\dagger U_0 S_0$ and $Y = S_1 V_1 V_0^\dagger S_0$ with Hermitian $S_0, S_1$,
$\mathrm{Tr}(Y^\dagger X) = \mathrm{Tr}((U_0 S_0^2 V_0)(U_1 S_1^2 V_1)^\dagger)$. -/
private lemma trace_conjTranspose_mul_eq_trace_mul_conjTranspose
    (U₀ V₀ U₁ V₁ S₀ S₁ : Matrix ι ι ℂ) (hS₀ : S₀ᴴ = S₀) (hS₁ : S₁ᴴ = S₁) :
    ((S₁ * V₁ * V₀ᴴ * S₀)ᴴ * (S₁ * U₁ᴴ * U₀ * S₀)).trace =
      ((U₀ * (S₀ * S₀) * V₀) * (U₁ * (S₁ * S₁) * V₁)ᴴ).trace := by
  calc ((S₁ * V₁ * V₀ᴴ * S₀)ᴴ * (S₁ * U₁ᴴ * U₀ * S₀)).trace
      = (S₀ * ((V₀ * (V₁ᴴ * (S₁ * S₁) * U₁ᴴ)) * (U₀ * S₀))).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS₀, hS₁, Matrix.mul_assoc]
    _ = (((V₀ * (V₁ᴴ * (S₁ * S₁) * U₁ᴴ)) * (U₀ * S₀)) * S₀).trace :=
          trace_mul_comm _ _
    _ = ((V₀ * (V₁ᴴ * (S₁ * S₁) * U₁ᴴ)) * (U₀ * (S₀ * S₀))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((U₀ * (S₀ * S₀)) * (V₀ * (V₁ᴴ * (S₁ * S₁) * U₁ᴴ))).trace :=
          trace_mul_comm _ _
    _ = ((U₀ * (S₀ * S₀) * V₀) * (U₁ * (S₁ * S₁) * V₁)ᴴ).trace := by
          simp only [conjTranspose_mul, hS₁, Matrix.mul_assoc]

variable [DecidableEq ι]

/-- The square of the diagonal matrix $\mathrm{diag}(\sqrt{d_i})$ is $\mathrm{diag}(d_i)$ when
$d_i \ge 0$. -/
private lemma diagonal_sqrt_mul_self {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) * diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) =
      diagonal (fun i ↦ (d i : ℂ)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]

/-- Given a two-sided unitary factorization $A = U D V$ with nonnegative real diagonal $D$,
$\sqrt{A A^\dagger} = U D U^\dagger$. -/
private lemma sqrt_mul_conjTranspose_of_unitary_mul_diagonal_mul_unitary
    (A : Matrix ι ι ℂ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (U V : unitaryGroup ι ℂ)
    (hA : A = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix ι ι ℂ)) :
    CFC.sqrt (A * Aᴴ) =
      (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  set D : Matrix ι ι ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hD : D.PosSemidef := posSemidef_diagonal_ofReal hd
  have hDH : Dᴴ = D := conjTranspose_diagonal_ofReal d
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hVV : (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hsq : ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ) *
      ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ) = A * Aᴴ := by
    rw [hA]
    simp only [conjTranspose_mul, hDH, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ, hUU, one_mul,
      ← Matrix.mul_assoc (V : Matrix ι ι ℂ), hVV, one_mul]
  exact (CFC.sqrt_eq_iff (A * Aᴴ) ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ)
    (posSemidef_self_mul_conjTranspose A).nonneg
    (hD.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)).nonneg).mpr hsq

/-- Given a two-sided unitary factorization $A = U D V$ with nonnegative real diagonal $D$,
$\sqrt{A^\dagger A} = V^\dagger D V$. -/
private lemma sqrt_conjTranspose_mul_of_unitary_mul_diagonal_mul_unitary
    (A : Matrix ι ι ℂ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (U V : unitaryGroup ι ℂ)
    (hA : A = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix ι ι ℂ)) :
    CFC.sqrt (Aᴴ * A) =
      (V : Matrix ι ι ℂ)ᴴ * diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix ι ι ℂ) := by
  set D : Matrix ι ι ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hD : D.PosSemidef := posSemidef_diagonal_ofReal hd
  have hDH : Dᴴ = D := conjTranspose_diagonal_ofReal d
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hVV : (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hsq : ((V : Matrix ι ι ℂ)ᴴ * D * (V : Matrix ι ι ℂ)) *
      ((V : Matrix ι ι ℂ)ᴴ * D * (V : Matrix ι ι ℂ)) = Aᴴ * A := by
    rw [hA]
    simp only [conjTranspose_mul, hDH, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix ι ι ℂ), hVV, one_mul,
      ← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ, hUU, one_mul]
  exact (CFC.sqrt_eq_iff (Aᴴ * A) ((V : Matrix ι ι ℂ)ᴴ * D * (V : Matrix ι ι ℂ))
    (posSemidef_conjTranspose_mul_self A).nonneg
    (hD.conjTranspose_mul_mul_same (V : Matrix ι ι ℂ)).nonneg).mpr hsq

/-- Lemma 1 for any two square matrices equipped with two-sided unitary
diagonal factorizations (`main.tex` lines 62–79). -/
private lemma two_mul_norm_trace_mul_conjTranspose_le_of_svd
    (A₀ A₁ : Matrix ι ι ℂ) (d₀ d₁ : ι → ℝ) (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (U₀ V₀ U₁ V₁ : unitaryGroup ι ℂ)
    (hA₀ : A₀ = (U₀ : Matrix ι ι ℂ) * diagonal (fun i ↦ (d₀ i : ℂ)) * (V₀ : Matrix ι ι ℂ))
    (hA₁ : A₁ = (U₁ : Matrix ι ι ℂ) * diagonal (fun i ↦ (d₁ i : ℂ)) * (V₁ : Matrix ι ι ℂ)) :
    2 * ‖(A₀ * A₁ᴴ).trace‖ ≤
      RCLike.re (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ)).trace +
        RCLike.re (CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace := by
  let S₀ : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (d₀ i) : ℂ))
  let S₁ : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (d₁ i) : ℂ))
  have hS₀H : S₀ᴴ = S₀ := conjTranspose_diagonal_ofReal _
  have hS₁H : S₁ᴴ = S₁ := conjTranspose_diagonal_ofReal _
  have hS₀sq : S₀ * S₀ = diagonal (fun i ↦ (d₀ i : ℂ)) := diagonal_sqrt_mul_self hd₀
  have hS₁sq : S₁ * S₁ = diagonal (fun i ↦ (d₁ i : ℂ)) := diagonal_sqrt_mul_self hd₁
  let X : Matrix ι ι ℂ := S₁ * (U₁ : Matrix ι ι ℂ)ᴴ * (U₀ : Matrix ι ι ℂ) * S₀
  let Y : Matrix ι ι ℂ := S₁ * (V₁ : Matrix ι ι ℂ) * (V₀ : Matrix ι ι ℂ)ᴴ * S₀
  have htrX : (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ)).trace = (Xᴴ * X).trace := by
    rw [sqrt_mul_conjTranspose_of_unitary_mul_diagonal_mul_unitary A₀ d₀ hd₀ U₀ V₀ hA₀,
      sqrt_mul_conjTranspose_of_unitary_mul_diagonal_mul_unitary A₁ d₁ hd₁ U₁ V₁ hA₁,
      ← hS₀sq, ← hS₁sq]
    exact trace_conj_mul_conj_eq_trace_conjTranspose_mul
      (U₀ : Matrix ι ι ℂ) (U₁ : Matrix ι ι ℂ) S₀ S₁ hS₀H hS₁H
  have htrY : (CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace = (Yᴴ * Y).trace := by
    rw [sqrt_conjTranspose_mul_of_unitary_mul_diagonal_mul_unitary A₀ d₀ hd₀ U₀ V₀ hA₀,
      sqrt_conjTranspose_mul_of_unitary_mul_diagonal_mul_unitary A₁ d₁ hd₁ U₁ V₁ hA₁,
      ← hS₀sq, ← hS₁sq]
    have hV := trace_conj_mul_conj_eq_trace_conjTranspose_mul
      (V₀ : Matrix ι ι ℂ)ᴴ (V₁ : Matrix ι ι ℂ)ᴴ S₀ S₁ hS₀H hS₁H
    simpa only [conjTranspose_conjTranspose] using hV
  have htrYX : (Yᴴ * X).trace = (A₀ * A₁ᴴ).trace := by
    have hUV := trace_conjTranspose_mul_eq_trace_mul_conjTranspose
      (U₀ : Matrix ι ι ℂ) (V₀ : Matrix ι ι ℂ) (U₁ : Matrix ι ι ℂ) (V₁ : Matrix ι ι ℂ)
      S₀ S₁ hS₀H hS₁H
    rw [hS₀sq, hS₁sq, ← hA₀, ← hA₁] at hUV
    exact hUV
  rw [htrX, htrY, ← htrYX]
  have hCS := norm_trace_conjTranspose_mul_le_sqrt Y X
  have hAMGM := two_mul_sqrt_mul_le_add
    (re_trace_conjTranspose_mul_self_nonneg Y)
    (re_trace_conjTranspose_mul_self_nonneg X)
  linarith

/-- Reindexing two square matrices along the same equivalence commutes with multiplication. -/
private lemma submatrix_equiv_mul {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A B : Matrix n n ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e :=
  submatrix_mul_equiv A B e e e

/-- Reindexing a square matrix along an equivalence on both axes preserves the trace. -/
private lemma trace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix n n ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simpa [trace] using Equiv.sum_comp e (fun i ↦ A i i)

/-- Reindexing a positive-semidefinite matrix along an equivalence commutes with `CFC.sqrt`. -/
private lemma sqrt_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    CFC.sqrt (P.submatrix e e) = (CFC.sqrt P).submatrix e e := by
  have hsqrtP : (CFC.sqrt P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  refine (CFC.sqrt_eq_iff (P.submatrix e e) ((CFC.sqrt P).submatrix e e)
    (hP.submatrix e).nonneg (hsqrtP.submatrix e).nonneg).mpr ?_
  rw [submatrix_equiv_mul, CFC.sqrt_mul_sqrt_self P hP.nonneg]

/-- **Lemma 1** (`\label{lem: tr-ineq}`, `main.tex` lines 56–79): for any two square complex
matrices $A_0, A_1$ of the same order,
$$2 \|\mathrm{Tr}(A_0 A_1^\dagger)\| \le
  \mathrm{Re}\,\mathrm{Tr}\!\left(\sqrt{A_0 A_0^\dagger}\sqrt{A_1 A_1^\dagger} +
  \sqrt{A_0^\dagger A_0}\sqrt{A_1^\dagger A_1}\right).$$ -/
theorem two_mul_norm_trace_mul_conjTranspose_le_re_trace_add
    {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℂ) :
    2 * ‖(A₀ * A₁ᴴ).trace‖ ≤
      RCLike.re (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ) +
        CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace := by
  let e := (Fintype.equivFin n).symm
  obtain ⟨U₀, V₀, hA₀⟩ := exists_unitary_mul_diagonal_mul_unitary (A₀.submatrix e e)
  obtain ⟨U₁, V₁, hA₁⟩ := exists_unitary_mul_diagonal_mul_unitary (A₁.submatrix e e)
  have hfin := two_mul_norm_trace_mul_conjTranspose_le_of_svd
    (A₀.submatrix e e) (A₁.submatrix e e) _ _
    (fun i ↦ (toEuclideanLin (A₀.submatrix e e)).singularValues_nonneg i)
    (fun i ↦ (toEuclideanLin (A₁.submatrix e e)).singularValues_nonneg i)
    U₀ V₀ U₁ V₁ hA₀ hA₁
  have htr : ((A₀.submatrix e e) * (A₁.submatrix e e)ᴴ).trace = (A₀ * A₁ᴴ).trace := by
    rw [conjTranspose_submatrix, submatrix_equiv_mul, trace_submatrix_equiv]
  have htr₁ : (CFC.sqrt ((A₀.submatrix e e) * (A₀.submatrix e e)ᴴ) *
      CFC.sqrt ((A₁.submatrix e e) * (A₁.submatrix e e)ᴴ)).trace =
      (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ)).trace := by
    rw [conjTranspose_submatrix, submatrix_equiv_mul,
      conjTranspose_submatrix, submatrix_equiv_mul,
      sqrt_submatrix_equiv e (posSemidef_self_mul_conjTranspose A₀),
      sqrt_submatrix_equiv e (posSemidef_self_mul_conjTranspose A₁),
      submatrix_equiv_mul, trace_submatrix_equiv]
  have htr₂ : (CFC.sqrt ((A₀.submatrix e e)ᴴ * (A₀.submatrix e e)) *
      CFC.sqrt ((A₁.submatrix e e)ᴴ * (A₁.submatrix e e))).trace =
      (CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace := by
    rw [conjTranspose_submatrix, submatrix_equiv_mul,
      conjTranspose_submatrix, submatrix_equiv_mul,
      sqrt_submatrix_equiv e (posSemidef_conjTranspose_mul_self A₀),
      sqrt_submatrix_equiv e (posSemidef_conjTranspose_mul_self A₁),
      submatrix_equiv_mul, trace_submatrix_equiv]
  rw [htr, htr₁, htr₂] at hfin
  simpa only [trace_add, map_add] using hfin

/-- **Lemma 1** (`\label{lem: tr-ineq}`, `main.tex` lines 56–79) with the norm of the trace on the
right-hand side:
$$2 \|\mathrm{Tr}(A_0 A_1^\dagger)\| \le
  \left\|\mathrm{Tr}\!\left(\sqrt{A_0 A_0^\dagger}\sqrt{A_1 A_1^\dagger} +
  \sqrt{A_0^\dagger A_0}\sqrt{A_1^\dagger A_1}\right)\right\|.$$ -/
theorem two_mul_norm_trace_mul_conjTranspose_le_norm_trace_add
    {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℂ) :
    2 * ‖(A₀ * A₁ᴴ).trace‖ ≤
      ‖(CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ) +
        CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace‖ :=
  (two_mul_norm_trace_mul_conjTranspose_le_re_trace_add A₀ A₁).trans
    (Complex.re_le_norm _)

end SquareTraceInequality

section RectangularTraceInequality

variable {m n : Type*}

/-- Extending a positive-semidefinite matrix $P$ by zero blocks in the lower-right corner yields a
positive-semidefinite block matrix. -/
private lemma posSemidef_fromBlocks_zero_right [Finite m] [Finite n]
    {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    (fromBlocks P (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ)).PosSemidef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  set S := CFC.sqrt P
  have hSH : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hSsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hfac : fromBlocks P (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ) =
      (fromBlocks S (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ))ᴴ *
        fromBlocks S (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hSH, hSsq]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

/-- Extending a positive-semidefinite matrix $Q$ by zero blocks in the upper-left corner yields a
positive-semidefinite block matrix. -/
private lemma posSemidef_fromBlocks_zero_left [Finite m] [Finite n]
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) Q).PosSemidef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  set T := CFC.sqrt Q
  have hTH : Tᴴ = T :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq
  have hTsq : T * T = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hfac : fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) Q =
      (fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) T)ᴴ *
        fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) T := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hTH, hTsq]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

variable [Fintype m] [Fintype n]

/-- The trace of a $2 \times 2$ block matrix is the sum of the traces of its diagonal blocks. -/
private lemma trace_fromBlocks (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- **Rectangular Trace Inequality** (Lemma 1 / `main.tex` line 129): for any two rectangular
complex matrices $A_0, A_1 \in \mathrm{Matrix}\,m\,n\,\mathbb{C}$,
$$2 \|\mathrm{Tr}(A_0 A_1^\dagger)\| \le
  \mathrm{Re}\,\mathrm{Tr}\!\left(\sqrt{A_0 A_0^\dagger}\sqrt{A_1 A_1^\dagger}\right) +
  \mathrm{Re}\,\mathrm{Tr}\!\left(\sqrt{A_0^\dagger A_0}\sqrt{A_1^\dagger A_1}\right).$$ -/
theorem two_mul_norm_trace_mul_conjTranspose_le (A₀ A₁ : Matrix m n ℂ) :
    2 * ‖(A₀ * A₁ᴴ).trace‖ ≤
      RCLike.re (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ)).trace +
        RCLike.re (CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace := by
  have hsqrtR {P : Matrix m m ℂ} (hP : P.PosSemidef) :
      CFC.sqrt (fromBlocks P (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ)) =
        fromBlocks (CFC.sqrt P) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ) := by
    have hsqrtP : (CFC.sqrt P).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
    refine CFC.sqrt_unique (A := Matrix (m ⊕ n) (m ⊕ n) ℂ) ?_
      (posSemidef_fromBlocks_zero_right hsqrtP).nonneg
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  have hsqrtL {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
      CFC.sqrt (fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) Q) =
        fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (CFC.sqrt Q) := by
    have hsqrtQ : (CFC.sqrt Q).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
    refine CFC.sqrt_unique (A := Matrix (m ⊕ n) (m ⊕ n) ℂ) ?_
      (posSemidef_fromBlocks_zero_left hsqrtQ).nonneg
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  let tildeA₀ : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 0 A₀ 0 0
  let tildeA₁ : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 0 A₁ 0 0
  have h := two_mul_norm_trace_mul_conjTranspose_le_re_trace_add tildeA₀ tildeA₁
  have htr : (tildeA₀ * tildeA₁ᴴ).trace = (A₀ * A₁ᴴ).trace := by
    simp [tildeA₀, tildeA₁, fromBlocks_conjTranspose, fromBlocks_multiply, trace_fromBlocks]
  have h₀R : tildeA₀ * tildeA₀ᴴ = fromBlocks (A₀ * A₀ᴴ) 0 0 0 := by
    simp [tildeA₀, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h₁R : tildeA₁ * tildeA₁ᴴ = fromBlocks (A₁ * A₁ᴴ) 0 0 0 := by
    simp [tildeA₁, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h₀L : tildeA₀ᴴ * tildeA₀ = fromBlocks 0 0 0 (A₀ᴴ * A₀) := by
    simp [tildeA₀, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h₁L : tildeA₁ᴴ * tildeA₁ = fromBlocks 0 0 0 (A₁ᴴ * A₁) := by
    simp [tildeA₁, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [htr, h₀R, h₁R, h₀L, h₁L,
    hsqrtR (posSemidef_self_mul_conjTranspose A₀),
    hsqrtR (posSemidef_self_mul_conjTranspose A₁),
    hsqrtL (posSemidef_conjTranspose_mul_self A₀),
    hsqrtL (posSemidef_conjTranspose_mul_self A₁)] at h
  have hR_mul :
      (fromBlocks (CFC.sqrt (A₀ * A₀ᴴ)) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (0 : Matrix n n ℂ) *
        fromBlocks (CFC.sqrt (A₁ * A₁ᴴ)) 0 0 0).trace =
        (CFC.sqrt (A₀ * A₀ᴴ) * CFC.sqrt (A₁ * A₁ᴴ)).trace := by
    simp [fromBlocks_multiply, trace_fromBlocks]
  have hL_mul :
      (fromBlocks (0 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) (CFC.sqrt (A₀ᴴ * A₀)) *
        fromBlocks 0 0 0 (CFC.sqrt (A₁ᴴ * A₁))).trace =
        (CFC.sqrt (A₀ᴴ * A₀) * CFC.sqrt (A₁ᴴ * A₁)).trace := by
    simp [fromBlocks_multiply, trace_fromBlocks]
  rw [trace_add, hR_mul, hL_mul, map_add] at h
  exact h

end RectangularTraceInequality

end Papers.arxiv_2609_14031
