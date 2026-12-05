module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StabilizabilityHautus
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2608_19010.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Open-Disk $\alpha$-Stabilizability, Quadratic Stabilization, and Stabilizability Radius

This module formalizes the static state-feedback quadratic stabilization theory and the radius of
$\alpha$-quadratic stabilizability for discrete-time linear time-invariant (LTI) systems
$x(t + 1) = A x(t) + B u(t)$ on canonical real matrix-pair spaces
`Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ`.

Specifically, building on `Matrix.IsDiskStabilizable` and
`Papers.arxiv_2608_19010.matrixPairBall`, we establish:

* **$\alpha$-stabilizable system sets and Hautus–Lyapunov equivalence**: the set
  `Papers.arxiv_2608_19010.alphaStabilizableSet` representing $\Sigma_{\mathrm{stab}}(\alpha)$
  (and its unit-disk
  specialization `Papers.arxiv_2608_19010.stabilizableSet`), monotonicity in $\alpha$, emptiness
  for $\alpha \le 0$
  when $n > 0$, and the three-way equivalence (`Papers.arxiv_2608_19010.alpha_hautus_tfae`)
  between open-disk
  $\alpha$-stabilizability, the complex Hautus pencil rank test on $|\lambda| \ge \alpha$, and the
  scaled Stein–Lyapunov inequality $\alpha^2 P - (A + B K)^\top P (A + B K) > 0$.
* **$\alpha$-quadratic stabilizability of system sets**:
  `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable`
  and `Papers.arxiv_2608_19010.IsQuadraticallyStabilizable`, subset anti-monotonicity, rate
  monotonicity,
  containment in $\Sigma_{\mathrm{stab}}(\alpha)$, and the uniform Loewner normalization
  $P \ge I$, $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ on compact uncertainty sets for
  $\alpha \in (0, 1]$
  (`Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_iff_exists_ge_one`).
* **Smallest singular value of shifted nilpotent matrices**:
  `Papers.arxiv_2608_19010.smallestSingularValue` as
  the $(n - 1)$-st singular value of `Matrix.toEuclideanLin N` for $n > 0$, together with the strict
  inequality $\sigma_{\min}(\alpha I - M) < \alpha$ for every nonzero nilpotent matrix $M$ and
  $\alpha > 0$ (`Papers.arxiv_2608_19010.smallestSingularValue_sub_lt_of_isNilpotent`).
* **Radius of $\alpha$-quadratic stabilizability**: `Papers.arxiv_2608_19010.quadStabRadius`
  representing
  $\rho_\alpha(\hat{A}, \hat{B})$, sharp bounds $0 \le \rho_\alpha(\hat{A}, \hat{B}) \le \alpha$,
  the characterization $\rho_\alpha(\hat{A}, \hat{B}) = \alpha \iff \hat{A} = 0$
  (`Papers.arxiv_2608_19010.quadStabRadius_eq_alpha_iff`), the characterization
  $\rho_\alpha(\hat{A}, \hat{B}) = 0 \iff (\hat{A}, \hat{B}) \notin \Sigma_{\mathrm{stab}}(\alpha)$
  (`Papers.arxiv_2608_19010.quadStabRadius_eq_zero_iff`), and lower semicontinuity of
  $\rho_\alpha$
  (`Papers.arxiv_2608_19010.lowerSemicontinuous_quadStabRadius`).

## Main declarations

* **$\alpha$-stabilizable sets and Hautus–Lyapunov test**:
  `Papers.arxiv_2608_19010.alphaStabilizableSet`,
  `Papers.arxiv_2608_19010.alphaStabilizableSet_def`,
  `Papers.arxiv_2608_19010.mem_alphaStabilizableSet_iff`,
  `Papers.arxiv_2608_19010.stabilizableSet`,
  `Papers.arxiv_2608_19010.stabilizableSet_def`,
  `Papers.arxiv_2608_19010.mem_stabilizableSet_iff`,
  `Papers.arxiv_2608_19010.mem_stabilizableSet_iff_isStabilizable`,
  `Papers.arxiv_2608_19010.alphaStabilizableSet_mono`,
  `Papers.arxiv_2608_19010.alphaStabilizableSet_eq_empty_of_nonpos`,
  `Papers.arxiv_2608_19010.alpha_hautus_tfae`,
  `Papers.arxiv_2608_19010.mem_alphaStabilizableSet_iff_forall_rank_fromCols`,
  `Papers.arxiv_2608_19010.mem_alphaStabilizableSet_iff_exists_posDef_lyapunov`.
* **$\alpha$-quadratic stabilizability and compact Loewner normalization**:
  `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_def`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_iff`,
  `Papers.arxiv_2608_19010.IsQuadraticallyStabilizable`,
  `Papers.arxiv_2608_19010.isQuadraticallyStabilizable_def`,
  `Papers.arxiv_2608_19010.isQuadraticallyStabilizable_iff`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_empty`,
  `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable.of_subset`,
  `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable.mono_alpha`,
  `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable.subset_alphaStabilizableSet`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_singleton_iff`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_iff_exists_ge_one`,
  `Papers.arxiv_2608_19010.isQuadraticallyStabilizable_iff_exists_ge_one`.
* **Smallest singular value of shifted nilpotent matrices**:
  `Papers.arxiv_2608_19010.smallestSingularValue`,
  `Papers.arxiv_2608_19010.smallestSingularValue_def`,
  `Papers.arxiv_2608_19010.smallestSingularValue_nonneg`,
  `Papers.arxiv_2608_19010.smallestSingularValue_le_singularValues`,
  `Papers.arxiv_2608_19010.smallestSingularValue_sub_lt_of_isNilpotent`.
* **Radius of $\alpha$-quadratic stabilizability**:
  `Papers.arxiv_2608_19010.quadStabRadius`, `Papers.arxiv_2608_19010.quadStabRadius_def`,
  `Papers.arxiv_2608_19010.quadStabRadius_of_isDiskStabilizable`,
  `Papers.arxiv_2608_19010.quadStabRadius_of_not_isDiskStabilizable`,
  `Papers.arxiv_2608_19010.le_alpha_of_isAlphaQuadraticallyStabilizable_matrixPairBall`,
  `Papers.arxiv_2608_19010.bddAbove_quadStabRadius_set`,
  `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius`,
  `Papers.arxiv_2608_19010.le_quadStabRadius_of_isAlphaQuadraticallyStabilizable`,
  `Papers.arxiv_2608_19010.quadStabRadius_nonneg`,
  `Papers.arxiv_2608_19010.quadStabRadius_le_alpha`,
  `Papers.arxiv_2608_19010.quadStabRadius_mem_Icc`,
  `Papers.arxiv_2608_19010.quadStabRadius_zero_left`,
  `Papers.arxiv_2608_19010.quadStabRadius_eq_alpha_iff`,
  `Papers.arxiv_2608_19010.exists_pos_isAlphaQuadraticallyStabilizable_matrixPairBall`,
  `Papers.arxiv_2608_19010.quadStabRadius_eq_zero_iff`,
  `Papers.arxiv_2608_19010.quadStabRadius_pos_iff`,
  `Papers.arxiv_2608_19010.lowerSemicontinuous_quadStabRadius`.

## Source correspondence

Corresponds to Section IV and Appendix Subsections A, B, and C of Amir Shakouri, Marieke Heidema,
and Henk J. van Waarde, *Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear
Dynamic Feedback* (`arXiv:2608.19010`):
* `quadratic_stabilization.tex` (Section IV):
  * $\alpha$-stabilizability and $\Sigma_{\mathrm{stab}}(\alpha)$, $\Sigma_{\mathrm{stab}}$
    (`lines 9–13, 32–37`): `Matrix.IsDiskStabilizable`,
    `Papers.arxiv_2608_19010.alphaStabilizableSet`,
    `Papers.arxiv_2608_19010.stabilizableSet`,
    `Papers.arxiv_2608_19010.alphaStabilizableSet_mono`.
  * Hautus and Lyapunov characterization (`lines 17–29`, proved in `appendix.tex:5–7`):
    `Papers.arxiv_2608_19010.alpha_hautus_tfae`,
    `Papers.arxiv_2608_19010.mem_alphaStabilizableSet_iff_forall_rank_fromCols`,
    `Papers.arxiv_2608_19010.mem_alphaStabilizableSet_iff_exists_posDef_lyapunov`.
  * $\alpha$-quadratic stabilizability (`lines 40–43`):
    `Papers.arxiv_2608_19010.IsAlphaQuadraticallyStabilizable`,
    `Papers.arxiv_2608_19010.IsQuadraticallyStabilizable`.
  * Compact nonstrict Loewner characterization (`lines 88–96`, proved in `appendix.tex:9–17`):
    `Papers.arxiv_2608_19010.isAlphaQuadraticallyStabilizable_iff_exists_ge_one`,
    `Papers.arxiv_2608_19010.isQuadraticallyStabilizable_iff_exists_ge_one`.
  * Radius of $\alpha$-quadratic stabilizability and its properties (`lines 148–153, 179–190`,
    proved in `appendix.tex:90–113`): `quadStabRadius`,
    `Papers.arxiv_2608_19010.quadStabRadius_mem_Icc`,
    `Papers.arxiv_2608_19010.quadStabRadius_eq_alpha_iff`,
    `Papers.arxiv_2608_19010.quadStabRadius_eq_zero_iff`.
* `appendix.tex` (Appendix C, `lines 82–88`):
  `Papers.arxiv_2608_19010.smallestSingularValue`,
  `Papers.arxiv_2608_19010.smallestSingularValue_sub_lt_of_isNilpotent`.

## Formalization Notes

All compiled statements in Section IV and Appendix Subsections A–C hold as stated under the paper's
standing dimension assumption $n \ge 1$ (`problem_statement.tex:5`). Note that in the proof of the
"only if" direction of `\label{lem:properties(b)}` (`appendix.tex:100–106`), the pair $(P_r, K_r)$
supplied by `\label{lem:QS_compact}` on the compact ball $\mathcal{B}_r(\hat{A}, \hat{B})$ depends
on $r \in (0, \alpha)$ because the open ball of radius $\alpha$ is not compact; here
`Papers.arxiv_2608_19010.quadStabRadius_eq_alpha_iff` establishes the exact statement
quantitatively on
$\mathcal{B}_r(\hat{A}, \hat{B})$ for each $r \in (0, \alpha)$ and passes to the limit
$r \uparrow \alpha$.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix

/-! ### 1. $\alpha$-Stabilizable System Sets -/

section AlphaStabilizableSet

/-- The set $\Sigma_{\mathrm{stab}}(\alpha)$ of matrix pairs
$(A, B) \in \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$ that are $\alpha$-disk
stabilizable by static linear state feedback. -/
def alphaStabilizableSet (n m : ℕ) (α : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {ab | Matrix.IsDiskStabilizable α ab.1 ab.2}

theorem alphaStabilizableSet_def (n m : ℕ) (α : ℝ) :
    alphaStabilizableSet n m α = {ab | Matrix.IsDiskStabilizable α ab.1 ab.2} :=
  rfl

@[simp, grind =]
theorem mem_alphaStabilizableSet_iff {n m : ℕ} {α : ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    ab ∈ alphaStabilizableSet n m α ↔ Matrix.IsDiskStabilizable α ab.1 ab.2 :=
  Iff.rfl

/-- The set $\Sigma_{\mathrm{stab}} = \Sigma_{\mathrm{stab}}(1)$ of Schur-stabilizable matrix pairs
$(A, B) \in \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$. -/
def stabilizableSet (n m : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  alphaStabilizableSet n m 1

theorem stabilizableSet_def (n m : ℕ) :
    stabilizableSet n m = alphaStabilizableSet n m 1 :=
  rfl

@[simp, grind =]
theorem mem_stabilizableSet_iff {n m : ℕ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    ab ∈ stabilizableSet n m ↔ Matrix.IsDiskStabilizable 1 ab.1 ab.2 :=
  Iff.rfl

/-- Membership in `stabilizableSet n m` coincides with standard discrete-time stabilizability
`Matrix.IsStabilizable`. -/
theorem mem_stabilizableSet_iff_isStabilizable {n m : ℕ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    ab ∈ stabilizableSet n m ↔ Matrix.IsStabilizable ab.1 ab.2 :=
  Matrix.isDiskStabilizable_one_iff_isStabilizable

/-- The $\alpha$-stabilizable system set $\Sigma_{\mathrm{stab}}(\alpha)$ is monotone with respect
to the spectral radius bound $\alpha$. -/
theorem alphaStabilizableSet_mono {n m : ℕ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    alphaStabilizableSet n m α₁ ⊆ alphaStabilizableSet n m α₂ :=
  fun _ hab ↦ hab.mono hα

/-- For $n > 0$ and $\alpha \le 0$, the $\alpha$-stabilizable system set
$\Sigma_{\mathrm{stab}}(\alpha)$ is empty. -/
theorem alphaStabilizableSet_eq_empty_of_nonpos {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≤ 0) :
    alphaStabilizableSet n m α = ∅ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Set.eq_empty_of_forall_notMem fun _ hab ↦
    Matrix.not_isDiskStabilizable_of_nonpos hα hab

end AlphaStabilizableSet

/-! ### 2. Hautus Rank and Scaled Stein–Lyapunov Characterizations -/

section AlphaHautus

/-- Equivalence of $\alpha$-disk stabilizability, the complex Hautus pencil rank condition
$\mathrm{rank}\,[A - \mu I \;\; B] = n$ for all $\mu \in \mathbb{C}$ with $|\mu| \ge \alpha$, and
existence of $P > 0$ and $K$ satisfying $\alpha^2 P - (A + B K)^\top P (A + B K) > 0$, valid for
every $\alpha > 0$. -/
theorem alpha_hautus_tfae {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {α : ℝ} (hα : 0 < α) :
    List.TFAE [
      Matrix.IsDiskStabilizable α A B,
      ∀ μ : ℂ, α ≤ ‖μ‖ →
        (Matrix.fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))).rank = n,
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        P.PosDef ∧ ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef] := by
  simpa only [Fintype.card_fin] using Matrix.isDiskStabilizable_tfae hα A B

/-- Complex Hautus pencil rank characterization of membership in $\Sigma_{\mathrm{stab}}(\alpha)$
for $\alpha > 0$. -/
theorem mem_alphaStabilizableSet_iff_forall_rank_fromCols {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ alphaStabilizableSet n m α ↔
      ∀ μ : ℂ, α ≤ ‖μ‖ →
        (Matrix.fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))).rank = n := by
  rw [mem_alphaStabilizableSet_iff, Matrix.isDiskStabilizable_iff_forall_rank_fromCols hα,
    Fintype.card_fin]

/-- Scaled positive-definite Stein–Lyapunov characterization of membership in
$\Sigma_{\mathrm{stab}}(\alpha)$ for $\alpha > 0$. -/
theorem mem_alphaStabilizableSet_iff_exists_posDef_lyapunov {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ alphaStabilizableSet n m α ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        P.PosDef ∧ ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef := by
  rw [mem_alphaStabilizableSet_iff, Matrix.isDiskStabilizable_iff_exists_posDef_lyapunov hα]

end AlphaHautus

/-! ### 3. $\alpha$-Quadratic Stabilizability of System Sets -/

section QuadraticStabilizable

/-- A set $\mathcal{S}$ of matrix pairs $(A, B) \in \mathbb{R}^{n \times n} \times
\mathbb{R}^{n \times m}$ is $\alpha$-quadratically stabilizable if there exist a single positive
definite matrix $P > 0$ and a single static state-feedback gain $K \in \mathbb{R}^{m \times n}$
such that $\alpha^2 P - (A + B K)^\top P (A + B K) > 0$ holds simultaneously for all
$(A, B) \in \mathcal{S}$. -/
def IsAlphaQuadraticallyStabilizable {n m : ℕ} (α : ℝ)
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
    P.PosDef ∧ ∀ ab ∈ S, ((α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)).PosDef

theorem isAlphaQuadraticallyStabilizable_def {n m : ℕ} (α : ℝ)
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    IsAlphaQuadraticallyStabilizable α S =
      (∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        P.PosDef ∧
          ∀ ab ∈ S, ((α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)).PosDef) :=
  rfl

@[grind =]
theorem isAlphaQuadraticallyStabilizable_iff {n m : ℕ} {α : ℝ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    IsAlphaQuadraticallyStabilizable α S ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        P.PosDef ∧
          ∀ ab ∈ S, ((α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)).PosDef :=
  Iff.rfl

/-- A set $\mathcal{S}$ of matrix pairs is quadratically stabilizable when it is
$1$-quadratically stabilizable. -/
def IsQuadraticallyStabilizable {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  IsAlphaQuadraticallyStabilizable 1 S

theorem isQuadraticallyStabilizable_def {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    IsQuadraticallyStabilizable S = IsAlphaQuadraticallyStabilizable 1 S :=
  rfl

@[simp, grind =]
theorem isQuadraticallyStabilizable_iff {n m : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    IsQuadraticallyStabilizable S ↔ IsAlphaQuadraticallyStabilizable 1 S :=
  Iff.rfl

/-- The empty uncertainty set is $\alpha$-quadratically stabilizable for every $\alpha \in
\mathbb{R}$. -/
@[simp]
theorem isAlphaQuadraticallyStabilizable_empty {n m : ℕ} (α : ℝ) :
    IsAlphaQuadraticallyStabilizable α
      (∅ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :=
  ⟨1, 0, Matrix.PosDef.one, fun _ hab ↦ False.elim hab⟩

/-- $\alpha$-quadratic stabilizability is anti-monotone with respect to set inclusion. -/
theorem IsAlphaQuadraticallyStabilizable.of_subset {n m : ℕ} {α : ℝ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : IsAlphaQuadraticallyStabilizable α S₂) :
    IsAlphaQuadraticallyStabilizable α S₁ := by
  obtain ⟨P, K, hP, hLyap⟩ := h
  exact ⟨P, K, hP, fun ab hab ↦ hLyap ab (hsub hab)⟩

/-- $\alpha$-quadratic stabilizability is monotone in the decay rate bound $\alpha \ge 0$. -/
theorem IsAlphaQuadraticallyStabilizable.mono_alpha {n m : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : IsAlphaQuadraticallyStabilizable α₁ S) :
    IsAlphaQuadraticallyStabilizable α₂ S := by
  obtain ⟨P, K, hP, hLyap⟩ := h
  refine ⟨P, K, hP, fun ab hab ↦ ?_⟩
  have hdiff_nonneg : 0 ≤ α₂ ^ 2 - α₁ ^ 2 := by nlinarith
  have hpsd : (((α₂ ^ 2 - α₁ ^ 2) • P)).PosSemidef := hP.posSemidef.smul hdiff_nonneg
  have heq :
      (α₂ ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K) =
        ((α₁ ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)) +
          (α₂ ^ 2 - α₁ ^ 2) • P := by
    rw [sub_smul]
    abel
  rw [heq]
  exact (hLyap ab hab).add_posSemidef hpsd

/-- For $\alpha > 0$, every $\alpha$-quadratically stabilizable set $\mathcal{S}$ is contained in
$\Sigma_{\mathrm{stab}}(\alpha)$. -/
theorem IsAlphaQuadraticallyStabilizable.subset_alphaStabilizableSet {n m : ℕ} {α : ℝ}
    (hα : 0 < α) {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : IsAlphaQuadraticallyStabilizable α S) :
    S ⊆ alphaStabilizableSet n m α := by
  obtain ⟨P, K, hP, hLyap⟩ := h
  intro ⟨A, B⟩ hab
  exact (mem_alphaStabilizableSet_iff_exists_posDef_lyapunov hα).mpr ⟨P, K, hP, hLyap (A, B) hab⟩

/-- For $\alpha > 0$, a singleton $\{(A, B)\}$ is $\alpha$-quadratically stabilizable if and only
if $(A, B) \in \Sigma_{\mathrm{stab}}(\alpha)$. -/
@[simp]
theorem isAlphaQuadraticallyStabilizable_singleton_iff {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    IsAlphaQuadraticallyStabilizable α {(A, B)} ↔ (A, B) ∈ alphaStabilizableSet n m α := by
  refine ⟨fun h ↦ h.subset_alphaStabilizableSet hα (Set.mem_singleton _), fun hab ↦ ?_⟩
  obtain ⟨P, K, hP, hLyap⟩ := (mem_alphaStabilizableSet_iff_exists_posDef_lyapunov hα).mp hab
  refine ⟨P, K, hP, ?_⟩
  rintro _ ⟨rfl, rfl⟩
  exact hLyap

end QuadraticStabilizable

/-! ### 4. Compact Sets and Uniform Nonstrict Loewner Normalization -/

section CompactQuadraticStabilization

open scoped MatrixOrder

/-- For $\alpha \in (0, 1]$ and any compact set $\mathcal{S}$ of matrix pairs, $\mathcal{S}$ is
$\alpha$-quadratically stabilizable if and only if there exist $P \ge I$ and
$K \in \mathbb{R}^{m \times n}$ such that $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ in the
Loewner order for every $(A, B) \in \mathcal{S}$. -/
theorem isAlphaQuadraticallyStabilizable_iff_exists_ge_one {n m : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1)
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} (hcomp : IsCompact S) :
    IsAlphaQuadraticallyStabilizable α S ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P ∧
          ∀ ab ∈ S,
            (1 : Matrix (Fin n) (Fin n) ℝ) ≤
              (α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K) := by
  refine ⟨fun hQS ↦ ?_, fun ⟨P, K, hP, hLyap⟩ ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨ab₀, hab₀⟩
    · exact ⟨1, 0, le_rfl, fun _ hab ↦ False.elim hab⟩
    · obtain ⟨P₀, K, hP₀, hLyap₀⟩ := hQS
      let _ : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
      let Q : S → Matrix (Fin n) (Fin n) ℝ := fun x ↦
        (α ^ 2) • P₀ - (x.1.1 + x.1.2 * K)ᵀ * P₀ * (x.1.1 + x.1.2 * K)
      have hQ_cont : Continuous Q := by
        dsimp [Q]
        fun_prop
      obtain ⟨γ, _, hγ_pos, _, hγ_bds⟩ :=
        TauCeti.exists_uniform_quadratic_bounds Q hQ_cont fun x ↦ hLyap₀ x.1 x.2
      have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
      let P : Matrix (Fin n) (Fin n) ℝ := γ⁻¹ • P₀
      have hP_pos : P.PosDef := hP₀.smul hγ_inv_pos
      have hLyap : ∀ ab ∈ S,
          (1 : Matrix (Fin n) (Fin n) ℝ) ≤
            (α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K) := by
        intro ab hab
        rw [Matrix.le_iff]
        have hscale :
            (α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K) =
              γ⁻¹ • Q ⟨ab, hab⟩ := by
          dsimp [P, Q]
          rw [smul_sub, smul_comm, Matrix.mul_smul, Matrix.smul_mul]
        rw [hscale]
        have hQ_herm : (Q ⟨ab, hab⟩).IsHermitian := (hLyap₀ ab hab).isHermitian
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hγ_inv_pos.le) hQ_herm).sub
            Matrix.isHermitian_one) fun v ↦ ?_
        let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
        have hnorm_sq : ‖ξ‖ ^ 2 = v ⬝ᵥ v := by
          simpa [ξ, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq ξ
        have hlo : γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q ⟨ab, hab⟩ *ᵥ v) := by
          simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hγ_bds ⟨ab, hab⟩ ξ).1
        have hmul := mul_le_mul_of_nonneg_left hlo hγ_inv_pos.le
        rw [inv_mul_cancel_left₀ hγ_pos.ne'] at hmul
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith
      have h1_le_sqP : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (α ^ 2) • P := by
        refine (hLyap ab₀ hab₀).trans ?_
        rw [Matrix.le_iff, sub_sub_cancel]
        have hconj :
            (ab₀.1 + ab₀.2 * K)ᵀ * P * (ab₀.1 + ab₀.2 * K) =
              (ab₀.1 + ab₀.2 * K)ᴴ * P * (ab₀.1 + ab₀.2 * K) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [hconj]
        exact hP_pos.posSemidef.conjTranspose_mul_mul_same (ab₀.1 + ab₀.2 * K)
      have hsqP_le_P : (α ^ 2) • P ≤ P := by
        rw [Matrix.le_iff]
        have hsub : P - (α ^ 2) • P = (1 - α ^ 2) • P := by rw [sub_smul, one_smul]
        rw [hsub]
        exact hP_pos.posSemidef.smul (by nlinarith [hα.1, hα.2])
      exact ⟨P, K, h1_le_sqP.trans hsqP_le_P, hLyap⟩
  · refine ⟨P, K, Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one
      (Matrix.le_iff.mp hP), fun ab hab ↦ ?_⟩
    exact Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one
      (Matrix.le_iff.mp (hLyap ab hab))

/-- Unit-disk specialization ($\alpha = 1$) of the compact Loewner normalization for quadratic
stabilizability. -/
theorem isQuadraticallyStabilizable_iff_exists_ge_one {n m : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} (hcomp : IsCompact S) :
    IsQuadraticallyStabilizable S ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
        (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P ∧
          ∀ ab ∈ S,
            (1 : Matrix (Fin n) (Fin n) ℝ) ≤
              P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K) := by
  rw [isQuadraticallyStabilizable_iff,
    isAlphaQuadraticallyStabilizable_iff_exists_ge_one ⟨zero_lt_one, le_rfl⟩ hcomp]
  simp only [one_pow, one_smul]

end CompactQuadraticStabilization

/-! ### 5. Smallest Singular Value of Shifted Nilpotent Matrices -/

section SmallestSingularValue

/-- The smallest singular value $\sigma_{\min}(N) = \sigma_{n - 1}(N)$ of a real $n \times n$
matrix $N$ (with $n > 0$), defined via the nonincreasing singular-value sequence
`LinearMap.singularValues` of `Matrix.toEuclideanLin N`. -/
noncomputable def smallestSingularValue {n : ℕ} (hn : 0 < n) (N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.toEuclideanLin N).singularValues (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)

theorem smallestSingularValue_def {n : ℕ} (hn : 0 < n) (N : Matrix (Fin n) (Fin n) ℝ) :
    smallestSingularValue hn N =
      (Matrix.toEuclideanLin N).singularValues (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) :=
  rfl

/-- The smallest singular value of any real $n \times n$ matrix ($n > 0$) is nonnegative. -/
theorem smallestSingularValue_nonneg {n : ℕ} (hn : 0 < n) (N : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ smallestSingularValue hn N :=
  (Matrix.toEuclideanLin N).singularValues_nonneg _

/-- Every singular value $\sigma_i(N)$ for $i \in \{0, \dots, n - 1\}$ is bounded below by
`smallestSingularValue hn N`. -/
theorem smallestSingularValue_le_singularValues {n : ℕ} (hn : 0 < n)
    (N : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    smallestSingularValue hn N ≤ (Matrix.toEuclideanLin N).singularValues i := by
  rw [smallestSingularValue_def]
  exact (Matrix.toEuclideanLin N).singularValues_antitone (by simp; omega)

/-- For $n > 0$, $\alpha > 0$, and any nonzero nilpotent real $n \times n$ matrix $M$, the smallest
singular value of $\alpha I - M$ is strictly less than $\alpha$. -/
theorem smallestSingularValue_sub_lt_of_isNilpotent {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM_ne : M ≠ 0) (hM_nil : IsNilpotent M) :
    smallestSingularValue hn (α • 1 - M) < α := by
  let N : Matrix (Fin n) (Fin n) ℝ := α • 1 - M
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin N
  by_contra! hge
  have hσ_ge : ∀ i : Fin n, α ≤ T.singularValues i :=
    fun i ↦ hge.trans (smallestSingularValue_le_singularValues hn N i)
  have hchar : M.charpoly = Polynomial.X ^ n := by
    have hsub := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM_nil).eq_zero
    rw [Fintype.card_fin] at hsub
    exact sub_eq_zero.mp hsub
  have hdetN : N.det = α ^ n := by
    have heval := Matrix.eval_charpoly M α
    rw [hchar, Polynomial.eval_pow, Polynomial.eval_X, Matrix.scalar_apply] at heval
    have hdiag : (Matrix.diagonal fun _ : Fin n ↦ α) = α • 1 := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag] at heval
    exact heval.symm
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have htoMat : LinearMap.toMatrix b.toBasis b.toBasis T = N := by
    change LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toLin b.toBasis b.toBasis N) = N
    exact LinearMap.toMatrix_toLin b.toBasis b.toBasis N
  have hdetT : T.det = α ^ n := by
    rw [← LinearMap.det_toMatrix b.toBasis T, htoMat, hdetN]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin
  have hprod : (∏ i : Fin n, T.singularValues i) = α ^ n := by
    have hnd := T.normDet_eq_prod_singularValues
    rw [T.normDet_eq_abs_det, hdetT, abs_of_pos (pow_pos hα n), hfinrank,
      ← Fin.prod_univ_eq_prod_range] at hnd
    exact hnd.symm
  have hσ_eq : ∀ i : Fin n, T.singularValues i = α := by
    intro i₀
    by_contra hne
    have hlt_i₀ : α < T.singularValues i₀ := lt_of_le_of_ne (hσ_ge i₀) (Ne.symm hne)
    have hprod_lt : (∏ _i : Fin n, α) < ∏ i : Fin n, T.singularValues i :=
      Finset.prod_lt_prod₀ (fun _ _ ↦ hα) (fun i _ ↦ hσ_ge i)
        ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod] at hprod_lt
    exact lt_irrefl _ hprod_lt
  have htr_sum : (∑ i : Fin n, ∑ j : Fin n, (N i j) ^ 2) = (n : ℝ) * α ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    have hfn_mat : ‖N‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (N i j) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    open scoped Matrix.Norms.Frobenius in
    have hfn_T : ‖N‖ ^ 2 = (n : ℝ) * α ^ 2 := by
      rw [← htoMat, T.frobenius_norm_toMatrix b b, T.sq_frobenius_apply_eq_sum_sq_singularValues]
      have hsum_eq :
          (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), T.singularValues i ^ 2) =
            ∑ i : Fin n, T.singularValues i ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2),
          Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2), hfinrank]
      rw [hsum_eq]
      simp [hσ_eq]
    linarith
  have htrM : M.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hM_nil).eq_zero
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, (N i j) ^ 2) =
        (n : ℝ) * α ^ 2 - 2 * α * M.trace + ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, (N i j) ^ 2) =
          α ^ 2 - 2 * α * M i i + ∑ j : Fin n, (M i j) ^ 2 := fun i ↦ by
      have hsplit : ∀ j : Fin n,
          (N i j) ^ 2 =
            ((if i = j then α else 0) ^ 2 - 2 * (if i = j then α else 0) * M i j) +
              (M i j) ^ 2 := fun j ↦ by
        have hNij : N i j = (if i = j then α else 0) - M i j := by
          simp [N, Matrix.one_apply]
        rw [hNij]
        ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin n, (if i = j then α else (0 : ℝ)) ^ 2) = α ^ 2 := by simp
      have h2 : (∑ j : Fin n, 2 * (if i = j then α else (0 : ℝ)) * M i j) = 2 * α * M i i := by
        simp [ite_mul]
      rw [h1, h2]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc : (∑ _i : Fin n, α ^ 2) = (n : ℝ) * α ^ 2 := by simp
    have hd : (∑ i : Fin n, 2 * α * M i i) = 2 * α * M.trace := by
      rw [Matrix.trace, ← Finset.mul_sum]
      rfl
    rw [hc, hd]
  rw [htrM, mul_zero, sub_zero, htr_sum] at hexpand
  have hM_sq_zero : (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) = 0 := by linarith
  apply hM_ne
  ext i j
  have hi_zero : (∑ k : Fin n, (M i k) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hM_sq_zero i (Finset.mem_univ i)
  have hij_zero : (M i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi_zero j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij_zero

end SmallestSingularValue

/-! ### 6. Radius of $\alpha$-Quadratic Stabilizability and Its Properties -/

section QuadStabRadius

/-- The radius of $\alpha$-quadratic stabilizability $\rho_\alpha(A_0, B_0)$ of a matrix pair
$(A_0, B_0) \in \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$: if $(A_0, B_0)$ is
$\alpha$-disk stabilizable, the supremum of radii $r \ge 0$ whose spectral-norm ball
$\mathcal{B}_r(A_0, B_0)$ is $\alpha$-quadratically stabilizable, and $0$ otherwise. -/
noncomputable def quadStabRadius {n m : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  let _ := Classical.propDecidable (Matrix.IsDiskStabilizable α A₀ B₀)
  if Matrix.IsDiskStabilizable α A₀ B₀ then
    sSup {r : ℝ | 0 ≤ r ∧ IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)}
  else 0

theorem quadStabRadius_def {n m : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    let _ := Classical.propDecidable (Matrix.IsDiskStabilizable α A₀ B₀)
    quadStabRadius α A₀ B₀ =
      if Matrix.IsDiskStabilizable α A₀ B₀ then
        sSup {r : ℝ | 0 ≤ r ∧ IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)}
      else 0 :=
  rfl

/-- If $(A_0, B_0)$ is $\alpha$-disk stabilizable, then $\rho_\alpha(A_0, B_0)$ equals the
supremum of nonnegative $\alpha$-quadratically stabilizable ball radii around $(A_0, B_0)$. -/
theorem quadStabRadius_of_isDiskStabilizable {n m : ℕ} {α : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (h : Matrix.IsDiskStabilizable α A₀ B₀) :
    quadStabRadius α A₀ B₀ =
      sSup {r : ℝ | 0 ≤ r ∧ IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)} := by
  classical
  simp only [quadStabRadius, h, ↓reduceIte]

/-- If $(A_0, B_0)$ is not $\alpha$-disk stabilizable, then $\rho_\alpha(A_0, B_0) = 0$. -/
theorem quadStabRadius_of_not_isDiskStabilizable {n m : ℕ} {α : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (h : ¬ Matrix.IsDiskStabilizable α A₀ B₀) :
    quadStabRadius α A₀ B₀ = 0 := by
  classical
  simp only [quadStabRadius, h, ↓reduceIte]

private lemma forall_mem_spectrum_norm_lt_of_posDef_lyapunov {n : ℕ} {α : ℝ} (hα : 0 < α)
    {M P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ((α ^ 2) • P - Mᵀ * P * M).PosDef) :
    ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ < α := by
  have hdisk : Matrix.IsDiskStabilizable α M (0 : Matrix (Fin n) (Fin 0) ℝ) :=
    (Matrix.isDiskStabilizable_iff_exists_posDef_lyapunov hα).mpr ⟨P, 0, hP, by simpa using hQ⟩
  obtain ⟨K, hspec⟩ := Matrix.isDiskStabilizable_iff.mp hdisk
  simpa using hspec

/-- For $n > 0$ and $\alpha > 0$, if a spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ with $r \ge 0$
is $\alpha$-quadratically stabilizable, then $r \le \alpha$. -/
theorem le_alpha_of_isAlphaQuadraticallyStabilizable_matrixPairBall {n m : ℕ} (hn : 0 < n)
    {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hQS : IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)) :
    r ≤ α := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  by_contra! hgt
  obtain ⟨P, K, hP, hLyap⟩ := hQS
  let M : Matrix (Fin n) (Fin n) ℝ := A₀ + B₀ * K
  let Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nontrivial (Fin n → ℂ) := Function.nontrivial
  obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Mℂ)
  have hμ_mem : μ ∈ spectrum ℂ Mℂ := by
    rwa [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  let β : ℝ := if 0 ≤ μ.re then r else -r
  have habs_β : |β| = r := by
    dsimp [β]
    split_ifs <;> simp [abs_of_nonneg hr]
  have hmem_ball : (A₀ + β • (1 : Matrix (Fin n) (Fin n) ℝ), B₀) ∈ matrixPairBall r A₀ B₀ := by
    rw [mem_matrixPairBall_iff]
    have hsubA : A₀ - (A₀ + β • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (-β) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    rw [hsubA, sub_self]
    have hnorm_smul : ‖(-β) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ r := by
      calc
        ‖(-β) • (1 : Matrix (Fin n) (Fin n) ℝ)‖
          ≤ ‖-β‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_smul_le (-β) 1
        _ = r * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [Real.norm_eq_abs, abs_neg, habs_β]
        _ ≤ r * 1 := by gcongr; exact Matrix.l2_opNorm_one_le
        _ = r := mul_one r
    have hsq := l2_opNorm_fromCols_sq_le
      ((-β) • (1 : Matrix (Fin n) (Fin n) ℝ)) (0 : Matrix (Fin n) (Fin m) ℝ)
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hnorm_smul
  have hQ_β : ((α ^ 2) • P - (M + β • 1)ᵀ * P * (M + β • 1)).PosDef := by
    have hcl : A₀ + β • 1 + B₀ * K = M + β • 1 := by
      dsimp [M]
      abel
    simpa [hcl] using hLyap (A₀ + β • 1, B₀) hmem_ball
  have hspec := forall_mem_spectrum_norm_lt_of_posDef_lyapunov hα hP hQ_β
  have heig_shift : ((M + β • 1).map (algebraMap ℝ ℂ)) *ᵥ v = (μ + (β : ℂ)) • v := by
    have hmap : (M + β • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ) =
        Mℂ + (β : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Mℂ, hij]
    rw [hmap, Matrix.add_mulVec, hMv, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  have hlt : ‖μ + (β : ℂ)‖ < α :=
    hspec (μ + (β : ℂ)) (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig_shift⟩)
  have hre_ge : r ≤ |(μ + (β : ℂ)).re| := by
    simp only [Complex.add_re, Complex.ofReal_re]
    dsimp [β]
    split_ifs with hre
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have hge_norm : r ≤ ‖μ + (β : ℂ)‖ := hre_ge.trans (Complex.abs_re_le_norm _)
  linarith

/-- For $n > 0$ and $\alpha > 0$, the set of radii $r \ge 0$ for which $\mathcal{B}_r(A_0, B_0)$ is
$\alpha$-quadratically stabilizable is bounded above (by $\alpha$). -/
theorem bddAbove_quadStabRadius_set {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    BddAbove {r : ℝ | 0 ≤ r ∧ IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)} :=
  ⟨α, fun _ hr ↦ le_alpha_of_isAlphaQuadraticallyStabilizable_matrixPairBall hn hα hr.1 hr.2⟩

/-- Every spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ with $0 \le r < \rho_\alpha(A_0, B_0)$ is
$\alpha$-quadratically stabilizable. -/
theorem isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius {n m : ℕ} {α r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hr : 0 ≤ r) (hlt : r < quadStabRadius α A₀ B₀) :
    IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀) := by
  let S_r : Set ℝ :=
    {r' : ℝ | 0 ≤ r' ∧ IsAlphaQuadraticallyStabilizable α (matrixPairBall r' A₀ B₀)}
  have hpos : 0 < quadStabRadius α A₀ B₀ := hr.trans_lt hlt
  by_cases hdisk : Matrix.IsDiskStabilizable α A₀ B₀
  · rw [quadStabRadius_of_isDiskStabilizable hdisk] at hlt hpos
    change r < sSup S_r at hlt
    change 0 < sSup S_r at hpos
    have hbdd : BddAbove S_r := by
      by_contra hnbdd
      rw [Real.sSup_of_not_bddAbove hnbdd] at hpos
      exact lt_irrefl 0 hpos
    have hne : S_r.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨r', hr'_mem, hr_lt⟩ := (lt_csSup_iff hbdd hne).mp hlt
    exact hr'_mem.2.of_subset (matrixPairBall_mono hr_lt.le)
  · rw [quadStabRadius_of_not_isDiskStabilizable hdisk] at hpos
    exact False.elim (lt_irrefl 0 hpos)

/-- For $n > 0$ and $\alpha > 0$, if $r \ge 0$ and $\mathcal{B}_r(A_0, B_0)$ is
$\alpha$-quadratically stabilizable, then $r \le \rho_\alpha(A_0, B_0)$. -/
theorem le_quadStabRadius_of_isAlphaQuadraticallyStabilizable {n m : ℕ} (hn : 0 < n) {α r : ℝ}
    (hα : 0 < α) {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hr : 0 ≤ r) (hQS : IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀)) :
    r ≤ quadStabRadius α A₀ B₀ := by
  have hdisk : Matrix.IsDiskStabilizable α A₀ B₀ :=
    mem_alphaStabilizableSet_iff.mp
      (hQS.subset_alphaStabilizableSet hα (self_mem_matrixPairBall hr))
  rw [quadStabRadius_of_isDiskStabilizable hdisk]
  exact le_csSup (bddAbove_quadStabRadius_set hn hα A₀ B₀) ⟨hr, hQS⟩

/-- The radius of $\alpha$-quadratic stabilizability $\rho_\alpha(A_0, B_0)$ is always
nonnegative. -/
theorem quadStabRadius_nonneg {n m : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ quadStabRadius α A₀ B₀ := by
  by_cases hdisk : Matrix.IsDiskStabilizable α A₀ B₀
  · rw [quadStabRadius_of_isDiskStabilizable hdisk]
    exact Real.sSup_nonneg fun _ hr ↦ hr.1
  · rw [quadStabRadius_of_not_isDiskStabilizable hdisk]

/-- For $n > 0$ and $\alpha > 0$, the radius of $\alpha$-quadratic stabilizability satisfies
$\rho_\alpha(A_0, B_0) \le \alpha$. -/
theorem quadStabRadius_le_alpha {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    quadStabRadius α A₀ B₀ ≤ α := by
  by_cases hdisk : Matrix.IsDiskStabilizable α A₀ B₀
  · rw [quadStabRadius_of_isDiskStabilizable hdisk]
    exact Real.sSup_le
      (fun _ hr ↦ le_alpha_of_isAlphaQuadraticallyStabilizable_matrixPairBall hn hα hr.1 hr.2)
      hα.le
  · rw [quadStabRadius_of_not_isDiskStabilizable hdisk]
    exact hα.le

/-- For $n > 0$ and $\alpha > 0$, the radius of $\alpha$-quadratic stabilizability lies in the
closed interval $[0, \alpha]$. -/
theorem quadStabRadius_mem_Icc {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    quadStabRadius α A₀ B₀ ∈ Set.Icc 0 α :=
  ⟨quadStabRadius_nonneg α A₀ B₀, quadStabRadius_le_alpha hn hα A₀ B₀⟩

private lemma isAlphaQuadraticallyStabilizable_matrixPairBall_zero_left {n m : ℕ} {α r : ℝ}
    (hr₀ : 0 ≤ r) (hrα : r < α) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    IsAlphaQuadraticallyStabilizable α (matrixPairBall r 0 B₀) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨1, 0, Matrix.PosDef.one, fun ab hab ↦ ?_⟩
  have hA_le : ‖ab.1‖ ≤ r := by
    simpa using norm_fst_sub_le_of_mem_matrixPairBall hab
  let Q : Matrix (Fin n) (Fin n) ℝ := (α ^ 2) • 1 - ab.1ᵀ * ab.1
  suffices hQ : Q.PosDef by
    simpa [Q, Matrix.mul_zero, add_zero, Matrix.mul_one] using hQ
  have hsymm : Q.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    dsimp [Q]
    exact (Matrix.isSymm_one.smul (α ^ 2)).sub (Matrix.isSymm_transpose_mul_self ab.1)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hnorm_sq : ‖ξ‖ ^ 2 = x ⬝ᵥ x := by
    simpa [ξ, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq ξ
  let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (ab.1 *ᵥ x)
  have hy_le : ‖y‖ ≤ r * ‖ξ‖ :=
    (Matrix.l2_opNorm_mulVec ab.1 ξ).trans (mul_le_mul_of_nonneg_right hA_le (norm_nonneg ξ))
  have hy_sq : (ab.1 *ᵥ x) ⬝ᵥ (ab.1 *ᵥ x) ≤ r ^ 2 * ‖ξ‖ ^ 2 := by
    have hys : ‖y‖ ^ 2 = (ab.1 *ᵥ x) ⬝ᵥ (ab.1 *ᵥ x) := by
      simpa [y, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq y
    rw [← hys]
    calc
      ‖y‖ ^ 2 ≤ (r * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_le 2
      _ = r ^ 2 * ‖ξ‖ ^ 2 := mul_pow r ‖ξ‖ 2
  have hquad : star x ⬝ᵥ (Q *ᵥ x) = α ^ 2 * ‖ξ‖ ^ 2 - (ab.1 *ᵥ x) ⬝ᵥ (ab.1 *ᵥ x) := by
    dsimp [Q]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← hnorm_sq,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  have hstrict : r ^ 2 * ‖ξ‖ ^ 2 < α ^ 2 * ‖ξ‖ ^ 2 := by
    have hr_sq_lt : r ^ 2 < α ^ 2 := (sq_lt_sq₀ hr₀ (hr₀.trans_lt hrα).le).mpr hrα
    exact mul_lt_mul_of_pos_right hr_sq_lt (sq_pos_of_pos hξ_pos)
  linarith

/-- For $n > 0$ and $\alpha > 0$, the zero-state-matrix pair $(0, B_0)$ attains the maximal
$\alpha$-quadratic stabilizability radius $\rho_\alpha(0, B_0) = \alpha$. -/
@[simp]
theorem quadStabRadius_zero_left {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    quadStabRadius α 0 B₀ = α := by
  refine le_antisymm (quadStabRadius_le_alpha hn hα 0 B₀) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  rcases lt_or_ge r 0 with hr_neg | hr₀
  · exact hr_neg.trans_le (quadStabRadius_nonneg α 0 B₀)
  · let r' : ℝ := (r + α) / 2
    have hr'_nonneg : 0 ≤ r' := by dsimp [r']; linarith
    have hr'_lt : r' < α := by dsimp [r']; linarith
    have hQS := isAlphaQuadraticallyStabilizable_matrixPairBall_zero_left hr'_nonneg hr'_lt B₀
    have hle := le_quadStabRadius_of_isAlphaQuadraticallyStabilizable hn hα hr'_nonneg hQS
    dsimp [r'] at hle
    linarith

private lemma exists_normalized_lyapunov_with_unit_eigenvector {n : ℕ} (hn : 0 < n)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) :
    ∃ (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)),
      0 < c ∧ P = c • P₀ ∧ P.PosDef ∧ ‖u‖ = 1 ∧ P *ᵥ u.ofLp = u.ofLp ∧
        ∀ z : EuclideanSpace ℝ (Fin n), z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) ≤ ‖z‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin P₀
  have hSymm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP₀.isHermitian
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hSymm.eigenvectorBasis hfin
  let i₀ : Fin n := ⟨0, hn⟩
  let μ₀ : ℝ := hSymm.eigenvalues hfin i₀
  let u : EuclideanSpace ℝ (Fin n) := e i₀
  have hu_norm : ‖u‖ = 1 := e.norm_eq_one i₀
  have hTu : T u = μ₀ • u := hSymm.apply_eigenvectorBasis hfin i₀
  have hPu : P₀ *ᵥ u.ofLp = μ₀ • u.ofLp := by
    ext j
    exact congrFun (congrArg WithLp.ofLp hTu) j
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by
      rw [norm_eq_zero]
      ext j
      exact congrFun h0 j
    linarith
  have hμ₀_pos : 0 < μ₀ := by
    have hpos : 0 < star u.ofLp ⬝ᵥ (P₀ *ᵥ u.ofLp) := hP₀.dotProduct_mulVec_pos hu_ne
    have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hsq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq u
      rw [← hsq, hu_norm, one_pow]
    rw [star_trivial, hPu, dotProduct_smul, smul_eq_mul, hdot, mul_one] at hpos
    exact hpos
  have hc_pos : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀_pos
  let P : Matrix (Fin n) (Fin n) ℝ := μ₀⁻¹ • P₀
  refine ⟨μ₀⁻¹, P, u, hc_pos, rfl, hP₀.smul hc_pos, hu_norm, ?_, fun z ↦ ?_⟩
  · dsimp [P]
    rw [Matrix.smul_mulVec, hPu, smul_smul, inv_mul_cancel₀ hμ₀_pos.ne', one_smul]
  · have hμ_le : ∀ i ∈ (Set.univ : Set (Fin n)), hSymm.eigenvalues hfin i ≤ μ₀ :=
      fun i _ ↦ hSymm.eigenvalues_antitone hfin (Nat.zero_le i.1)
    have hz_mem : z ∈ e.spanIndices Set.univ := by
      rw [OrthonormalBasis.spanIndices_eq_span, Set.image_univ, ← OrthonormalBasis.coe_toBasis,
        e.toBasis.span_eq]
      exact Submodule.mem_top
    have hre := LinearMap.re_inner_le_of_eigenbasis T e
      (fun i ↦ hSymm.apply_eigenvectorBasis hfin i) hμ_le hz_mem
    have hinner : inner ℝ (T z) z = z.ofLp ⬝ᵥ (P₀ *ᵥ z.ofLp) := by
      have heq := EuclideanSpace.inner_eq_star_dotProduct (T z) z
      simpa [T] using heq
    simp only [RCLike.re_to_real, hinner] at hre
    have hmul := mul_le_mul_of_nonneg_left hre hc_pos.le
    rw [inv_mul_cancel_left₀ hμ₀_pos.ne'] at hmul
    dsimp [P]
    rwa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma rankOne_pair_perturbation_lyapunov_lt {n m : ℕ} {α r : ℝ} (hr : 0 ≤ r)
    {A₀ P : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hLyap : ∀ ab ∈ matrixPairBall r A₀ B₀,
      ((α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)).PosDef)
    {v x : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    let kx : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (K *ᵥ x.ofLp)
    let w : ℝ := √(1 + ‖kx‖ ^ 2)
    let y : Fin n → ℝ := (A₀ + B₀ * K) *ᵥ x.ofLp + (r * w) • v.ofLp
    y ⬝ᵥ (P *ᵥ y) < α ^ 2 * (x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)) := by
  open scoped Matrix.Norms.L2Operator in
  intro kx w y
  have hw_sq : w ^ 2 = 1 + ‖kx‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  let ΔA : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (r / w) * v.ofLp i * x.ofLp j
  let ΔB : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i k ↦ (r / w) * v.ofLp i * kx.ofLp k
  have hmem : (A₀ + ΔA, B₀ + ΔB) ∈ matrixPairBall r A₀ B₀ := by
    rw [mem_matrixPairBall_iff]
    have hsubA : A₀ - (A₀ + ΔA) = -ΔA := by abel
    have hsubB : B₀ - (B₀ + ΔB) = -ΔB := by abel
    rw [hsubA, hsubB, Matrix.l2_opNorm_def (Matrix.fromCols (-ΔA) (-ΔB))]
    refine ContinuousLinearMap.opNorm_le_bound _ hr fun z ↦ ?_
    let ξ : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 (Sum.elim x.ofLp kx.ofLp)
    have hξ_norm : ‖ξ‖ = w := by
      have hsq : ‖ξ‖ ^ 2 = w ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq ξ, Fintype.sum_sum_type, hw_sq]
        simp only [ξ, Sum.elim_inl, Sum.elim_inr, ← EuclideanSpace.norm_sq_eq, hx, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg ξ) hw_pos.le).mp hsq
    let z₁ : Fin n → ℝ := z.ofLp ∘ Sum.inl
    let z₂ : Fin m → ℝ := z.ofLp ∘ Sum.inr
    have hz_eq : z.ofLp = Sum.elim z₁ z₂ := by ext (i | k) <;> rfl
    have happly :
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.fromCols (-ΔA) (-ΔB))) z =
          (-(r / w) * inner ℝ ξ z) • v := by
      have hinn : inner ℝ ξ z = x.ofLp ⬝ᵥ z₁ + kx.ofLp ⬝ᵥ z₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fintype.sum_sum_type]
        simp only [ξ, z₁, z₂, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, dotProduct]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      ext i
      change ((Matrix.fromCols (-ΔA) (-ΔB)) *ᵥ z.ofLp) i =
        (-(r / w) * inner ℝ ξ z) * v.ofLp i
      rw [hinn, hz_eq, Matrix.fromCols_mulVec]
      simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, ΔA, ΔB,
        Matrix.of_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mul_assoc,
        ← Finset.mul_sum]
      ring
    rw [happly, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg hr hw_pos.le)]
    calc
      (r / w) * |inner ℝ ξ z| ≤ (r / w) * (‖ξ‖ * ‖z‖) := by
        gcongr
        exact abs_real_inner_le_norm ξ z
      _ = r * ‖z‖ := by
        rw [hξ_norm]
        field_simp [hw_pos.ne']
  have hcl_vec : (A₀ + ΔA + (B₀ + ΔB) * K) *ᵥ x.ofLp = y := by
    have hexp : A₀ + ΔA + (B₀ + ΔB) * K = (A₀ + B₀ * K) + ΔA + ΔB * K := by
      rw [Matrix.add_mul]
      abel
    have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have hsq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x
      rw [← hsq, hx, one_pow]
    have hkx_dot : kx.ofLp ⬝ᵥ kx.ofLp = ‖kx‖ ^ 2 := by
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq kx).symm
    have hΔAx : ΔA *ᵥ x.ofLp = (r / w) • v.ofLp := by
      ext i
      simp only [ΔA, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      change (r / w) * (v.ofLp i * (x.ofLp ⬝ᵥ x.ofLp)) = _
      rw [hx_dot, mul_one]
    have hΔBKx : (ΔB * K) *ᵥ x.ofLp = ((r / w) * ‖kx‖ ^ 2) • v.ofLp := by
      rw [← Matrix.mulVec_mulVec]
      change ΔB *ᵥ kx.ofLp = _
      ext i
      simp only [ΔB, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      change (r / w) * (v.ofLp i * (kx.ofLp ⬝ᵥ kx.ofLp)) = _
      rw [hkx_dot]
      ring
    rw [hexp, Matrix.add_mulVec, Matrix.add_mulVec, hΔAx, hΔBKx, add_assoc]
    congr 1
    rw [← add_smul]
    congr 1
    calc
      r / w + r / w * ‖kx‖ ^ 2 = (r / w) * (1 + ‖kx‖ ^ 2) := by ring
      _ = (r / w) * w ^ 2 := by rw [← hw_sq]
      _ = r * w := by field_simp [hw_pos.ne']
  have hx_ne : x.ofLp ≠ 0 := by
    intro h0
    have hnorm0 : ‖x‖ = 0 := by rw [norm_eq_zero]; ext j; exact congrFun h0 j
    linarith
  have hpos := (hLyap (A₀ + ΔA, B₀ + ΔB) hmem).dotProduct_mulVec_pos hx_ne
  let N : Matrix (Fin n) (Fin n) ℝ := A₀ + ΔA + (B₀ + ΔB) * K
  have hquad :
      star x.ofLp ⬝ᵥ (((α ^ 2) • P - Nᵀ * P * N) *ᵥ x.ofLp) =
        α ^ 2 * (x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)) - y ⬝ᵥ (P *ᵥ y) := by
    have hNx : N *ᵥ x.ofLp = y := hcl_vec
    have hconj : x.ofLp ⬝ᵥ ((Nᵀ * P * N) *ᵥ x.ofLp) = y ⬝ᵥ (P *ᵥ y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNx,
        Matrix.dotProduct_mulVec x.ofLp Nᵀ (P *ᵥ y), Matrix.vecMul_transpose, hNx]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hconj]
  change 0 < star x.ofLp ⬝ᵥ (((α ^ 2) • P - Nᵀ * P * N) *ᵥ x.ofLp) at hpos
  linarith

private lemma unit_lower_and_gain_bound_of_normalized_lyapunov {n m : ℕ} {α r : ℝ}
    (hr : r ∈ Set.Ioo 0 α) {A₀ P : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hP : P.PosDef) (hu_norm : ‖u‖ = 1) (hPu : P *ᵥ u.ofLp = u.ofLp)
    (hP_upper : ∀ z : EuclideanSpace ℝ (Fin n), z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) ≤ ‖z‖ ^ 2)
    (hLyap : ∀ ab ∈ matrixPairBall r A₀ B₀,
      ((α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)).PosDef) :
    (∀ z : EuclideanSpace ℝ (Fin n), (r ^ 2 / α ^ 2) * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 →
        ‖(WithLp.toLp 2 (K *ᵥ z.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ √(α ^ 2 / r ^ 2 - 1) := by
  have hr_pos : 0 < r := hr.1
  have hα : 0 < α := hr.1.trans hr.2
  have hunit : ∀ {z : EuclideanSpace ℝ (Fin n)}, ‖z‖ = 1 →
      r ^ 2 / α ^ 2 ≤ z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) ∧
        ‖(WithLp.toLp 2 (K *ᵥ z.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ √(α ^ 2 / r ^ 2 - 1) := by
    intro z hz
    let kz : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (K *ᵥ z.ofLp)
    let wz : ℝ := √(1 + ‖kz‖ ^ 2)
    have hwz_sq : wz ^ 2 = 1 + ‖kz‖ ^ 2 := Real.sq_sqrt (by positivity)
    let s : ℝ := if 0 ≤ u.ofLp ⬝ᵥ ((A₀ + B₀ * K) *ᵥ z.ofLp) then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    let u' : EuclideanSpace ℝ (Fin n) := s • u
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, hu_norm, one_mul]
    have hPu' : P *ᵥ u'.ofLp = u'.ofLp := by
      change P *ᵥ (s • u.ofLp) = s • u.ofLp
      rw [Matrix.mulVec_smul, hPu]
    have hu'_dot : u'.ofLp ⬝ᵥ u'.ofLp = 1 := by
      have hsq : ‖u'‖ ^ 2 = u'.ofLp ⬝ᵥ u'.ofLp := by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq u'
      rw [← hsq, hu'_norm, one_pow]
    have hu'_M_nonneg : 0 ≤ u'.ofLp ⬝ᵥ ((A₀ + B₀ * K) *ᵥ z.ofLp) := by
      change 0 ≤ (s • u.ofLp) ⬝ᵥ ((A₀ + B₀ * K) *ᵥ z.ofLp)
      rw [smul_dotProduct, smul_eq_mul]
      dsimp [s]
      split_ifs with h0 <;> linarith
    let yz : Fin n → ℝ := (A₀ + B₀ * K) *ᵥ z.ofLp + (r * wz) • u'.ofLp
    have hlt := rankOne_pair_perturbation_lyapunov_lt hr_pos.le hLyap hu'_norm hz
    change yz ⬝ᵥ (P *ᵥ yz) < α ^ 2 * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) at hlt
    have hcs := hP.star_dotProduct_mulVec_mul_le yz u'.ofLp
    simp only [star_trivial, hPu', hu'_dot, mul_one] at hcs
    have hyu'_ge : r * wz ≤ yz ⬝ᵥ u'.ofLp := by
      dsimp [yz]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hu'_dot, mul_one, dotProduct_comm]
      linarith
    have hsq_le : (r * wz) ^ 2 ≤ (yz ⬝ᵥ u'.ofLp) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hyu'_ge 2
    have hsq_lt : r ^ 2 * wz ^ 2 < α ^ 2 * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) := by
      calc
        r ^ 2 * wz ^ 2 = (r * wz) ^ 2 := (mul_pow r wz 2).symm
        _ ≤ (yz ⬝ᵥ u'.ofLp) ^ 2 := hsq_le
        _ = (yz ⬝ᵥ u'.ofLp) * (yz ⬝ᵥ u'.ofLp) := sq _
        _ ≤ yz ⬝ᵥ (P *ᵥ yz) := hcs
        _ < α ^ 2 * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) := hlt
    have hzP_le_one : z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) ≤ 1 := by
      simpa [hz] using hP_upper z
    constructor
    · have h1 : 1 ≤ wz ^ 2 := by rw [hwz_sq]; linarith [sq_nonneg ‖kz‖]
      rw [div_le_iff₀ (sq_pos_of_pos hα)]
      nlinarith
    · have hrw_lt_α : r ^ 2 * (1 + ‖kz‖ ^ 2) ≤ α ^ 2 := by
        rw [← hwz_sq]
        have htop : α ^ 2 * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) ≤ α ^ 2 := by
          nlinarith [sq_pos_of_pos hα]
        exact hsq_lt.le.trans htop
      have hkz_sq : ‖kz‖ ^ 2 ≤ α ^ 2 / r ^ 2 - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hr_pos)]
        linarith
      exact Real.le_sqrt_of_sq_le hkz_sq
  refine ⟨fun z ↦ ?_, fun z hz ↦ (hunit hz).2⟩
  rcases eq_or_ne z 0 with rfl | hz_ne
  · simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let z_u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
    have hzu_norm : ‖z_u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hlo := (hunit hzu_norm).1
    have hzu_P :
        z_u.ofLp ⬝ᵥ (P *ᵥ z_u.ofLp) = (‖z‖ ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) := by
      change (‖z‖⁻¹ • z.ofLp) ⬝ᵥ (P *ᵥ (‖z‖⁻¹ • z.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hzu_P] at hlo
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖z‖)
    have hcancel :
        (‖z‖ ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)) * ‖z‖ ^ 2 = z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) := by
      field_simp [(sq_pos_of_pos hz_pos).ne']
    rwa [hcancel] at hmul

private lemma norm_mulVec_unit_bound_of_lt_quadStabRadius {n m : ℕ} (hn : 0 < n) {α r : ℝ}
    (hr : r ∈ Set.Ioo 0 α) {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hQS : IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    open scoped Matrix.Norms.L2Operator in
    ‖(WithLp.toLp 2 (A₀ *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      (α ^ 2 / r - r) + ‖B₀‖ * √(α ^ 2 / r ^ 2 - 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hr_pos : 0 < r := hr.1
  have hr_lt_α : r < α := hr.2
  have hα : 0 < α := hr_pos.trans hr_lt_α
  obtain ⟨P₀, K, hP₀, hLyap₀⟩ := hQS
  obtain ⟨c, P, u, hc_pos, rfl, hP, hu_norm, hPu, hP_upper⟩ :=
    exists_normalized_lyapunov_with_unit_eigenvector hn hP₀
  have hLyap : ∀ ab ∈ matrixPairBall r A₀ B₀,
      ((α ^ 2) • (c • P₀) - (ab.1 + ab.2 * K)ᵀ * (c • P₀) * (ab.1 + ab.2 * K)).PosDef := by
    intro ab hab
    have hsc :
        (α ^ 2) • (c • P₀) - (ab.1 + ab.2 * K)ᵀ * (c • P₀) * (ab.1 + ab.2 * K) =
          c • ((α ^ 2) • P₀ - (ab.1 + ab.2 * K)ᵀ * P₀ * (ab.1 + ab.2 * K)) := by
      rw [smul_sub, smul_comm, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsc]
    exact (hLyap₀ ab hab).smul hc_pos
  obtain ⟨hP_lower, hK_bound⟩ :=
    unit_lower_and_gain_bound_of_normalized_lyapunov hr hP hu_norm hPu hP_upper hLyap
  let mx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((A₀ + B₀ * K) *ᵥ x.ofLp)
  have hmx_le : ‖mx‖ ≤ α ^ 2 / r - r := by
    rcases eq_or_ne mx 0 with hmx0 | hmx_ne
    · rw [hmx0, norm_zero, sub_nonneg, le_div_iff₀ hr_pos]
      nlinarith
    · have hmx_pos : 0 < ‖mx‖ := norm_pos_iff.mpr hmx_ne
      let v : EuclideanSpace ℝ (Fin n) := ‖mx‖⁻¹ • mx
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmx_pos.le),
          inv_mul_cancel₀ hmx_pos.ne']
      let kx : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (K *ᵥ x.ofLp)
      let w : ℝ := √(1 + ‖kx‖ ^ 2)
      have hw_ge_one : 1 ≤ w := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖kx‖])
      let y : Fin n → ℝ := (A₀ + B₀ * K) *ᵥ x.ofLp + (r * w) • v.ofLp
      have hlt := rankOne_pair_perturbation_lyapunov_lt hr_pos.le hLyap hv_norm hx
      change y ⬝ᵥ ((c • P₀) *ᵥ y) < α ^ 2 * (x.ofLp ⬝ᵥ ((c • P₀) *ᵥ x.ofLp)) at hlt
      let y_lp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
      have hy_eq : y_lp = (‖mx‖ + r * w) • v := by
        have hmx_v : mx = ‖mx‖ • v := by
          dsimp [v]
          rw [smul_smul, mul_inv_cancel₀ hmx_pos.ne', one_smul]
        ext i
        have hmx_i := congrFun (congrArg WithLp.ofLp hmx_v) i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hmx_i ⊢
        dsimp [y_lp, y, mx] at hmx_i ⊢
        rw [hmx_i]
        ring
      have hy_norm : ‖y_lp‖ = ‖mx‖ + r * w := by
        rw [hy_eq, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      have hlo_y := hP_lower y_lp
      have hxP_le_one : x.ofLp ⬝ᵥ ((c • P₀) *ᵥ x.ofLp) ≤ 1 := by
        simpa [hx] using hP_upper x
      have hineq : (r ^ 2 / α ^ 2) * (‖mx‖ + r * w) ^ 2 < α ^ 2 := by
        rw [← hy_norm]
        have htop : α ^ 2 * (x.ofLp ⬝ᵥ ((c • P₀) *ᵥ x.ofLp)) ≤ α ^ 2 := by
          nlinarith [sq_pos_of_pos hα]
        exact (hlo_y.trans_lt hlt).trans_le htop
      have hsq_lt : (‖mx‖ + r * w) ^ 2 < (α ^ 2 / r) ^ 2 := by
        have hmul :=
          mul_lt_mul_of_pos_left hineq (div_pos (sq_pos_of_pos hα) (sq_pos_of_pos hr_pos))
        have hleft :
            (α ^ 2 / r ^ 2) * ((r ^ 2 / α ^ 2) * (‖mx‖ + r * w) ^ 2) =
              (‖mx‖ + r * w) ^ 2 := by
          field_simp [hα.ne', hr_pos.ne']
        have hright : (α ^ 2 / r ^ 2) * α ^ 2 = (α ^ 2 / r) ^ 2 := by
          field_simp [hr_pos.ne']
        rwa [hleft, hright] at hmul
      have hsum_lt : ‖mx‖ + r * w < α ^ 2 / r :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
      have hr_le_rw : r ≤ r * w := le_mul_of_one_le_right hr_pos.le hw_ge_one
      linarith
  let kx : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (K *ᵥ x.ofLp)
  have hkx_le : ‖kx‖ ≤ √(α ^ 2 / r ^ 2 - 1) := hK_bound x hx
  let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A₀ *ᵥ x.ofLp)
  let bkx : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (B₀ *ᵥ kx.ofLp)
  have hax_eq : ax = mx - bkx := by
    ext i
    simp [ax, mx, bkx, kx, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hbkx_le : ‖bkx‖ ≤ ‖B₀‖ * √(α ^ 2 / r ^ 2 - 1) :=
    (Matrix.l2_opNorm_mulVec B₀ kx).trans (mul_le_mul_of_nonneg_left hkx_le (norm_nonneg B₀))
  calc
    ‖ax‖ = ‖mx - bkx‖ := by rw [hax_eq]
    _ ≤ ‖mx‖ + ‖bkx‖ := norm_sub_le mx bkx
    _ ≤ (α ^ 2 / r - r) + ‖B₀‖ * √(α ^ 2 / r ^ 2 - 1) := add_le_add hmx_le hbkx_le

/-- For $n > 0$ and $\alpha > 0$, the radius of $\alpha$-quadratic stabilizability satisfies
$\rho_\alpha(A_0, B_0) = \alpha$ if and only if $A_0 = 0$. -/
theorem quadStabRadius_eq_alpha_iff {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    quadStabRadius α A₀ B₀ = α ↔ A₀ = 0 := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨fun hrad ↦ ?_, fun hA₀ ↦ hA₀ ▸ quadStabRadius_zero_left hn hα B₀⟩
  suffices hunit : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → A₀ *ᵥ x.ofLp = 0 by
    ext i j
    let ej : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
    have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hcol := congrFun (hunit ej hej_norm) i
    simpa [ej, Matrix.mulVec_single] using hcol
  intro x hx
  let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A₀ *ᵥ x.ofLp)
  suffices hnorm0 : ‖ax‖ ≤ 0 by
    have hax0 : ax = 0 := norm_le_zero_iff.mp hnorm0
    ext i
    exact congrFun (congrArg WithLp.ofLp hax0) i
  let g : ℝ → ℝ := fun r ↦ (α ^ 2 / r - r) + ‖B₀‖ * √(α ^ 2 / r ^ 2 - 1)
  have hneBot : Filter.NeBot (nhdsWithin α (Set.Ioo 0 α)) := by
    have hmem : α ∈ closure (Set.Ioo 0 α) := by
      rw [closure_Ioo hα.ne]
      exact ⟨hα.le, le_rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hcont : ContinuousAt g α := by
    have h1 : ContinuousAt (fun r : ℝ ↦ α ^ 2 / r - r) α :=
      (continuousAt_const.div continuousAt_id hα.ne').sub continuousAt_id
    have h2 : ContinuousAt (fun r : ℝ ↦ α ^ 2 / r ^ 2 - 1) α :=
      (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hα).ne').sub continuousAt_const
    exact h1.add (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp h2))
  have hgα : g α = 0 := by
    dsimp [g]
    have hd1 : α ^ 2 / α - α = 0 := by field_simp [hα.ne']; ring
    have hd2 : α ^ 2 / α ^ 2 - 1 = 0 := by rw [div_self (sq_pos_of_pos hα).ne', sub_self]
    rw [hd1, hd2, Real.sqrt_zero, mul_zero, add_zero]
  have htend : Filter.Tendsto g (nhdsWithin α (Set.Ioo 0 α)) (nhds 0) :=
    hgα ▸ hcont.continuousWithinAt
  have hev : ∀ᶠ r in nhdsWithin α (Set.Ioo 0 α), ‖ax‖ ≤ g r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hQS : IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀) :=
      isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius hr.1.le
        (hrad.symm ▸ hr.2)
    exact norm_mulVec_unit_bound_of_lt_quadStabRadius hn hr hQS hx
  exact ge_of_tendsto htend hev

/-- For $\alpha > 0$, every $\alpha$-stabilizable pair
$(A_0, B_0) \in \Sigma_{\mathrm{stab}}(\alpha)$ admits a strictly positive radius $r > 0$ whose
spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ is $\alpha$-quadratically stabilizable. -/
theorem exists_pos_isAlphaQuadraticallyStabilizable_matrixPairBall {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hab : (A₀, B₀) ∈ alphaStabilizableSet n m α) :
    ∃ r > 0, IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨P, K, hP, hQ₀⟩ := (mem_alphaStabilizableSet_iff_exists_posDef_lyapunov hα).mp hab
  let Q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun ab ↦ (α ^ 2) • P - (ab.1 + ab.2 * K)ᵀ * P * (ab.1 + ab.2 * K)
  obtain ⟨γ, _, hγ_pos, _, hγ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q (A₀, B₀)) continuous_const
      fun _ ↦ hQ₀
  let D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun ab ↦ Q (A₀, B₀) - Q ab
  have hD_cont : Continuous fun ab ↦ ‖D ab‖ := by
    refine continuous_norm.comp ?_
    dsimp [D, Q]
    fun_prop
  have hopen : IsOpen {ab | ‖D ab‖ < γ / 2} := isOpen_lt hD_cont continuous_const
  have hmem0 : (A₀, B₀) ∈ {ab | ‖D ab‖ < γ / 2} := by
    simp [D, div_pos hγ_pos zero_lt_two]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen (A₀, B₀) hmem0
  refine ⟨ε / 2, half_pos hε_pos, P, K, hP, fun ab hab_ball ↦ ?_⟩
  have hdist : dist ab (A₀, B₀) < ε := by
    have hle : dist ab (A₀, B₀) ≤ ε / 2 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_le (norm_fst_sub_le_of_mem_matrixPairBall hab_ball)
        (norm_snd_sub_le_of_mem_matrixPairBall hab_ball)
    linarith
  have hD_lt : ‖D ab‖ < γ / 2 := hball hdist
  have hQ_herm : (Q ab).IsHermitian := by
    have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
    rw [Matrix.isHermitian_iff_isSymm]
    dsimp [Q]
    refine (hP_symm.smul (α ^ 2)).sub ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP_symm.eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hQ_herm, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hlo : γ * ‖ξ‖ ^ 2 ≤ x ⬝ᵥ (Q (A₀, B₀) *ᵥ x) := by
    simpa [Matrix.toQuadraticForm'_apply] using (hγ_bds () ξ).1
  let dξ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (D ab *ᵥ x)
  have hd_dot : x ⬝ᵥ (D ab *ᵥ x) ≤ (γ / 2) * ‖ξ‖ ^ 2 := by
    have hinn : x ⬝ᵥ (D ab *ᵥ x) = inner ℝ ξ dξ := by
      have heq := EuclideanSpace.inner_eq_star_dotProduct dξ ξ
      rw [real_inner_comm]
      simpa [ξ, dξ] using heq.symm
    rw [hinn]
    calc
      inner ℝ ξ dξ ≤ |inner ℝ ξ dξ| := le_abs_self _
      _ ≤ ‖ξ‖ * ‖dξ‖ := abs_real_inner_le_norm ξ dξ
      _ ≤ ‖ξ‖ * (‖D ab‖ * ‖ξ‖) := by
          gcongr
          exact Matrix.l2_opNorm_mulVec (D ab) ξ
      _ = ‖D ab‖ * ‖ξ‖ ^ 2 := by ring
      _ ≤ (γ / 2) * ‖ξ‖ ^ 2 := by gcongr
  have hsub : star x ⬝ᵥ (Q ab *ᵥ x) = x ⬝ᵥ (Q (A₀, B₀) *ᵥ x) - x ⬝ᵥ (D ab *ᵥ x) := by
    have hQab : Q ab = Q (A₀, B₀) - D ab := (sub_sub_cancel _ _).symm
    rw [hQab, star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub]
  have hpos_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hξ_pos
  nlinarith

/-- For $n > 0$ and $\alpha > 0$, the radius of $\alpha$-quadratic stabilizability satisfies
$\rho_\alpha(A_0, B_0) = 0$ if and only if $(A_0, B_0) \notin \Sigma_{\mathrm{stab}}(\alpha)$. -/
theorem quadStabRadius_eq_zero_iff {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    quadStabRadius α A₀ B₀ = 0 ↔ (A₀, B₀) ∉ alphaStabilizableSet n m α := by
  refine ⟨fun hzero hab ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨r, hr_pos, hQS⟩ := exists_pos_isAlphaQuadraticallyStabilizable_matrixPairBall hα hab
    have hle := le_quadStabRadius_of_isAlphaQuadraticallyStabilizable hn hα hr_pos.le hQS
    linarith
  · rw [mem_alphaStabilizableSet_iff] at hnot
    exact quadStabRadius_of_not_isDiskStabilizable hnot

/-- For $n > 0$ and $\alpha > 0$, the radius of $\alpha$-quadratic stabilizability is strictly
positive if and only if $(A_0, B_0) \in \Sigma_{\mathrm{stab}}(\alpha)$. -/
theorem quadStabRadius_pos_iff {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    0 < quadStabRadius α A₀ B₀ ↔ (A₀, B₀) ∈ alphaStabilizableSet n m α := by
  rw [(quadStabRadius_nonneg α A₀ B₀).lt_iff_ne', ← not_iff_not, not_ne_iff]
  exact quadStabRadius_eq_zero_iff hn hα A₀ B₀

/-- For $n > 0$ and $\alpha > 0$, the $\alpha$-quadratic stabilizability radius map
$(A, B) \mapsto \rho_\alpha(A, B)$ is lower semicontinuous. -/
theorem lowerSemicontinuous_quadStabRadius {n m : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous
      (fun ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        quadStabRadius α ab.1 ab.2) := by
  open scoped Matrix.Norms.L2Operator in
  intro ⟨A₀, B₀⟩ y hy
  rcases lt_or_ge y 0 with hy_neg | hy₀
  · exact Filter.Eventually.of_forall fun ab ↦ hy_neg.trans_le (quadStabRadius_nonneg α ab.1 ab.2)
  · let r' : ℝ := (2 * y + quadStabRadius α A₀ B₀) / 3
    let r : ℝ := (y + 2 * quadStabRadius α A₀ B₀) / 3
    have hr'_nonneg : 0 ≤ r' := by dsimp [r']; linarith
    have hy_lt_r' : y < r' := by dsimp [r']; linarith
    have hr'_lt_r : r' < r := by dsimp [r', r]; linarith
    have hr_lt : r < quadStabRadius α A₀ B₀ := by dsimp [r]; linarith
    have hr_nonneg : 0 ≤ r := hr'_nonneg.trans hr'_lt_r.le
    have hQS_r : IsAlphaQuadraticallyStabilizable α (matrixPairBall r A₀ B₀) :=
      isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius hr_nonneg hr_lt
    filter_upwards [matrixPairBall_mem_nhds (sub_pos.mpr hr'_lt_r) A₀ B₀] with ⟨A₁, B₁⟩ hab₁
    have hsub : matrixPairBall r' A₁ B₁ ⊆ matrixPairBall r A₀ B₀ := by
      intro ⟨A, B⟩ hab
      rw [mem_matrixPairBall_iff] at hab₁ hab ⊢
      have hadd :
          Matrix.fromCols (A₀ - A) (B₀ - B) =
            Matrix.fromCols (A₀ - A₁) (B₀ - B₁) + Matrix.fromCols (A₁ - A) (B₁ - B) := by
        ext i (j | k) <;> simp
      rw [hadd]
      calc
        ‖Matrix.fromCols (A₀ - A₁) (B₀ - B₁) + Matrix.fromCols (A₁ - A) (B₁ - B)‖
          ≤ ‖Matrix.fromCols (A₀ - A₁) (B₀ - B₁)‖ + ‖Matrix.fromCols (A₁ - A) (B₁ - B)‖ :=
            norm_add_le _ _
        _ ≤ (r - r') + r' := add_le_add hab₁ hab
        _ = r := sub_add_cancel r r'
    have hQS_r' : IsAlphaQuadraticallyStabilizable α (matrixPairBall r' A₁ B₁) :=
      hQS_r.of_subset hsub
    exact hy_lt_r'.trans_le
      (le_quadStabRadius_of_isAlphaQuadraticallyStabilizable hn hα hr'_nonneg hQS_r')

end QuadStabRadius

end Papers.arxiv_2608_19010
