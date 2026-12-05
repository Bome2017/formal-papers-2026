module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasimonotoneComparison
public import Papers.arxiv_2610_19250.ErrorDynamics

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall

/-!
# Comparison System and Coupled Reduction-Error Certificate (CoRE)

Formalizes Section III-B (`\label{sec:core_cert}`,
`\eqref{eq:error_set}`--`\eqref{eq:core_bound_split}`, Theorem 1) of Luis Pabon, Johannes Köhler,
Revant Kasichainula, and Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC*
(`arXiv:2610.19250v1`):

1. **Compact Convex Error Set** (`\eqref{eq:error_set}`): `errorSet`, `convex_errorSet`,
   `isClosed_errorSet`, `isBounded_errorSet`, `isCompact_errorSet`, `errorNormVec`.
2. **Comparison System** (`\eqref{eq:bounds}`, `\eqref{eq:M_def}`, `\eqref{eq:rho_dynamics}`):
   `rateMatrix`, `forcingVec`, `isMetzler_rateMatrix`, `SatisfiesErrorBoundsAt`,
   `SatisfiesErrorBoundsOn`, `comparisonRHS`, `IsComparisonTrajectory`.
3. **Theorem 1 (CoRE)** (`\label{thm:core_certificate}`, `\eqref{eq:core_bound_split}`):
   `normTangentPos_tangentialError_le`, `normTangentPos_transverseError_le`, `errorNormDerivVec`,
   `hasDerivWithinAt_errorNormVec`, `errorNormDerivVec_le_comparisonRHS`,
   `hasDerivWithinAt_errorNormVec_le`, `continuousOn_errorNormVec`,
   `exists_rateMatrix_bound_of_isCompact`, `core_certificate`, `core_certificate_mem_errorSet`,
   `core_certificate_of_isCompact`.

## Main declarations

* `Papers.arxiv_2610_19250.errorSet`, `Papers.arxiv_2610_19250.convex_errorSet`,
  `Papers.arxiv_2610_19250.isCompact_errorSet`, `Papers.arxiv_2610_19250.errorNormVec`.
* `Papers.arxiv_2610_19250.rateMatrix`, `Papers.arxiv_2610_19250.forcingVec`,
  `Papers.arxiv_2610_19250.SatisfiesErrorBoundsAt`,
  `Papers.arxiv_2610_19250.SatisfiesErrorBoundsOn`,
  `Papers.arxiv_2610_19250.comparisonRHS`, `Papers.arxiv_2610_19250.IsComparisonTrajectory`.
* `Papers.arxiv_2610_19250.errorNormDerivVec`,
  `Papers.arxiv_2610_19250.hasDerivWithinAt_errorNormVec`,
  `Papers.arxiv_2610_19250.errorNormDerivVec_le_comparisonRHS`,
  `Papers.arxiv_2610_19250.hasDerivWithinAt_errorNormVec_le`,
  `Papers.arxiv_2610_19250.continuousOn_errorNormVec`,
  `Papers.arxiv_2610_19250.exists_rateMatrix_bound_of_isCompact`,
  `Papers.arxiv_2610_19250.core_certificate`,
  `Papers.arxiv_2610_19250.core_certificate_mem_errorSet`,
  `Papers.arxiv_2610_19250.core_certificate_of_isCompact`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section III-B
  `\label{sec:core_cert}` (`\eqref{eq:error_set}`, `\eqref{eq:bounds}`, `\eqref{eq:M_def}`,
  `\eqref{eq:rho_dynamics}`, `\eqref{eq:core_bound_split}`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set
open scoped InnerProductSpace NNReal

/-! ### 1. Compact Convex Error Set `\eqref{eq:error_set}` -/
section ErrorSet

/-- The **error set** $\mathcal{E}_\rho := \{(e_\parallel, e_\perp) \in Z \times X : P e_\perp =
0,\, \|e_\parallel\| \le \rho_0,\, \|e_\perp\| \le \rho_1\}$. -/
def errorSet {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (ρ : Fin 2 → ℝ) : Set (Z × X) :=
  {e | P e.2 = 0 ∧ ‖e.1‖ ≤ ρ 0 ∧ ‖e.2‖ ≤ ρ 1}
/-- Definitional unfolding of `errorSet`. -/
theorem errorSet_def {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (ρ : Fin 2 → ℝ) :
    errorSet P ρ = {e | P e.2 = 0 ∧ ‖e.1‖ ≤ ρ 0 ∧ ‖e.2‖ ≤ ρ 1} := rfl
@[simp, grind =]
theorem mem_errorSet_iff {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    {P : X → Z} {ρ : Fin 2 → ℝ} {e : Z × X} :
    e ∈ errorSet P ρ ↔ P e.2 = 0 ∧ ‖e.1‖ ≤ ρ 0 ∧ ‖e.2‖ ≤ ρ 1 := Iff.rfl
/-- The origin $(0, 0)$ belongs to $\mathcal{E}_\rho$ iff $\rho_0 \ge 0$ and $\rho_1 \ge 0$. -/
theorem zero_mem_errorSet_iff {X Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (ρ : Fin 2 → ℝ) :
    (0, 0) ∈ errorSet P ρ ↔ 0 ≤ ρ 0 ∧ 0 ≤ ρ 1 := by simp
/-- Monotonicity of $\mathcal{E}_\rho$ with respect to the radius vector $\rho$. -/
theorem errorSet_mono {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) {ρ₁ ρ₂ : Fin 2 → ℝ} (h : ρ₁ ≤ ρ₂) : errorSet P ρ₁ ⊆ errorSet P ρ₂ :=
  fun _ ⟨hP, h0, h1⟩ ↦ ⟨hP, h0.trans (h 0), h1.trans (h 1)⟩
/-- For any continuous linear projection $P : X \toL[\mathbb{R}] Z$, $\mathcal{E}_\rho$ is
convex. -/
theorem convex_errorSet {X Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (ρ : Fin 2 → ℝ) :
    Convex ℝ (errorSet P ρ) := by
  rintro ⟨ePar₁, ePerp₁⟩ ⟨hP₁, hPar₁, hPerp₁⟩ ⟨ePar₂, ePerp₂⟩ ⟨hP₂, hPar₂, hPerp₂⟩ a b ha hb hab
  refine ⟨by simp [map_add, map_smul, hP₁, hP₂], ?_, ?_⟩
  · refine (norm_add_le (a • ePar₁) (b • ePar₂)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← one_mul (ρ 0),
      ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hPar₁ ha) (mul_le_mul_of_nonneg_left hPar₂ hb)
  · refine (norm_add_le (a • ePerp₁) (b • ePerp₂)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← one_mul (ρ 1),
      ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hPerp₁ ha) (mul_le_mul_of_nonneg_left hPerp₂ hb)
/-- For any continuous linear projection $P : X \toL[\mathbb{R}] Z$, $\mathcal{E}_\rho$ is
closed. -/
theorem isClosed_errorSet {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (ρ : Fin 2 → ℝ) :
    IsClosed (errorSet P ρ) :=
  (isClosed_eq (P.continuous.comp continuous_snd) continuous_const).inter
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
/-- The error set $\mathcal{E}_\rho$ is metric-bounded. -/
theorem isBounded_errorSet {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (ρ : Fin 2 → ℝ) : Bornology.IsBounded (errorSet P ρ) := by
  refine (Metric.isBounded_closedBall (x := (0 : Z × X)) (r := max (ρ 0) (ρ 1))).subset ?_
  rintro ⟨ePar, ePerp⟩ ⟨_, h0, h1⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]; exact max_le_max h0 h1
/-- In proper normed spaces $Z$ and $X$, $\mathcal{E}_\rho$ is compact. -/
theorem isCompact_errorSet {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] (P : X →L[ℝ] Z) (ρ : Fin 2 → ℝ) :
    IsCompact (errorSet P ρ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_errorSet P ρ) (isBounded_errorSet P ρ)
/-- Componentwise error-norm vector $(\|e_\parallel\|, \|e_\perp\|)$. -/
def errorNormVec {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) : Fin 2 → ℝ :=
  ![‖tangentialError P x z‖, ‖transverseError P Φ x‖]
/-- Definitional unfolding of `errorNormVec`. -/
theorem errorNormVec_def {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    errorNormVec P Φ x z = ![‖tangentialError P x z‖, ‖transverseError P Φ x‖] := rfl
@[simp, grind =] theorem errorNormVec_zero {X Z : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    errorNormVec P Φ x z 0 = ‖tangentialError P x z‖ := rfl
@[simp, grind =] theorem errorNormVec_one {X Z : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    errorNormVec P Φ x z 1 = ‖transverseError P Φ x‖ := rfl
/-- Componentwise nonnegativity of `errorNormVec`. -/
theorem errorNormVec_nonneg {X Z : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) : 0 ≤ errorNormVec P Φ x z := by
  intro i; fin_cases i <;> simp [norm_nonneg]
/-- Under $P \circ \Phi = \mathrm{id}_Z$, `errorNormVec P Φ x z ≤ ρ` implies $(e_\parallel,
e_\perp) \in \mathcal{E}_\rho$. -/
theorem errors_mem_errorSet_of_le {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {x : X} {z : Z} {ρ : Fin 2 → ℝ}
    (h : errorNormVec P Φ x z ≤ ρ) :
    (tangentialError P x z, transverseError P Φ x) ∈ errorSet P ρ :=
  ⟨hPΦ.proj_transverseError_eq_zero x, h 0, h 1⟩
/-- Under $P \circ \Phi = \mathrm{id}_Z$, $(e_\parallel, e_\perp) \in \mathcal{E}_v$ for $v =
(\|e_\parallel\|, \|e_\perp\|)$. -/
theorem errors_mem_errorSet_norm {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) (x : X) (z : Z) :
    (tangentialError P x z, transverseError P Φ x) ∈ errorSet P (errorNormVec P Φ x z) :=
  errors_mem_errorSet_of_le hPΦ le_rfl
end ErrorSet

/-! ### 2. Rate Matrix, Forcing Vector, and Drift/Residual Bounds `\eqref{eq:bounds}` -/
section ComparisonSystem
/-- The $2 \times 2$ comparison rate matrix $M(z, u)$. -/
def rateMatrix {Z U : Type*} (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    Matrix (Fin 2) (Fin 2) ℝ := !![μPar z u, γParPerp z u; γPerpPar z u, μPerp z u]
/-- Definitional unfolding of `rateMatrix`. -/
theorem rateMatrix_def {Z U : Type*} (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    rateMatrix μPar γParPerp γPerpPar μPerp z u =
      !![μPar z u, γParPerp z u; γPerpPar z u, μPerp z u] := rfl
@[simp, grind =] theorem rateMatrix_zero_zero {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    rateMatrix μPar γParPerp γPerpPar μPerp z u 0 0 = μPar z u := rfl
@[simp, grind =] theorem rateMatrix_zero_one {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    rateMatrix μPar γParPerp γPerpPar μPerp z u 0 1 = γParPerp z u := rfl
@[simp, grind =] theorem rateMatrix_one_zero {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    rateMatrix μPar γParPerp γPerpPar μPerp z u 1 0 = γPerpPar z u := rfl
@[simp, grind =] theorem rateMatrix_one_one {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp : Z → U → ℝ) (z : Z) (u : U) :
    rateMatrix μPar γParPerp γPerpPar μPerp z u 1 1 = μPerp z u := rfl
/-- The comparison forcing vector $b(z, u) := (b_\parallel(z, u), b_\perp(z, u))$. -/
def forcingVec {Z U : Type*} (bPar bPerp : Z → U → ℝ) (z : Z) (u : U) : Fin 2 → ℝ :=
  ![bPar z u, bPerp z u]
/-- Definitional unfolding of `forcingVec`. -/
theorem forcingVec_def {Z U : Type*} (bPar bPerp : Z → U → ℝ) (z : Z) (u : U) :
    forcingVec bPar bPerp z u = ![bPar z u, bPerp z u] := rfl
@[simp, grind =] theorem forcingVec_zero {Z U : Type*} (bPar bPerp : Z → U → ℝ) (z : Z) (u : U) :
    forcingVec bPar bPerp z u 0 = bPar z u := rfl
@[simp, grind =] theorem forcingVec_one {Z U : Type*} (bPar bPerp : Z → U → ℝ) (z : Z) (u : U) :
    forcingVec bPar bPerp z u 1 = bPerp z u := rfl
/-- Nonnegative off-diagonal coupling rates make $M(z, u)$ Metzler. -/
theorem isMetzler_rateMatrix {Z U : Type*} {μPar γParPerp γPerpPar μPerp : Z → U → ℝ}
    {z : Z} {u : U} (hParPerp : 0 ≤ γParPerp z u) (hPerpPar : 0 ≤ γPerpPar z u) :
    (rateMatrix μPar γParPerp γPerpPar μPerp z u).IsMetzler :=
  Matrix.isMetzler_fin_two_iff.mpr ⟨hParPerp, hPerpPar⟩
variable {X Z U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
/-- Pointwise satisfaction of the one-sided Lipschitz, cross-Lipschitz, and residual/disturbance
forcing bounds at $(z, u)$ on $\mathcal{E}_{\bar{\rho}}$. -/
def SatisfiesErrorBoundsAt (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (dBar : ℝ) (ρBar : Fin 2 → ℝ)
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) (z : Z) (u : U) : Prop :=
  0 ≤ γParPerp z u ∧ 0 ≤ γPerpPar z u ∧ 0 ≤ bPar z u ∧ 0 ≤ bPerp z u ∧
    (∀ e ∈ errorSet P ρBar,
      ⟪e.1, tangentialDrift P Φ F R z u e.1 0 - tangentialDrift P Φ F R z u 0 0⟫_ℝ ≤
        μPar z u * ‖e.1‖ ^ 2 ∧
      ‖transverseDrift P Φ F z u e.1 0 - transverseDrift P Φ F z u 0 0‖ ≤ γPerpPar z u * ‖e.1‖ ∧
      ‖tangentialDrift P Φ F R z u e.1 e.2 - tangentialDrift P Φ F R z u e.1 0‖ ≤
        γParPerp z u * ‖e.2‖ ∧
      ⟪e.2, transverseDrift P Φ F z u e.1 e.2 - transverseDrift P Φ F z u e.1 0⟫_ℝ ≤
        μPerp z u * ‖e.2‖ ^ 2) ∧ (∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
      ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u)
/-- Definitional unfolding of `SatisfiesErrorBoundsAt`. -/
theorem satisfiesErrorBoundsAt_def (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (dBar : ℝ) (ρBar : Fin 2 → ℝ)
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) (z : Z) (u : U) :
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u =
      (0 ≤ γParPerp z u ∧ 0 ≤ γPerpPar z u ∧ 0 ≤ bPar z u ∧ 0 ≤ bPerp z u ∧ (∀ e ∈ errorSet P ρBar,
          ⟪e.1, tangentialDrift P Φ F R z u e.1 0 - tangentialDrift P Φ F R z u 0 0⟫_ℝ ≤
            μPar z u * ‖e.1‖ ^ 2 ∧
          ‖transverseDrift P Φ F z u e.1 0 - transverseDrift P Φ F z u 0 0‖ ≤
            γPerpPar z u * ‖e.1‖ ∧
          ‖tangentialDrift P Φ F R z u e.1 e.2 - tangentialDrift P Φ F R z u e.1 0‖ ≤
            γParPerp z u * ‖e.2‖ ∧
          ⟪e.2, transverseDrift P Φ F z u e.1 e.2 - transverseDrift P Φ F z u e.1 0⟫_ℝ ≤
            μPerp z u * ‖e.2‖ ^ 2) ∧ (∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
          ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
          ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u)) := rfl
@[simp, grind =]
theorem satisfiesErrorBoundsAt_iff {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {z : Z} {u : U} :
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u ↔
      0 ≤ γParPerp z u ∧ 0 ≤ γPerpPar z u ∧ 0 ≤ bPar z u ∧ 0 ≤ bPerp z u ∧ (∀ e ∈ errorSet P ρBar,
          ⟪e.1, tangentialDrift P Φ F R z u e.1 0 - tangentialDrift P Φ F R z u 0 0⟫_ℝ ≤
            μPar z u * ‖e.1‖ ^ 2 ∧
          ‖transverseDrift P Φ F z u e.1 0 - transverseDrift P Φ F z u 0 0‖ ≤
            γPerpPar z u * ‖e.1‖ ∧
          ‖tangentialDrift P Φ F R z u e.1 e.2 - tangentialDrift P Φ F R z u e.1 0‖ ≤
            γParPerp z u * ‖e.2‖ ∧
          ⟪e.2, transverseDrift P Φ F z u e.1 e.2 - transverseDrift P Φ F z u e.1 0⟫_ℝ ≤
            μPerp z u * ‖e.2‖ ^ 2) ∧ (∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
          ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
          ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u) :=
  Iff.rfl
/-- Under `SatisfiesErrorBoundsAt`, the rate matrix $M(z, u)$ is Metzler. -/
theorem SatisfiesErrorBoundsAt.isMetzler_rateMatrix
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {z : Z} {u : U}
    (h : SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u) :
    (rateMatrix μPar γParPerp γPerpPar μPerp z u).IsMetzler :=
  Papers.arxiv_2610_19250.isMetzler_rateMatrix h.1 h.2.1
/-- Satisfaction of the error drift and forcing bounds for all $(z, u) \in \mathcal{Z} \times
\mathcal{U}$. -/
def SatisfiesErrorBoundsOn (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (ZSet : Set Z) (USet : Set U) (dBar : ℝ) (ρBar : Fin 2 → ℝ)
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) : Prop :=
  ∀ z ∈ ZSet, ∀ u ∈ USet,
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u
/-- Definitional unfolding of `SatisfiesErrorBoundsOn`. -/
theorem satisfiesErrorBoundsOn_def (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (ZSet : Set Z) (USet : Set U) (dBar : ℝ) (ρBar : Fin 2 → ℝ)
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) :
    SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp =
      (∀ z ∈ ZSet, ∀ u ∈ USet,
        SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u) := rfl
@[simp, grind =]
theorem satisfiesErrorBoundsOn_iff {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    {ZSet : Set Z} {USet : Set U} {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} :
    SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp ↔
      ∀ z ∈ ZSet, ∀ u ∈ USet,
        SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u :=
  Iff.rfl
/-- Right-hand side $M(z, u)\rho + b(z, u)$ of the comparison system. -/
def comparisonRHS {Z U : Type*} (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (z : Z) (u : U) (ρ : Fin 2 → ℝ) : Fin 2 → ℝ := M z u *ᵥ ρ + b z u
/-- Definitional unfolding of `comparisonRHS`. -/
theorem comparisonRHS_def {Z U : Type*} (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (z : Z) (u : U) (ρ : Fin 2 → ℝ) :
    comparisonRHS M b z u ρ = M z u *ᵥ ρ + b z u := rfl
@[simp, grind =] theorem comparisonRHS_rateMatrix_zero {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) (z : Z) (u : U) (ρ : Fin 2 → ℝ) :
    comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u ρ 0 =
      μPar z u * ρ 0 + γParPerp z u * ρ 1 + bPar z u := by
  simp [comparisonRHS, rateMatrix, forcingVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem comparisonRHS_rateMatrix_one {Z U : Type*}
    (μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ) (z : Z) (u : U) (ρ : Fin 2 → ℝ) :
    comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u ρ 1 =
      γPerpPar z u * ρ 0 + μPerp z u * ρ 1 + bPerp z u := by
  simp [comparisonRHS, rateMatrix, forcingVec, dotProduct, Fin.sum_univ_two]
/-- Trajectory predicate for $\dot{\rho} = M(z, u)\rho + b(z, u)$ on $[t_0, t_1]$. -/
def IsComparisonTrajectory {Z U : Type*} (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (z : ℝ → Z) (u : ℝ → U) (t₀ t₁ : ℝ) (ρ : ℝ → (Fin 2 → ℝ)) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁)) ∧ ∀ t ∈ Ico t₀ t₁, ∀ i,
    HasDerivWithinAt (fun s ↦ ρ s i) (comparisonRHS M b (z t) (u t) (ρ t) i) (Ici t) t
/-- Definitional unfolding of `IsComparisonTrajectory`. -/
theorem isComparisonTrajectory_def {Z U : Type*} (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (z : ℝ → Z) (u : ℝ → U) (t₀ t₁ : ℝ) (ρ : ℝ → (Fin 2 → ℝ)) :
    IsComparisonTrajectory M b z u t₀ t₁ ρ = ((∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁)) ∧
      ∀ t ∈ Ico t₀ t₁, ∀ i,
        HasDerivWithinAt (fun s ↦ ρ s i) (comparisonRHS M b (z t) (u t) (ρ t) i) (Ici t) t) := rfl
@[simp, grind =]
theorem isComparisonTrajectory_iff {Z U : Type*} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)} :
    IsComparisonTrajectory M b z u t₀ t₁ ρ ↔ (∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁)) ∧
      ∀ t ∈ Ico t₀ t₁, ∀ i,
        HasDerivWithinAt (fun s ↦ ρ s i) (comparisonRHS M b (z t) (u t) (ρ t) i) (Ici t) t :=
  Iff.rfl
/-- Componentwise continuity of a comparison trajectory on $[t_0, t_1]$. -/
theorem IsComparisonTrajectory.continuousOn {Z U : Type*} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ) (i : Fin 2) :
    ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁) := hρ.1 i
/-- Componentwise right-hand derivative of a comparison trajectory on $[t_0, t_1)$. -/
theorem IsComparisonTrajectory.hasDerivWithinAt {Z U : Type*} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ) {t : ℝ} (ht : t ∈ Ico t₀ t₁) (i : Fin 2) :
    HasDerivWithinAt (fun s ↦ ρ s i) (comparisonRHS M b (z t) (u t) (ρ t) i) (Ici t) t :=
  hρ.2 t ht i
/-- Construction of an `IsComparisonTrajectory` from two-sided derivatives `HasDerivAt`. -/
theorem IsComparisonTrajectory.of_hasDerivAt {Z U : Type*} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hcont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁)) (hderiv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivAt (fun s ↦ ρ s i) (comparisonRHS M b (z t) (u t) (ρ t) i) t) :
    IsComparisonTrajectory M b z u t₀ t₁ ρ :=
  ⟨hcont, fun t ht i ↦ (hderiv t ht i).hasDerivWithinAt⟩
/-- Restriction of an `IsComparisonTrajectory` to $[s_0, s_1] \subseteq [t_0, t_1]$. -/
theorem IsComparisonTrajectory.mono {Z U : Type*} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ s₀ s₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ) (hs₀ : t₀ ≤ s₀) (hs₁ : s₁ ≤ t₁) :
    IsComparisonTrajectory M b z u s₀ s₁ ρ :=
  ⟨fun i ↦ (hρ.continuousOn i).mono (Icc_subset_Icc hs₀ hs₁),
    fun _ ht i ↦ hρ.hasDerivWithinAt (Ico_subset_Ico hs₀ hs₁ ht) i⟩
end ComparisonSystem

/-! ### 3. Norm Derivative Bounds, Theorem 1 (CoRE Certificate), and Corollary 2 -/
section CoreCertificate
variable {X Z U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
private lemma normTangentPos_drift_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e Δ₁ Δ₂ r d : E} {μ γ n b : ℝ} (h₁ : ⟪e, Δ₁⟫_ℝ ≤ μ * ‖e‖ ^ 2)
    (h₂ : ‖Δ₂‖ ≤ γ * n) (hb : ‖r‖ + ‖d‖ ≤ b) (he0 : e = 0 → Δ₁ = 0) :
    NormedSpace.normTangentPos e (Δ₁ + Δ₂ + r + d) ≤ μ * ‖e‖ + γ * n + b := by
  by_cases h0 : e = 0
  · subst h0
    rw [he0 rfl, zero_add, NormedSpace.normTangentPos_zero_left, norm_zero, mul_zero, zero_add]
    linarith [norm_add_le (Δ₂ + r) d, norm_add_le Δ₂ r]
  · have hpos : 0 < ‖e‖ := norm_pos_iff.mpr h0
    rw [ODE.normTangentPos_eq_inner_div_norm h0, div_le_iff₀ hpos,
      inner_add_right, inner_add_right, inner_add_right]
    have hcs1 : ⟪e, Δ₂⟫_ℝ ≤ γ * n * ‖e‖ := (real_inner_le_norm _ _).trans
      (by simpa [mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left h₂ hpos.le)
    have hcs2 : ⟪e, r⟫_ℝ + ⟪e, d⟫_ℝ ≤ b * ‖e‖ :=
      ((add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hb hpos.le)
    nlinarith
/-- Upper Dini / right-derivative bound on the tangential error norm: for $(e_\parallel, e_\perp)
\in \mathcal{E}_{\bar{\rho}}$ and $\|d\| \le \bar{d}$, $D^+\|e_\parallel\| \le \mu_\parallel
\|e_\parallel\| + \gamma_{\parallel\perp} \|e_\perp\| + b_\parallel$. -/
theorem normTangentPos_tangentialError_le
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {z : Z} {u : U}
    (hB : SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u)
    {ePar : Z} {ePerp : X} (he : (ePar, ePerp) ∈ errorSet P ρBar) {d : X} (hd : ‖d‖ ≤ dBar) :
    NormedSpace.normTangentPos ePar (tangentialDrift P Φ F R z u ePar ePerp + P d) ≤
      μPar z u * ‖ePar‖ + γParPerp z u * ‖ePerp‖ + bPar z u := by
  obtain ⟨hPar_inner, _, hPar_lip, _⟩ := hB.2.2.2.2.1 (ePar, ePerp) he
  have hbPar := (hB.2.2.2.2.2 ePar he.2.1).1
  have hPd := (P.le_opNorm d).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg P))
  have htel : tangentialDrift P Φ F R z u ePar ePerp + P d =
      (tangentialDrift P Φ F R z u ePar 0 - tangentialDrift P Φ F R z u 0 0) +
      (tangentialDrift P Φ F R z u ePar ePerp - tangentialDrift P Φ F R z u ePar 0) +
      tangentialDrift P Φ F R z u 0 0 + P d := by abel
  rw [htel]
  exact normTangentPos_drift_le hPar_inner hPar_lip (by linarith) (fun h ↦ by simp [h])
/-- Upper Dini / right-derivative bound on the transverse error norm: for $(e_\parallel, e_\perp)
\in \mathcal{E}_{\bar{\rho}}$ and $\|d\| \le \bar{d}$, $D^+\|e_\perp\| \le \gamma_{\perp\parallel}
\|e_\parallel\| + \mu_\perp \|e_\perp\| + b_\perp$. -/
theorem normTangentPos_transverseError_le
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {z : Z} {u : U}
    (hB : SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u)
    {ePar : Z} {ePerp : X} (he : (ePar, ePerp) ∈ errorSet P ρBar) {d : X} (hd : ‖d‖ ≤ dBar) :
    NormedSpace.normTangentPos ePerp
        (transverseDrift P Φ F z u ePar ePerp + obliqueProj P Φ (z + ePar) d) ≤
      γPerpPar z u * ‖ePar‖ + μPerp z u * ‖ePerp‖ + bPerp z u := by
  obtain ⟨_, hPerp_lip, _, hPerp_inner⟩ := hB.2.2.2.2.1 (ePar, ePerp) he
  have hbPerp := (hB.2.2.2.2.2 ePar he.2.1).2
  have hQd := ((obliqueProj P Φ (z + ePar)).le_opNorm d).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have htel : transverseDrift P Φ F z u ePar ePerp + obliqueProj P Φ (z + ePar) d =
      (transverseDrift P Φ F z u ePar ePerp - transverseDrift P Φ F z u ePar 0) +
      (transverseDrift P Φ F z u ePar 0 - transverseDrift P Φ F z u 0 0) +
      transverseDrift P Φ F z u 0 0 + obliqueProj P Φ (z + ePar) d := by abel
  rw [htel, add_comm (γPerpPar z u * ‖ePar‖)]
  exact normTangentPos_drift_le hPerp_inner hPerp_lip (by linarith) (fun h ↦ by simp [h])
/-- Componentwise upper Dini norm-derivative vector $(D^+ \|e_\parallel\|, D^+ \|e_\perp\|)$ along
coupled FOM and ROM trajectories. -/
noncomputable def errorNormDerivVec (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (R : Z → U → Z) (x : X) (z : Z) (u : U) (d : X) : Fin 2 → ℝ :=
  ![NormedSpace.normTangentPos (tangentialError P x z)
      (tangentialDrift P Φ F R z u (tangentialError P x z) (transverseError P Φ x) + P d),
    NormedSpace.normTangentPos (transverseError P Φ x)
      (transverseDrift P Φ F z u (tangentialError P x z) (transverseError P Φ x) +
        obliqueProj P Φ (z + tangentialError P x z) d)]

/-- Right-hand derivative formula `HasDerivWithinAt` for the components of `errorNormVec` along
coupled FOM and ROM trajectories. -/
theorem hasDerivWithinAt_errorNormVec (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (R : Z → U → Z) {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {t : ℝ}
    (hx : HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t)
    (hz : HasDerivWithinAt z (R (z t) (u t)) (Ici t) t)
    (hΦ : DifferentiableAt ℝ Φ (P (x t))) (i : Fin 2) :
    HasDerivWithinAt (fun τ ↦ errorNormVec P Φ (x τ) (z τ) i)
      (errorNormDerivVec P Φ F R (x t) (z t) (u t) (d t) i) (Ici t) t := by
  fin_cases i
  · exact NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
      (hasDerivWithinAt_tangentialError_exact P Φ F R hx hz)
  · exact NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
      (hasDerivWithinAt_transverseError_exact P Φ F z hx hΦ)

/-- Componentwise comparison bound `errorNormDerivVec ≤ M *ᵥ errorNormVec + b` from
`SatisfiesErrorBoundsAt`. -/
theorem errorNormDerivVec_le_comparisonRHS
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {dBar : ℝ} {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {x : X} {z : Z} {u : U} {d : X} (hd : ‖d‖ ≤ dBar)
    (hB : SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u)
    (hle : errorNormVec P Φ x z ≤ ρBar) : errorNormDerivVec P Φ F R x z u d ≤
      comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u
        (errorNormVec P Φ x z) := by
  have he := errors_mem_errorSet_of_le hPΦ hle
  intro i; fin_cases i
  · simpa [errorNormDerivVec] using normTangentPos_tangentialError_le hB he hd
  · simpa [errorNormDerivVec] using normTangentPos_transverseError_le hB he hd

/-- Componentwise differential inequality $D^+(\|e_\parallel\|, \|e_\perp\|) \le M(z,
u)(\|e_\parallel\|, \|e_\perp\|) + b(z, u)$ along coupled FOM and ROM trajectories. -/
theorem hasDerivWithinAt_errorNormVec_le
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {dBar : ℝ} {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {t : ℝ}
    (hx : HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t)
    (hz : HasDerivWithinAt z (R (z t) (u t)) (Ici t) t)
    (hΦ : DifferentiableAt ℝ Φ (P (x t))) (hd : ‖d t‖ ≤ dBar)
    (hB : SatisfiesErrorBoundsAt P Φ F R dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp (z t) (u t))
    (hle : errorNormVec P Φ (x t) (z t) ≤ ρBar) : ∃ v' : Fin 2 → ℝ,
      (∀ i, HasDerivWithinAt (fun τ ↦ errorNormVec P Φ (x τ) (z τ) i) (v' i) (Ici t) t) ∧
      v' ≤ comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        (z t) (u t) (errorNormVec P Φ (x t) (z t)) :=
  ⟨errorNormDerivVec P Φ F R (x t) (z t) (u t) (d t),
    hasDerivWithinAt_errorNormVec P Φ F R hx hz hΦ,
    errorNormDerivVec_le_comparisonRHS hPΦ hd hB hle⟩

/-- Componentwise continuity of `errorNormVec` on `[t₀, t₁]`. -/
theorem continuousOn_errorNormVec (P : X →L[ℝ] Z) (Φ : Z → X)
    {x : ℝ → X} {z : ℝ → Z} {t₀ t₁ : ℝ}
    (hx : ContinuousOn x (Icc t₀ t₁)) (hz : ContinuousOn z (Icc t₀ t₁))
    (hΦ : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t))) (i : Fin 2) :
    ContinuousOn (fun t ↦ errorNormVec P Φ (x t) (z t) i) (Icc t₀ t₁) := by
  have hPx : ContinuousOn (fun t ↦ P (x t)) (Icc t₀ t₁) := P.continuous.comp_continuousOn hx
  fin_cases i
  · exact continuous_norm.comp_continuousOn (hPx.sub hz)
  · have hΦPx : ContinuousOn (fun t ↦ Φ (P (x t))) (Icc t₀ t₁) := fun t ht ↦
      ContinuousAt.comp_continuousWithinAt (f := fun s ↦ P (x s))
        (hΦ t ht).continuousAt (hPx t ht)
    exact continuous_norm.comp_continuousOn (hx.sub hΦPx)
omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] in
/-- On a product of compact sets $\mathcal{Z} \times \mathcal{U}$, continuity of the four rate
functions $\mu_\parallel, \gamma_{\parallel\perp}, \gamma_{\perp\parallel}, \mu_\perp$ implies a
uniform upper bound $K \ge 0$ on the entries of $M(z, u)$. -/
theorem exists_rateMatrix_bound_of_isCompact [TopologicalSpace Z] [TopologicalSpace U]
    {ZSet : Set Z} {USet : Set U} {μPar γParPerp γPerpPar μPerp : Z → U → ℝ}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hμPar : ContinuousOn (Function.uncurry μPar) (ZSet ×ˢ USet))
    (hγParPerp : ContinuousOn (Function.uncurry γParPerp) (ZSet ×ˢ USet))
    (hγPerpPar : ContinuousOn (Function.uncurry γPerpPar) (ZSet ×ˢ USet))
    (hμPerp : ContinuousOn (Function.uncurry μPerp) (ZSet ×ˢ USet)) :
    ∃ K ≥ 0, ∀ z ∈ ZSet, ∀ u ∈ USet, ∀ i j,
      rateMatrix μPar γParPerp γPerpPar μPerp z u i j ≤ K := by
  let g : Z × U → ℝ := fun p ↦ |μPar p.1 p.2| + |γParPerp p.1 p.2| +
    |γPerpPar p.1 p.2| + |μPerp p.1 p.2|
  have hg : ContinuousOn g (ZSet ×ˢ USet) :=
    (((continuous_abs.comp_continuousOn hμPar).add
      (continuous_abs.comp_continuousOn hγParPerp)).add
      (continuous_abs.comp_continuousOn hγPerpPar)).add
      (continuous_abs.comp_continuousOn hμPerp)
  obtain ⟨C, hC⟩ := (hZ.prod hU).exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right C 0, fun z hz u hu i j ↦ ?_⟩
  have hle : g (z, u) ≤ max C 0 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC (z, u) ⟨hz, hu⟩).trans (le_max_left C 0))
  dsimp only [g] at hle
  have h00 := abs_nonneg (μPar z u); have h01 := abs_nonneg (γParPerp z u)
  have h10 := abs_nonneg (γPerpPar z u); have h11 := abs_nonneg (μPerp z u)
  have hb00 := le_abs_self (μPar z u); have hb01 := le_abs_self (γParPerp z u)
  have hb10 := le_abs_self (γPerpPar z u); have hb11 := le_abs_self (μPerp z u)
  fin_cases i <;> fin_cases j
  · change μPar z u ≤ max C 0; linarith
  · change γParPerp z u ≤ max C 0; linarith
  · change γPerpPar z u ≤ max C 0; linarith
  · change μPerp z u ≤ max C 0; linarith

/-- **Coupled reduction-error certificate (CoRE)**: under `SatisfiesErrorBoundsOn` on
$\mathcal{E}_{\bar{\rho}}$, disturbance bound $\|d(t)\| \le \bar{d}$, initial error bound
$(\|e_\parallel(t_0)\|, \|e_\perp(t_0)\|) \le \rho(t_0)$, uniform upper entrywise bound on $M$, and
strict barrier $\rho(t) < \bar{\rho}$ on $[t_0, t_1]$, the tangential and transverse errors satisfy
$\|e_\parallel(t)\| \le \rho_0(t)$ and $\|e_\perp(t)\| \le \rho_1(t)$ for all $t \in [t_0, t_1]$. -/
theorem core_certificate {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    (hPΦ : IsLeftInverseLifting P Φ) {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet) (hM_bdd : ∃ K ≥ 0, ∀ t ∈ Ico t₀ t₁, ∀ i j,
      rateMatrix μPar γParPerp γPerpPar μPerp (z t) (u t) i j ≤ K) (hρ : IsComparisonTrajectory
      (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u t₀ t₁ ρ)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀)
    (hbar : ∀ t ∈ Icc t₀ t₁, ∀ i, ρ t i < ρBar i) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  obtain ⟨K, hK, hKbdd⟩ := hM_bdd
  exact ODE.metzler_comparison_le_of_lt_barrier
    (M := fun t ↦ rateMatrix μPar γParPerp γPerpPar μPerp (z t) (u t))
    (bVec := fun t ↦ forcingVec bPar bPerp (z t) (u t))
    (v := fun t ↦ errorNormVec P Φ (x t) (z t)) (ρ := ρ)
    (v' := fun t ↦ errorNormDerivVec P Φ F R (x t) (z t) (u t) (d t))
    (ρ' := fun t ↦ comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) (z t) (u t) (ρ t))
    hK (continuousOn_errorNormVec P Φ hx.continuousOn hz.continuousOn hΦ_diff) hρ.continuousOn
    (fun t ht ↦ hasDerivWithinAt_errorNormVec P Φ F R
      (hx.hasDerivWithinAt ht) (hz.hasDerivWithinAt ht) (hΦ_diff t (Ico_subset_Icc_self ht)))
    (fun _ ht i ↦ hρ.hasDerivWithinAt ht i)
    (fun t ht ↦ (hBounds (z t) (hzu t ht).1 (u t) (hzu t ht).2).isMetzler_rateMatrix) hKbdd
    (fun t ht hv_le ↦ errorNormDerivVec_le_comparisonRHS hPΦ
      (hx.norm_disturbance_le (Ico_subset_Icc_self ht))
      (hBounds (z t) (hzu t ht).1 (u t) (hzu t ht).2) hv_le) (fun _ _ ↦ le_rfl) hbar hinit
/-- Error-set membership form of `core_certificate`: $(e_\parallel(t), e_\perp(t)) \in
\mathcal{E}_{\rho(t)}$ for all $t \in [t_0, t_1]$. -/
theorem core_certificate_mem_errorSet {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    (hPΦ : IsLeftInverseLifting P Φ) {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet) (hM_bdd : ∃ K ≥ 0, ∀ t ∈ Ico t₀ t₁, ∀ i j,
      rateMatrix μPar γParPerp γPerpPar μPerp (z t) (u t) i j ≤ K) (hρ : IsComparisonTrajectory
      (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u t₀ t₁ ρ)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀)
    (hbar : ∀ t ∈ Icc t₀ t₁, ∀ i, ρ t i < ρBar i) : ∀ t ∈ Icc t₀ t₁,
      (tangentialError P (x t) (z t), transverseError P Φ (x t)) ∈ errorSet P (ρ t) :=
  fun t ht ↦ errors_mem_errorSet_of_le hPΦ
    (core_certificate hPΦ hBounds hz hx hΦ_diff hzu hM_bdd hρ hinit hbar t ht)

/-- **Compact-domain CoRE certificate**: eliminates the explicit entry bound `hM_bdd` of
`core_certificate` when $\mathcal{Z}$ and $\mathcal{U}$ are compact and the entries of $M$ are
continuous on $\mathcal{Z} \times \mathcal{U}$. -/
theorem core_certificate_of_isCompact [TopologicalSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hμPar : ContinuousOn (Function.uncurry μPar) (ZSet ×ˢ USet))
    (hγParPerp : ContinuousOn (Function.uncurry γParPerp) (ZSet ×ˢ USet))
    (hγPerpPar : ContinuousOn (Function.uncurry γPerpPar) (ZSet ×ˢ USet))
    (hμPerp : ContinuousOn (Function.uncurry μPerp) (ZSet ×ˢ USet))
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet) (hρ : IsComparisonTrajectory
      (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp) z u t₀ t₁ ρ)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀)
    (hbar : ∀ t ∈ Icc t₀ t₁, ∀ i, ρ t i < ρBar i) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  obtain ⟨K, hK, hKbdd⟩ :=
    exists_rateMatrix_bound_of_isCompact hZ hU hμPar hγParPerp hγPerpPar hμPerp
  exact core_certificate hPΦ hBounds hz hx hΦ_diff hzu
    ⟨K, hK, fun t ht ↦ hKbdd _ (hzu t ht).1 _ (hzu t ht).2⟩ hρ hinit hbar

end CoreCertificate

end Papers.arxiv_2610_19250
