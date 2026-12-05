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

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Core Definitions, Stability Constants, and Auxiliary Lemmas for Iterated Penalty Methods

This module establishes the real Hilbert-space framework, structural assumptions, explicit
stability constants, saddle-point / penalized variational formulations, and auxiliary decomposition
and coercivity lemmas for the analysis of penalty and iterated penalty methods for generalized
linear saddle-point problems. Every result holds on possibly infinite-dimensional real Hilbert
spaces `V` and `Q` (without any finite-dimensionality assumption).

## Main declarations

- **Core Hilbert-space objects**: `constraintForm`, `DStar`,
  `kerD`, `aOnKer`, `leftAOrth`,
  `rightAOrth`, `augmentedForm`, `penalizedForm`,
  `dualNormOn`, `energyNorm`.
- **Structural assumptions**: `IsSaddleWellPosed`, `IsSymmForm`,
  `SatisfiesA1`, `SatisfiesA2`, `SatisfiesA3`,
  and implication lemmas (`SatisfiesA3.satisfiesA1`, `SatisfiesA3.satisfiesA2`,
  `SatisfiesA1.isSaddleWellPosed`, `SatisfiesA2.isSaddleWellPosed`,
  `satisfiesA1_of_symm_nonneg_infSup`).
- **Explicit stability constants**: `phiGen`, `upsilonGen`,
  `phiA1`, `upsilonA1`, `phiA2`,
  `upsilonA2`, `upsilonA3`, `eps0Gen`,
  `c23`, `rho0`, `rho0_eq_explicit`,
  `one_div_eps0Gen_lt_rho0`, `convRateGen`, and `c1Gen`–`c3A3`.
- **Variational problems and iterated penalty**: `IsSaddleSolution`,
  `IsPenalizedSolution`, `isPenalizedSolution_zero_iff`,
  `isPenalizedSolution_iff_decoupled`, `projectedOperator`,
  `isSaddleSolution_projectedOperator_iff`,
  `mem_kerD_projectedOperator_iff`, `projectedOperator_surjective`,
  `iterPenaltyPair`, `iterPenaltyU`, `iterPenaltyP`,
  `augmentedForm_iterPenaltyU_succ`,
  `eq_iterPenaltyU_succ_of_augmentedForm`.
- **Auxiliary results**: `beta_mul_norm_le_norm_DStar`,
  `sq_apply_le_mul_self_of_symm_nonneg`,
  `norm_apply_sq_le_mul_self_of_symm_nonneg`,
  `exists_rightInverse_D`, `exists_D_eq_with_norm_le`,
  `existsUnique_decomp_leftAOrth`, `existsUnique_decomp_rightAOrth`,
  `D_bijective_leftAOrth`, `D_bijective_rightAOrth`,
  `apply_eq_of_D_eq`, and decomposition, norm-equivalence, energy-seminorm, and
  `penalizedForm` coercivity bounds on `leftAOrth` and `rightAOrth`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - `\label{eqn:saddle}`,
    `\label{rem:non-sp-schemes}`: `IsSaddleSolution`, `IsSaddleWellPosed`, `projectedOperator`,
    `isSaddleSolution_projectedOperator_iff`, `mem_kerD_projectedOperator_iff`,
    `projectedOperator_surjective`.
  - `\label{eqn:saddle-discrete-penalty}`,
    `\label{asmp:a-sym-nonneg-coercive-z}`–`\label{asmp:a-sym-coercive-all}`,
    `\label{tab:saddle-perturb-cont-const}`: `IsPenalizedSolution`,
    `isPenalizedSolution_iff_decoupled`, `SatisfiesA1`–`SatisfiesA3`, stability constants.
  - `\label{eqn:iter-penalty-2param}`,
    `\label{eqn:iter-penalty-geo-rate-conv}`: `iterPenaltyPair`, `iterPenaltyU`, `iterPenaltyP`,
    `augmentedForm_iterPenaltyU_succ`, `eq_iterPenaltyU_succ_of_augmentedForm`, `c23`, `rho0`,
    `rho0_eq_explicit`, `one_div_eps0Gen_lt_rho0`, `convRateGen`.
  - `\label{eqn:d-adjoint-inf-sup}`,
    `\label{lem:tilde-z-eps-coercivity}`: auxiliary Hilbert-space results.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2605_27069

/-! ### 1. Core Hilbert-Space Objects -/

section PreHilbert

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

section CompleteQ

variable [CompleteSpace Q]

/-- Constraint bilinear form `(v, q) ↦ ⟪D v, q⟫_ℝ` induced by `D : V →L[ℝ] Q`. -/
def constraintForm (D : V →L[ℝ] Q) : V →L[ℝ] Q →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Q).toContinuousLinearEquiv.toContinuousLinearMap.comp D
/-- Definitional unfolding of `constraintForm`. -/
lemma constraintForm_def (D : V →L[ℝ] Q) : constraintForm D =
    (InnerProductSpace.toDual ℝ Q).toContinuousLinearEquiv.toContinuousLinearMap.comp D := by rfl
@[simp, grind =]
lemma constraintForm_apply (D : V →L[ℝ] Q) (v : V) (q : Q) : constraintForm D v q = ⟪D v, q⟫_ℝ := by
  rfl

/-- Dual adjoint operator `DStar D : Q →L[ℝ] StrongDual ℝ V` with `DStar D q v = ⟪D v, q⟫_ℝ`. -/
def DStar (D : V →L[ℝ] Q) : Q →L[ℝ] StrongDual ℝ V := (constraintForm D).flip
/-- Definitional unfolding of `DStar`. -/
lemma DStar_def (D : V →L[ℝ] Q) : DStar D = (constraintForm D).flip := by rfl
@[simp, grind =]
lemma DStar_apply (D : V →L[ℝ] Q) (q : Q) (v : V) : DStar D q v = ⟪D v, q⟫_ℝ := by rfl

/-- Operator norm bound `‖DStar D q‖ ≤ M_D * ‖q‖` whenever `‖D‖ ≤ M_D`. -/
theorem norm_DStar_apply_le {D : V →L[ℝ] Q} {M_D : ℝ} (hD : ‖D‖ ≤ M_D) (q : Q) :
    ‖DStar D q‖ ≤ M_D * ‖q‖ := by
  refine (DStar D q).opNorm_le_bound (mul_nonneg ((norm_nonneg D).trans hD) (norm_nonneg q))
    fun v ↦ ?_
  calc ‖DStar D q v‖ = |⟪D v, q⟫_ℝ| := Real.norm_eq_abs _
    _ ≤ ‖D v‖ * ‖q‖ := abs_real_inner_le_norm (D v) q
    _ ≤ (‖D‖ * ‖v‖) * ‖q‖ := mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg q)
    _ ≤ (M_D * ‖v‖) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg v)) (norm_nonneg q)
    _ = M_D * ‖q‖ * ‖v‖ := by ring

/-- Augmented bilinear form `(u, v) ↦ a u v + lam * ⟪D u, D v⟫_ℝ`. -/
def augmentedForm (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  a + lam • ((constraintForm D).bilinearComp (ContinuousLinearMap.id ℝ V) D)
/-- Definitional unfolding of `augmentedForm`. -/
lemma augmentedForm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) : augmentedForm a D lam =
    a + lam • ((constraintForm D).bilinearComp (ContinuousLinearMap.id ℝ V) D) := by rfl
@[simp, grind =]
lemma augmentedForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) (u v : V) :
    augmentedForm a D lam u v = a u v + lam * ⟪D u, D v⟫_ℝ := by simp [augmentedForm_def]

/-- Penalized bilinear form `a_ε(u, v) = a(u, v) + ε⁻¹ * ⟪D u, D v⟫_ℝ`. -/
def penalizedForm (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (ε : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  augmentedForm a D ε⁻¹
/-- Definitional unfolding of `penalizedForm`. -/
lemma penalizedForm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (ε : ℝ) :
    penalizedForm a D ε = augmentedForm a D ε⁻¹ := by rfl
@[simp, grind =]
lemma penalizedForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (ε : ℝ) (u v : V) :
    penalizedForm a D ε u v = a u v + ε⁻¹ * ⟪D u, D v⟫_ℝ := augmentedForm_apply a D ε⁻¹ u v
/-- Relation between `penalizedForm` at `lam⁻¹` and `augmentedForm` at `lam`. -/
lemma penalizedForm_inv (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ) :
    penalizedForm a D lam⁻¹ = augmentedForm a D lam := by rw [penalizedForm_def, inv_inv]

end CompleteQ

/-- Kernel submodule `kerD D = D.ker` of `D : V →L[ℝ] Q`. -/
def kerD (D : V →L[ℝ] Q) : Submodule ℝ V := D.ker
/-- Definitional unfolding of `kerD`. -/
lemma kerD_def (D : V →L[ℝ] Q) : kerD D = D.ker := by rfl
@[simp, grind =]
lemma mem_kerD_iff {D : V →L[ℝ] Q} {v : V} : v ∈ kerD D ↔ D v = 0 := LinearMap.mem_ker
/-- Membership in `kerD D` is equivalent to orthogonality of `D v` to all `q : Q`. -/
lemma mem_kerD_iff_inner {D : V →L[ℝ] Q} {v : V} : v ∈ kerD D ↔ ∀ q : Q, ⟪D v, q⟫_ℝ = 0 :=
  mem_kerD_iff.trans ⟨fun h q ↦ by simp [h], fun h ↦ inner_self_eq_zero.mp (h (D v))⟩
/-- The kernel `kerD D` is a closed subspace of `V`. -/
theorem isClosed_kerD (D : V →L[ℝ] Q) : IsClosed (kerD D : Set V) :=
  isClosed_eq D.continuous continuous_const
/-- The kernel `kerD D` of a bounded operator on a Hilbert space is complete. -/
instance completeSpace_kerD [CompleteSpace V] (D : V →L[ℝ] Q) : CompleteSpace (kerD D) :=
  (isClosed_kerD D).completeSpace_coe

/-- Restriction of `a : V →L[ℝ] V →L[ℝ] ℝ` to `kerD D`. -/
def aOnKer (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : kerD D →L[ℝ] kerD D →L[ℝ] ℝ :=
  a.bilinearComp (kerD D).subtypeL (kerD D).subtypeL
/-- Definitional unfolding of `aOnKer`. -/
lemma aOnKer_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    aOnKer a D = a.bilinearComp (kerD D).subtypeL (kerD D).subtypeL := by rfl
@[simp, grind =]
lemma aOnKer_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (z w : kerD D) :
    aOnKer a D z w = a z.1 w.1 := by rfl

/-- Left `a`-orthogonal complement `{v ∈ V | ∀ z ∈ kerD D, a v z = 0}` of `kerD D`. -/
def leftAOrth (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : Submodule ℝ V :=
  (a.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).ker
/-- Definitional unfolding of `leftAOrth`. -/
lemma leftAOrth_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    leftAOrth a D = (a.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).ker := by rfl
/-- Right `a`-orthogonal complement `{v ∈ V | ∀ z ∈ kerD D, a z v = 0}` of `kerD D`. -/
def rightAOrth (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : Submodule ℝ V :=
  (a.flip.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).ker
/-- Definitional unfolding of `rightAOrth`. -/
lemma rightAOrth_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : rightAOrth a D =
    (a.flip.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).ker := by rfl
@[simp, grind =]
lemma mem_leftAOrth_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {v : V} :
    v ∈ leftAOrth a D ↔ ∀ z ∈ kerD D, a v z = 0 := by
  rw [leftAOrth_def, LinearMap.mem_ker]
  exact ⟨fun h z hz ↦ by simpa using congr($h ⟨z, hz⟩), fun h ↦ by ext ⟨z, hz⟩; exact h z hz⟩
@[simp, grind =]
lemma mem_rightAOrth_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {v : V} :
    v ∈ rightAOrth a D ↔ ∀ z ∈ kerD D, a z v = 0 := by
  rw [rightAOrth_def, LinearMap.mem_ker]
  exact ⟨fun h z hz ↦ by simpa using congr($h ⟨z, hz⟩), fun h ↦ by ext ⟨z, hz⟩; exact h z hz⟩
/-- `leftAOrth a D` is a closed subspace of `V`. -/
theorem isClosed_leftAOrth (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    IsClosed (leftAOrth a D : Set V) :=
  isClosed_eq (a.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).continuous
    continuous_const
/-- `rightAOrth a D` is a closed subspace of `V`. -/
theorem isClosed_rightAOrth (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    IsClosed (rightAOrth a D : Set V) :=
  isClosed_eq (a.flip.bilinearComp (ContinuousLinearMap.id ℝ V) (kerD D).subtypeL).continuous
    continuous_const
/-- `leftAOrth a D` is complete when `V` is complete. -/
instance completeSpace_leftAOrth [CompleteSpace V] (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    CompleteSpace (leftAOrth a D) := (isClosed_leftAOrth a D).completeSpace_coe
/-- `rightAOrth a D` is complete when `V` is complete. -/
instance completeSpace_rightAOrth [CompleteSpace V] (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    CompleteSpace (rightAOrth a D) := (isClosed_rightAOrth a D).completeSpace_coe

/-- Dual norm of `F : StrongDual ℝ V` restricted to `U : Submodule ℝ V`. -/
def dualNormOn (U : Submodule ℝ V) (F : StrongDual ℝ V) : ℝ := ‖F.comp U.subtypeL‖
/-- Definitional unfolding of `dualNormOn`. -/
lemma dualNormOn_def (U : Submodule ℝ V) (F : StrongDual ℝ V) :
    dualNormOn U F = ‖F.comp U.subtypeL‖ := by rfl
/-- `dualNormOn U F` is nonnegative. -/
lemma dualNormOn_nonneg (U : Submodule ℝ V) (F : StrongDual ℝ V) : 0 ≤ dualNormOn U F :=
  norm_nonneg _
/-- Pointwise bound `|F u| ≤ dualNormOn U F * ‖u‖` for every `u ∈ U`. -/
lemma abs_apply_le_dualNormOn {U : Submodule ℝ V} {F : StrongDual ℝ V} {u : V} (hu : u ∈ U) :
    |F u| ≤ dualNormOn U F * ‖u‖ := by
  simpa [dualNormOn_def, Real.norm_eq_abs] using (F.comp U.subtypeL).le_opNorm ⟨u, hu⟩
/-- Upper-bound characterization of `dualNormOn U F`. -/
lemma dualNormOn_le {U : Submodule ℝ V} {F : StrongDual ℝ V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u ∈ U, |F u| ≤ C * ‖u‖) : dualNormOn U F ≤ C :=
  (F.comp U.subtypeL).opNorm_le_bound hC fun u ↦ by simpa [Real.norm_eq_abs] using h u.1 u.2
/-- The restricted dual norm is bounded above by `‖F‖`. -/
lemma dualNormOn_le_norm (U : Submodule ℝ V) (F : StrongDual ℝ V) : dualNormOn U F ≤ ‖F‖ :=
  dualNormOn_le (norm_nonneg F) fun u _ ↦ by simpa [Real.norm_eq_abs] using F.le_opNorm u
/-- Subadditivity of `dualNormOn U`. -/
lemma dualNormOn_add_le (U : Submodule ℝ V) (F₁ F₂ : StrongDual ℝ V) :
    dualNormOn U (F₁ + F₂) ≤ dualNormOn U F₁ + dualNormOn U F₂ := by
  rw [dualNormOn_def, dualNormOn_def, dualNormOn_def, ContinuousLinearMap.add_comp]
  exact norm_add_le _ _
/-- Homogeneity of `dualNormOn U`. -/
lemma dualNormOn_smul (U : Submodule ℝ V) (c : ℝ) (F : StrongDual ℝ V) :
    dualNormOn U (c • F) = |c| * dualNormOn U F := by
  rw [dualNormOn_def, dualNormOn_def, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]
@[simp]
lemma dualNormOn_zero (U : Submodule ℝ V) : dualNormOn U 0 = 0 := by simp [dualNormOn_def]
@[simp]
lemma dualNormOn_neg (U : Submodule ℝ V) (F : StrongDual ℝ V) :
    dualNormOn U (-F) = dualNormOn U F := by
  rw [dualNormOn_def, dualNormOn_def, ContinuousLinearMap.neg_comp, norm_neg]

/-- Energy seminorm `|v|_a = √(a v v)` associated with `a : V →L[ℝ] V →L[ℝ] ℝ`. -/
def energyNorm (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ := Real.sqrt (a v v)
/-- Definitional unfolding of `energyNorm`. -/
lemma energyNorm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : energyNorm a v = Real.sqrt (a v v) := by rfl
/-- `energyNorm a v` is nonnegative. -/
lemma energyNorm_nonneg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : 0 ≤ energyNorm a v := Real.sqrt_nonneg _
/-- Squaring `energyNorm a v` recovers `a v v` whenever `0 ≤ a v v`. -/
lemma energyNorm_sq {a : V →L[ℝ] V →L[ℝ] ℝ} {v : V} (hv : 0 ≤ a v v) :
    energyNorm a v ^ 2 = a v v := Real.sq_sqrt hv

end PreHilbert

/-! ### 2. Structural Assumptions on `a` and `D` -/

section Assumptions

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Symmetry predicate for a continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`. -/
def IsSymmForm (a : V →L[ℝ] V →L[ℝ] ℝ) : Prop := ∀ u v : V, a u v = a v u
/-- Definitional unfolding of `IsSymmForm`. -/
lemma isSymmForm_def (a : V →L[ℝ] V →L[ℝ] ℝ) : IsSymmForm a = ∀ u v : V, a u v = a v u := by rfl

/-- When `a` is symmetric, the left and right `a`-orthogonal complements of `kerD D` coincide. -/
theorem leftAOrth_eq_rightAOrth_of_symm {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (hsymm : IsSymmForm a) : leftAOrth a D = rightAOrth a D := by
  ext v; simp only [mem_leftAOrth_iff, mem_rightAOrth_iff]
  exact ⟨fun h z hz ↦ hsymm z v ▸ h z hz, fun h z hz ↦ hsymm v z ▸ h z hz⟩

/-- Assumption `(A1)`: `a` is symmetric, nonnegative on `V`, and coercive with constant `αt > 0`
on `kerD D`. -/
def SatisfiesA1 (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (αt : ℝ) : Prop :=
  IsSymmForm a ∧ 0 < αt ∧ (∀ u : V, 0 ≤ a u u) ∧ (∀ z ∈ kerD D, αt * ‖z‖ ^ 2 ≤ a z z)
/-- Definitional unfolding of `SatisfiesA1`. -/
lemma satisfiesA1_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (αt : ℝ) : SatisfiesA1 a D αt =
    (IsSymmForm a ∧ 0 < αt ∧ (∀ u : V, 0 ≤ a u u) ∧ (∀ z ∈ kerD D, αt * ‖z‖ ^ 2 ≤ a z z)) := by rfl
/-- Assumption `(A2)`: `a` is coercive on all of `V` with constant `αt > 0`. -/
def SatisfiesA2 (a : V →L[ℝ] V →L[ℝ] ℝ) (αt : ℝ) : Prop := 0 < αt ∧ ∀ u : V, αt * ‖u‖ ^ 2 ≤ a u u
/-- Definitional unfolding of `SatisfiesA2`. -/
lemma satisfiesA2_def (a : V →L[ℝ] V →L[ℝ] ℝ) (αt : ℝ) :
    SatisfiesA2 a αt = (0 < αt ∧ ∀ u : V, αt * ‖u‖ ^ 2 ≤ a u u) := by rfl
/-- Assumption `(A3)`: `a` is symmetric and coercive on all of `V` with constant `αt > 0`. -/
def SatisfiesA3 (a : V →L[ℝ] V →L[ℝ] ℝ) (αt : ℝ) : Prop := IsSymmForm a ∧ SatisfiesA2 a αt
/-- Definitional unfolding of `SatisfiesA3`. -/
lemma satisfiesA3_def (a : V →L[ℝ] V →L[ℝ] ℝ) (αt : ℝ) :
    SatisfiesA3 a αt = (IsSymmForm a ∧ SatisfiesA2 a αt) := by rfl
/-- Symmetry from `(A1)`. -/
lemma SatisfiesA1.symm {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt : ℝ}
    (h : SatisfiesA1 a D αt) : IsSymmForm a := h.1
/-- Positivity of `αt` from `(A1)`. -/
lemma SatisfiesA1.pos {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt : ℝ}
    (h : SatisfiesA1 a D αt) : 0 < αt := h.2.1
/-- Global nonnegativity from `(A1)`. -/
lemma SatisfiesA1.nonneg {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt : ℝ}
    (h : SatisfiesA1 a D αt) (u : V) : 0 ≤ a u u := h.2.2.1 u
/-- Kernel coercivity from `(A1)`. -/
lemma SatisfiesA1.coercive_on_ker {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt : ℝ}
    (h : SatisfiesA1 a D αt) {z : V} (hz : z ∈ kerD D) : αt * ‖z‖ ^ 2 ≤ a z z := h.2.2.2 z hz
/-- Positivity of `αt` from `(A2)`. -/
lemma SatisfiesA2.pos {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ} (h : SatisfiesA2 a αt) : 0 < αt := h.1
/-- Coercivity bound from `(A2)`. -/
lemma SatisfiesA2.coercive {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ} (h : SatisfiesA2 a αt) (u : V) :
    αt * ‖u‖ ^ 2 ≤ a u u := h.2 u
/-- Symmetry from `(A3)`. -/
lemma SatisfiesA3.symm {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ} (h : SatisfiesA3 a αt) : IsSymmForm a := h.1
/-- Assumption `(A3)` implies `(A2)`. -/
lemma SatisfiesA3.satisfiesA2 {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ} (h : SatisfiesA3 a αt) :
    SatisfiesA2 a αt := h.2

/-- Assumption `(A3)` implies `(A1)` for every operator `D : V →L[ℝ] Q`. -/
lemma SatisfiesA3.satisfiesA1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt : ℝ}
    (h : SatisfiesA3 a αt) : SatisfiesA1 a D αt :=
  ⟨h.1, h.2.1, fun u ↦ (mul_nonneg h.2.1.le (sq_nonneg ‖u‖)).trans (h.2.2 u),
    fun z _ ↦ h.2.2 z⟩

private lemma apply_self_le_mul_norm_sq {a : V →L[ℝ] V →L[ℝ] ℝ} {M_a : ℝ} (hMa : ‖a‖ ≤ M_a)
    (v : V) : a v v ≤ M_a * ‖v‖ ^ 2 :=
  (le_abs_self _).trans <| by
    rw [← Real.norm_eq_abs]
    calc ‖a v v‖ ≤ ‖a‖ * ‖v‖ * ‖v‖ := a.le_opNorm₂ v v
      _ ≤ M_a * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMa (norm_nonneg v)) (norm_nonneg v)
      _ = M_a * ‖v‖ ^ 2 := by ring

/-- Weak Cauchy–Schwarz inequality for a symmetric nonnegative continuous bilinear form:
`a(v, w)^2 ≤ a(v, v) * a(w, w)`. -/
theorem sq_apply_le_mul_self_of_symm_nonneg {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : IsSymmForm a) (hnonneg : ∀ u : V, 0 ≤ a u u) (v w : V) :
    a v w ^ 2 ≤ a v v * a w w := by
  have hquad (t : ℝ) : 0 ≤ a v v + 2 * t * a v w + t ^ 2 * a w w := by
    have hexp : a (v + t • w) (v + t • w) = a v v + 2 * t * a v w + t ^ 2 * a w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm w v]; ring
    linarith [hnonneg (v + t • w)]
  by_cases hww : a w w = 0
  · by_contra hgt
    push Not at hgt
    rw [hww, mul_zero] at hgt
    have hvw_ne : a v w ≠ 0 := fun h0 ↦ by rw [h0] at hgt; norm_num at hgt
    have hq := hquad (-(a v v + 1) / (2 * a v w))
    rw [hww, mul_zero, add_zero] at hq
    have hcancel : 2 * (-(a v v + 1) / (2 * a v w)) * a v w = -(a v v + 1) := by field_simp
    linarith
  · have hww_pos : 0 < a w w := lt_of_le_of_ne (hnonneg w) (Ne.symm hww)
    have hmul := mul_nonneg hww_pos.le (hquad (-a v w / a w w))
    have hsimp :
        a w w * (a v v + 2 * (-a v w / a w w) * a v w + (-a v w / a w w) ^ 2 * a w w) =
          a v v * a w w - a v w ^ 2 := by field_simp; ring
    linarith

/-- Dual-norm bound `‖a v‖^2 ≤ M_a * a(v, v)` for a symmetric nonnegative continuous bilinear
form `a` with `‖a‖ ≤ M_a`. -/
theorem norm_apply_sq_le_mul_self_of_symm_nonneg {a : V →L[ℝ] V →L[ℝ] ℝ} {M_a : ℝ}
    (hsymm : IsSymmForm a) (hnonneg : ∀ u : V, 0 ≤ a u u) (hMa : ‖a‖ ≤ M_a) (v : V) :
    ‖a v‖ ^ 2 ≤ M_a * a v v := by
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  have hbound : ‖a v‖ ≤ Real.sqrt (M_a * a v v) := by
    refine (a v).opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
    have hsq : (a v w) ^ 2 ≤ (Real.sqrt (M_a * a v v) * ‖w‖) ^ 2 := by
      calc (a v w) ^ 2 ≤ a v v * a w w := sq_apply_le_mul_self_of_symm_nonneg hsymm hnonneg v w
        _ ≤ a v v * (M_a * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (apply_self_le_mul_norm_sq hMa w) (hnonneg v)
        _ = (Real.sqrt (M_a * a v v) * ‖w‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hMa_nn (hnonneg v))]; ring
    have habs : |a v w| ≤ Real.sqrt (M_a * a v v) * ‖w‖ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)))
    simpa [Real.norm_eq_abs] using habs
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hMa_nn (hnonneg v)))

/-- Converse implication for symmetric nonnegative forms: an inf–sup condition on `kerD D` with
constant `α > 0` and continuity bound `‖a‖ ≤ M_a` (`0 < M_a`) imply `(A1)` with
`αt = α ^ 2 / M_a`. -/
theorem satisfiesA1_of_symm_nonneg_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α : ℝ} (hsymm : IsSymmForm a) (hnonneg : ∀ u : V, 0 ≤ a u u)
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hα : (aOnKer a D).SatisfiesInfSupWith α) :
    SatisfiesA1 a D (α ^ 2 / M_a) := by
  refine ⟨hsymm, div_pos (sq_pos_of_pos hα.pos) hMa_pos, hnonneg, fun z hz ↦ ?_⟩
  let zK : kerD D := ⟨z, hz⟩
  have h1 : α * ‖z‖ ≤ ‖a z‖ := (hα.mul_norm_le zK).trans <|
    (aOnKer a D zK).opNorm_le_bound (norm_nonneg (a z)) fun w ↦ (a z).le_opNorm w.1
  have h2 : (α * ‖z‖) ^ 2 ≤ M_a * a z z :=
    (pow_le_pow_left₀ (mul_nonneg hα.pos.le (norm_nonneg z)) h1 2).trans
      (norm_apply_sq_le_mul_self_of_symm_nonneg hsymm hnonneg hMa z)
  rw [div_mul_eq_mul_div, div_le_iff₀ hMa_pos]; nlinarith

section WellPosed

variable [CompleteSpace Q]

/-- Saddle-point well-posedness assumptions: `aOnKer a D` and its transpose satisfy the inf–sup
condition with constant `α > 0`, and `DStar D` satisfies the inf–sup condition with constant
`β > 0`. -/
def IsSaddleWellPosed (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (α β : ℝ) : Prop :=
  (aOnKer a D).SatisfiesInfSupWith α ∧ (aOnKer a D).flip.SatisfiesInfSupWith α ∧
    (DStar D).SatisfiesInfSupWith β
/-- Definitional unfolding of `IsSaddleWellPosed`. -/
lemma isSaddleWellPosed_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (α β : ℝ) :
    IsSaddleWellPosed a D α β = ((aOnKer a D).SatisfiesInfSupWith α ∧
      (aOnKer a D).flip.SatisfiesInfSupWith α ∧ (DStar D).SatisfiesInfSupWith β) := by rfl
/-- Positivity of `α` from `IsSaddleWellPosed`. -/
lemma IsSaddleWellPosed.alpha_pos {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (h : IsSaddleWellPosed a D α β) : 0 < α := h.1.pos
/-- Positivity of `β` from `IsSaddleWellPosed`. -/
lemma IsSaddleWellPosed.beta_pos {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (h : IsSaddleWellPosed a D α β) : 0 < β := h.2.2.pos
/-- Kernel inf–sup condition for `aOnKer a D` from `IsSaddleWellPosed`. -/
lemma IsSaddleWellPosed.aOnKer_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (h : IsSaddleWellPosed a D α β) : (aOnKer a D).SatisfiesInfSupWith α := h.1
/-- Transposed kernel inf–sup condition for `(aOnKer a D).flip` from `IsSaddleWellPosed`. -/
lemma IsSaddleWellPosed.aOnKer_flip_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (h : IsSaddleWellPosed a D α β) : (aOnKer a D).flip.SatisfiesInfSupWith α := h.2.1
/-- LBB inf–sup condition for `DStar D` from `IsSaddleWellPosed`. -/
lemma IsSaddleWellPosed.DStar_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (h : IsSaddleWellPosed a D α β) : (DStar D).SatisfiesInfSupWith β := h.2.2
/-- Adjoint nondegeneracy of `aOnKer a D` follows from the transposed inf–sup condition. -/
lemma IsSaddleWellPosed.aOnKer_adjointNondegenerate {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β : ℝ} (h : IsSaddleWellPosed a D α β) : (aOnKer a D).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr h.aOnKer_flip_infSup.ker_eq_bot
/-- Adjoint nondegeneracy of `(aOnKer a D).flip` follows from the primal inf–sup condition. -/
lemma IsSaddleWellPosed.aOnKer_flip_adjointNondegenerate {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β : ℝ} (h : IsSaddleWellPosed a D α β) : (aOnKer a D).flip.IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr h.aOnKer_infSup.ker_eq_bot

omit [CompleteSpace Q] in
private lemma infSup_of_coercive_on_ker {a : V →L[ℝ] V →L[ℝ] ℝ} (D : V →L[ℝ] Q) {αt : ℝ}
    (hαt : 0 < αt) (hcoer : ∀ z ∈ kerD D, αt * ‖z‖ ^ 2 ≤ a z z) :
    (aOnKer a D).SatisfiesInfSupWith αt ∧ (aOnKer a D).flip.SatisfiesInfSupWith αt := by
  have haux (B : kerD D →L[ℝ] kerD D →L[ℝ] ℝ) (hdiag : ∀ z : kerD D, B z z = a z.1 z.1) :
      B.SatisfiesInfSupWith αt := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨hαt, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ = 0
    · rw [hz, mul_zero]; exact norm_nonneg _
    · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      have h1 : αt * ‖z‖ ^ 2 ≤ ‖B z‖ * ‖z‖ :=
        (hcoer z.1 z.2).trans <| (hdiag z).symm ▸ (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm ▸ (B z).le_opNorm z)
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hzpos
  exact ⟨haux (aOnKer a D) fun _ ↦ rfl, haux (aOnKer a D).flip fun _ ↦ rfl⟩

/-- Assumption `(A1)` together with `(DStar D).SatisfiesInfSupWith β` implies
`IsSaddleWellPosed a D αt β`. -/
theorem SatisfiesA1.isSaddleWellPosed {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β : ℝ}
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) :
    IsSaddleWellPosed a D αt β :=
  let ⟨h1, h2⟩ := infSup_of_coercive_on_ker D hA1.2.1 hA1.2.2.2
  ⟨h1, h2, hβ⟩

/-- Assumption `(A2)` together with `(DStar D).SatisfiesInfSupWith β` implies
`IsSaddleWellPosed a D αt β`. -/
theorem SatisfiesA2.isSaddleWellPosed {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β : ℝ}
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) :
    IsSaddleWellPosed a D αt β :=
  let ⟨h1, h2⟩ := infSup_of_coercive_on_ker D hA2.1 fun z _ ↦ hA2.2 z
  ⟨h1, h2, hβ⟩

end WellPosed

end Assumptions

/-! ### 3. Explicit Stability Constants -/

section Constants

/-- Decomposition constant `Φ = M_a / α` in the general case. -/
def phiGen (M_a α : ℝ) : ℝ := M_a / α
lemma phiGen_def (M_a α : ℝ) : phiGen M_a α = M_a / α := by rfl
/-- Decomposition constant `Υ = 1 + M_a / α` in the general case. -/
def upsilonGen (M_a α : ℝ) : ℝ := 1 + M_a / α
lemma upsilonGen_def (M_a α : ℝ) : upsilonGen M_a α = 1 + M_a / α := by rfl
/-- Decomposition constant `Φ = √(M_a / αt)` under `(A1)`. -/
def phiA1 (M_a αt : ℝ) : ℝ := Real.sqrt (M_a / αt)
lemma phiA1_def (M_a αt : ℝ) : phiA1 M_a αt = Real.sqrt (M_a / αt) := by rfl
/-- Decomposition constant `Υ = 1 + √(M_a / αt)` under `(A1)`. -/
def upsilonA1 (M_a αt : ℝ) : ℝ := 1 + Real.sqrt (M_a / αt)
lemma upsilonA1_def (M_a αt : ℝ) : upsilonA1 M_a αt = 1 + Real.sqrt (M_a / αt) := by rfl
/-- Decomposition constant `Φ = M_a / αt` under `(A2)`. -/
def phiA2 (M_a αt : ℝ) : ℝ := M_a / αt
lemma phiA2_def (M_a αt : ℝ) : phiA2 M_a αt = M_a / αt := by rfl
/-- Decomposition constant `Υ = M_a / αt` under `(A2)`. -/
def upsilonA2 (M_a αt : ℝ) : ℝ := M_a / αt
lemma upsilonA2_def (M_a αt : ℝ) : upsilonA2 M_a αt = M_a / αt := by rfl
/-- Decomposition constant `Υ = √(M_a / αt)` under `(A3)`. -/
def upsilonA3 (M_a αt : ℝ) : ℝ := Real.sqrt (M_a / αt)
lemma upsilonA3_def (M_a αt : ℝ) : upsilonA3 M_a αt = Real.sqrt (M_a / αt) := by rfl
/-- Upper penalty threshold `ε₀ = (1 / M_a) * (β / Υ)²` for the general case. -/
def eps0Gen (M_a α β : ℝ) : ℝ := (1 / M_a) * (β / upsilonGen M_a α) ^ 2
lemma eps0Gen_def (M_a α β : ℝ) :
    eps0Gen M_a α β = (1 / M_a) * (β / upsilonGen M_a α) ^ 2 := by rfl

/-- Stability constant `C^{[1]}` in the general case. -/
def c1Gen (α : ℝ) : ℝ := 1 / α
lemma c1Gen_def (α : ℝ) : c1Gen α = 1 / α := by rfl
/-- Stability constant `C^{[2]}` in the general case. -/
def c2Gen (M_a α β ε : ℝ) : ℝ :=
  (upsilonGen M_a α ^ 2 / β ^ 2) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε))
lemma c2Gen_def (M_a α β ε : ℝ) :
    c2Gen M_a α β ε =
      (upsilonGen M_a α ^ 2 / β ^ 2) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε)) := by rfl
/-- Stability constant `C^{[3]}` in the general case. -/
def c3Gen (M_a α β ε : ℝ) : ℝ :=
  (upsilonGen M_a α / β) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε))
lemma c3Gen_def (M_a α β ε : ℝ) :
    c3Gen M_a α β ε =
      (upsilonGen M_a α / β) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε)) := by rfl
/-- Stability constant `C^{[4]}` in the general case. -/
def c4Gen (M_a α β ε : ℝ) : ℝ :=
  (M_a * upsilonGen M_a α / β ^ 2) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε))
lemma c4Gen_def (M_a α β ε : ℝ) :
    c4Gen M_a α β ε =
      (M_a * upsilonGen M_a α / β ^ 2) * (eps0Gen M_a α β / (eps0Gen M_a α β - ε)) := by rfl

/-- Stability constant `C^{[1]}` under `(A1)`, `(A2)`, and `(A3)`. -/
def c1A1 (αt : ℝ) : ℝ := 1 / αt
lemma c1A1_def (αt : ℝ) : c1A1 αt = 1 / αt := by rfl
/-- Stability constant `C^{[2]}` under `(A1)`. -/
def c2A1 (M_a αt β : ℝ) : ℝ := upsilonA1 M_a αt ^ 2 / β ^ 2
lemma c2A1_def (M_a αt β : ℝ) : c2A1 M_a αt β = upsilonA1 M_a αt ^ 2 / β ^ 2 := by rfl
/-- Stability constant `C^{[3]}` under `(A1)`. -/
def c3A1 (M_a αt β : ℝ) : ℝ := upsilonA1 M_a αt / β
lemma c3A1_def (M_a αt β : ℝ) : c3A1 M_a αt β = upsilonA1 M_a αt / β := by rfl
/-- Stability constant `C^{[4]}` under `(A1)` and `(A3)`. -/
def c4A1 (M_a β ε : ℝ) : ℝ := M_a / (ε * M_a + β ^ 2)
lemma c4A1_def (M_a β ε : ℝ) : c4A1 M_a β ε = M_a / (ε * M_a + β ^ 2) := by rfl

/-- Stability constant `C^{[2]}` under `(A2)`. -/
def c2A2 (M_a αt β ε : ℝ) : ℝ :=
  upsilonA2 M_a αt ^ 3 / (ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2)
lemma c2A2_def (M_a αt β ε : ℝ) :
    c2A2 M_a αt β ε = upsilonA2 M_a αt ^ 3 / (ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2) := by rfl
/-- Stability constant `C^{[3]}` under `(A2)`. -/
def c3A2 (M_a αt β M_D ε : ℝ) : ℝ :=
  upsilonA2 M_a αt * M_D /
    Real.sqrt ((ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2))
lemma c3A2_def (M_a αt β M_D ε : ℝ) :
    c3A2 M_a αt β M_D ε =
      upsilonA2 M_a αt * M_D /
        Real.sqrt ((ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2)) := by rfl
/-- Stability constant `C^{[4]}` under `(A2)`. -/
def c4A2 (M_a αt β ε : ℝ) : ℝ :=
  M_a * upsilonA2 M_a αt / (ε * M_a * upsilonA2 M_a αt + β ^ 2)
lemma c4A2_def (M_a αt β ε : ℝ) :
    c4A2 M_a αt β ε = M_a * upsilonA2 M_a αt / (ε * M_a * upsilonA2 M_a αt + β ^ 2) := by rfl
/-- Stability constant `C^{[2]}` under `(A3)`. -/
def c2A3 (M_a αt β ε : ℝ) : ℝ := upsilonA3 M_a αt ^ 2 / (ε * M_a + β ^ 2)
lemma c2A3_def (M_a αt β ε : ℝ) :
    c2A3 M_a αt β ε = upsilonA3 M_a αt ^ 2 / (ε * M_a + β ^ 2) := by rfl
/-- Stability constant `C^{[3]}` under `(A3)`. -/
def c3A3 (M_a αt β M_D ε : ℝ) : ℝ :=
  upsilonA3 M_a αt * M_D /
    Real.sqrt ((ε * αt * upsilonA3 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2))
lemma c3A3_def (M_a αt β M_D ε : ℝ) :
    c3A3 M_a αt β M_D ε =
      upsilonA3 M_a αt * M_D /
        Real.sqrt ((ε * αt * upsilonA3 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2)) := by rfl

/-- Positivity of `upsilonGen M_a α` for `0 ≤ M_a` and `0 < α`. -/
lemma upsilonGen_pos {M_a α : ℝ} (hMa : 0 ≤ M_a) (hα : 0 < α) : 0 < upsilonGen M_a α := by
  rw [upsilonGen_def]; positivity
/-- Positivity of `upsilonA1 M_a αt`. -/
lemma upsilonA1_pos (M_a αt : ℝ) : 0 < upsilonA1 M_a αt := by
  rw [upsilonA1_def]; linarith [Real.sqrt_nonneg (M_a / αt)]
/-- Positivity of `upsilonA2 M_a αt` for `0 < M_a` and `0 < αt`. -/
lemma upsilonA2_pos {M_a αt : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) : 0 < upsilonA2 M_a αt := by
  rw [upsilonA2_def]; positivity
/-- Positivity of `upsilonA3 M_a αt` for `0 < M_a` and `0 < αt`. -/
lemma upsilonA3_pos {M_a αt : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) : 0 < upsilonA3 M_a αt := by
  rw [upsilonA3_def]; exact Real.sqrt_pos.mpr (div_pos hMa hαt)
/-- Positivity of `eps0Gen M_a α β` for `0 < M_a`, `0 < α`, and `0 < β`. -/
lemma eps0Gen_pos {M_a α β : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β) :
    0 < eps0Gen M_a α β := by
  rw [eps0Gen_def]; have hυ := upsilonGen_pos hMa.le hα; positivity

/-- Positivity of `c2Gen M_a α β ε` when `ε < eps0Gen M_a α β`. -/
lemma c2Gen_pos {M_a α β ε : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hε : ε < eps0Gen M_a α β) : 0 < c2Gen M_a α β ε := by
  rw [c2Gen_def]
  have hυ := upsilonGen_pos hMa.le hα; have hε0 := eps0Gen_pos hMa hα hβ
  have hsub : 0 < eps0Gen M_a α β - ε := sub_pos.mpr hε; positivity
/-- Positivity of `c3Gen M_a α β ε` when `ε < eps0Gen M_a α β`. -/
lemma c3Gen_pos {M_a α β ε : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hε : ε < eps0Gen M_a α β) : 0 < c3Gen M_a α β ε := by
  rw [c3Gen_def]
  have hυ := upsilonGen_pos hMa.le hα; have hε0 := eps0Gen_pos hMa hα hβ
  have hsub : 0 < eps0Gen M_a α β - ε := sub_pos.mpr hε; positivity
/-- Positivity of `c4Gen M_a α β ε` when `ε < eps0Gen M_a α β`. -/
lemma c4Gen_pos {M_a α β ε : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hε : ε < eps0Gen M_a α β) : 0 < c4Gen M_a α β ε := by
  rw [c4Gen_def]
  have hυ := upsilonGen_pos hMa.le hα; have hε0 := eps0Gen_pos hMa hα hβ
  have hsub : 0 < eps0Gen M_a α β - ε := sub_pos.mpr hε; positivity

/-- Positivity of `c2A1 M_a αt β` for `0 < β`. -/
lemma c2A1_pos (M_a αt : ℝ) {β : ℝ} (hβ : 0 < β) : 0 < c2A1 M_a αt β := by
  rw [c2A1_def]; have hυ := upsilonA1_pos M_a αt; positivity
/-- Positivity of `c3A1 M_a αt β` for `0 < β`. -/
lemma c3A1_pos (M_a αt : ℝ) {β : ℝ} (hβ : 0 < β) : 0 < c3A1 M_a αt β := by
  rw [c3A1_def]; have hυ := upsilonA1_pos M_a αt; positivity
/-- Positivity of `c4A1 M_a β ε` for `0 < M_a`, `0 < β`, and `0 ≤ ε`. -/
lemma c4A1_pos {M_a β ε : ℝ} (hMa : 0 < M_a) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 < c4A1 M_a β ε := by rw [c4A1_def]; positivity
/-- Positivity of `c2A2 M_a αt β ε` for `0 < M_a`, `0 < αt`, `0 < β`, and `0 ≤ ε`. -/
lemma c2A2_pos {M_a αt β ε : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 < c2A2 M_a αt β ε := by rw [c2A2_def]; have hυ := upsilonA2_pos hMa hαt; positivity
/-- Positivity of `c3A2 M_a αt β M_D ε` for positive parameters and `0 ≤ ε`. -/
lemma c3A2_pos {M_a αt β M_D ε : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β)
    (hMD : 0 < M_D) (hε : 0 ≤ ε) : 0 < c3A2 M_a αt β M_D ε := by
  rw [c3A2_def]; have hυ := upsilonA2_pos hMa hαt
  have hden : 0 < (ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2) := by positivity
  exact div_pos (mul_pos hυ hMD) (Real.sqrt_pos.mpr hden)
/-- Positivity of `c4A2 M_a αt β ε` for `0 < M_a`, `0 < αt`, `0 < β`, and `0 ≤ ε`. -/
lemma c4A2_pos {M_a αt β ε : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 < c4A2 M_a αt β ε := by rw [c4A2_def]; have hυ := upsilonA2_pos hMa hαt; positivity
/-- Positivity of `c2A3 M_a αt β ε` for `0 < M_a`, `0 < αt`, `0 < β`, and `0 ≤ ε`. -/
lemma c2A3_pos {M_a αt β ε : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 < c2A3 M_a αt β ε := by rw [c2A3_def]; have hυ := upsilonA3_pos hMa hαt; positivity
/-- Positivity of `c3A3 M_a αt β M_D ε` for positive parameters and `0 ≤ ε`. -/
lemma c3A3_pos {M_a αt β M_D ε : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β)
    (hMD : 0 < M_D) (hε : 0 ≤ ε) : 0 < c3A3 M_a αt β M_D ε := by
  rw [c3A3_def]; have hυ := upsilonA3_pos hMa hαt
  have hden : 0 < (ε * αt * upsilonA3 M_a αt ^ 2 + β ^ 2) * (ε * αt + M_D ^ 2) := by positivity
  exact div_pos (mul_pos hυ hMD) (Real.sqrt_pos.mpr hden)

/-- Reciprocal formula `(eps0Gen M_a α β)⁻¹ = M_a * (upsilonGen M_a α / β) ^ 2`. -/
lemma inv_eps0Gen (M_a α β : ℝ) :
    (eps0Gen M_a α β)⁻¹ = M_a * (upsilonGen M_a α / β) ^ 2 := by
  rw [eps0Gen_def, mul_inv, one_div, inv_inv, ← inv_pow, inv_div]

/-- Combined stability constant `c23 M_D C2 C3 = min (M_D * C2) C3`. -/
def c23 (M_D C2 C3 : ℝ) : ℝ := min (M_D * C2) C3
lemma c23_def (M_D C2 C3 : ℝ) : c23 M_D C2 C3 = min (M_D * C2) C3 := by rfl
/-- Positivity of `c23 M_D C2 C3` for positive `M_D`, `C2`, and `C3`. -/
lemma c23_pos {M_D C2 C3 : ℝ} (hMD : 0 < M_D) (hC2 : 0 < C2) (hC3 : 0 < C3) :
    0 < c23 M_D C2 C3 := by rw [c23_def]; exact lt_min (mul_pos hMD hC2) hC3
/-- Threshold `ρ₀ = (1 / ε₀) * (1 + 1 / Υ)` for geometric convergence in the general case. -/
def rho0 (M_a α β : ℝ) : ℝ := (1 / eps0Gen M_a α β) * (1 + 1 / upsilonGen M_a α)
lemma rho0_def (M_a α β : ℝ) :
    rho0 M_a α β = (1 / eps0Gen M_a α β) * (1 + 1 / upsilonGen M_a α) := by rfl
/-- Explicit rational formula for `rho0 M_a α β` when `0 < M_a`, `0 < α`, and `0 < β`. -/
theorem rho0_eq_explicit {M_a α β : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β) :
    rho0 M_a α β = (M_a + α) * (M_a + 2 * α) * M_a / (α ^ 2 * β ^ 2) := by
  have h1 := hMa.ne'; have h2 := hα.ne'; have h3 := hβ.ne'; have h4 := (add_pos hα hMa).ne'
  rw [rho0_def, eps0Gen_def, upsilonGen_def]; field_simp; ring
/-- Positivity of `rho0 M_a α β` for `0 < M_a`, `0 < α`, and `0 < β`. -/
lemma rho0_pos {M_a α β : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β) : 0 < rho0 M_a α β := by
  rw [rho0_eq_explicit hMa hα hβ]; positivity
/-- Strict inequality `1 / eps0Gen M_a α β < rho0 M_a α β` for positive parameters. -/
theorem one_div_eps0Gen_lt_rho0 {M_a α β : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β) :
    1 / eps0Gen M_a α β < rho0 M_a α β := by
  rw [rho0_def]
  nlinarith [one_div_pos.mpr (eps0Gen_pos hMa hα hβ), one_div_pos.mpr (upsilonGen_pos hMa.le hα)]
/-- Geometric convergence rate `1 / (Υ * (ρ * ε₀ - 1))` in the general case. -/
def convRateGen (M_a α β ρ : ℝ) : ℝ := 1 / (upsilonGen M_a α * (ρ * eps0Gen M_a α β - 1))
lemma convRateGen_def (M_a α β ρ : ℝ) :
    convRateGen M_a α β ρ = 1 / (upsilonGen M_a α * (ρ * eps0Gen M_a α β - 1)) := by rfl

end Constants

/-! ### 4. Saddle-Point and Penalized Solution Predicates and Projected Operator -/

section Solutions

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Variational solution predicate for the linear saddle-point problem:
`a u v + ⟪D v, p⟫_ℝ = F v` (`∀ v : V`) and `⟪D u, q⟫_ℝ = G q` (`∀ q : Q`). -/
def IsSaddleSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) : Prop :=
  (∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧ (∀ q : Q, ⟪D u, q⟫_ℝ = G q)
/-- Definitional unfolding of `IsSaddleSolution`. -/
lemma isSaddleSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) : IsSaddleSolution a D F G u p =
      ((∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧ (∀ q : Q, ⟪D u, q⟫_ℝ = G q)) := by rfl

/-- Variational solution predicate for the penalized saddle-point problem with parameter `ε`:
`a u v + ⟪D v, p⟫_ℝ = F v` (`∀ v : V`) and `⟪D u, q⟫_ℝ - ε * ⟪p, q⟫_ℝ = G q` (`∀ q : Q`). -/
def IsPenalizedSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (ε : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) : Prop :=
  (∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧ (∀ q : Q, ⟪D u, q⟫_ℝ - ε * ⟪p, q⟫_ℝ = G q)
/-- Definitional unfolding of `IsPenalizedSolution`. -/
lemma isPenalizedSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (ε : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) :
    IsPenalizedSolution a D ε F G u p = ((∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧
      (∀ q : Q, ⟪D u, q⟫_ℝ - ε * ⟪p, q⟫_ℝ = G q)) := by rfl

/-- At `ε = 0`, the penalized problem coincides with the unpenalized saddle-point problem. -/
@[simp, grind =]
theorem isPenalizedSolution_zero_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) :
    IsPenalizedSolution a D 0 F G u p ↔ IsSaddleSolution a D F G u p := by
  simp [isPenalizedSolution_def, isSaddleSolution_def]

/-- Decoupled characterization of `IsPenalizedSolution` when `ε ≠ 0`. -/
theorem isPenalizedSolution_iff_decoupled [CompleteSpace Q] {a : V →L[ℝ] V →L[ℝ] ℝ}
    {D : V →L[ℝ] Q} {ε : ℝ} (hε : ε ≠ 0) (F : StrongDual ℝ V) (G : StrongDual ℝ Q)
    (u : V) (p : Q) :
    IsPenalizedSolution a D ε F G u p ↔
      (∀ v : V, penalizedForm a D ε u v = F v + ε⁻¹ * G (D v)) ∧
        p = ε⁻¹ • (D u - (InnerProductSpace.toDual ℝ Q).symm G) := by
  let rG : Q := (InnerProductSpace.toDual ℝ Q).symm G
  have hrG (q : Q) : ⟪rG, q⟫_ℝ = G q := InnerProductSpace.toDual_symm_apply
  have hrG' (q : Q) : ⟪q, rG⟫_ℝ = G q := by rw [real_inner_comm]; exact hrG q
  have hp_inner (hp : p = ε⁻¹ • (D u - rG)) (v : V) :
      ⟪D v, p⟫_ℝ = ε⁻¹ * (⟪D u, D v⟫_ℝ - G (D v)) := by
    rw [hp, inner_smul_right, inner_sub_right, real_inner_comm (D v) (D u), hrG' (D v)]
  rw [isPenalizedSolution_def]; constructor
  · rintro ⟨h1, h2⟩
    have hp : p = ε⁻¹ • (D u - rG) := by
      have hdiff (q : Q) : ⟪D u - rG - ε • p, q⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_sub_left, inner_smul_left, hrG q]
        simp only [conj_trivial]; linarith [h2 q]
      have heq : ε • p = D u - rG := (sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))).symm
      rw [← heq, smul_smul, inv_mul_cancel₀ hε, one_smul]
    exact ⟨fun v ↦ by rw [penalizedForm_apply]; linarith [h1 v, hp_inner hp v], hp⟩
  · rintro ⟨h1, hp⟩
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · have hv := h1 v; rw [penalizedForm_apply] at hv; linarith [hp_inner hp v]
    · have hinner : ⟪p, q⟫_ℝ = ε⁻¹ * (⟪D u, q⟫_ℝ - G q) := by
        rw [hp, inner_smul_left, inner_sub_left]
        change starRingEnd ℝ ε⁻¹ * (⟪D u, q⟫_ℝ - ⟪rG, q⟫_ℝ) = _; rw [conj_trivial, hrG q]
      rw [hinner, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]; ring

/-- Projected constraint operator `D_{Q_X} = P_{Q_X} ∘ D : V →L[ℝ] Q_X` for a closed subspace
`Q_X : Submodule ℝ Q`. -/
def projectedOperator (D : V →L[ℝ] Q) (Q_X : Submodule ℝ Q) [CompleteSpace Q_X] : V →L[ℝ] Q_X :=
  Q_X.orthogonalProjectionOnto.comp D
/-- Definitional unfolding of `projectedOperator`. -/
lemma projectedOperator_def (D : V →L[ℝ] Q) (Q_X : Submodule ℝ Q) [CompleteSpace Q_X] :
    projectedOperator D Q_X = Q_X.orthogonalProjectionOnto.comp D := by rfl
@[grind =]
lemma inner_projectedOperator_eq (D : V →L[ℝ] Q) (Q_X : Submodule ℝ Q) [CompleteSpace Q_X]
    (v : V) (q : Q_X) : ⟪projectedOperator D Q_X v, q⟫_ℝ = ⟪D v, (q : Q)⟫_ℝ := by
  rw [projectedOperator_def, ContinuousLinearMap.comp_apply]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right q (D v)

/-- Equivalence of the discrete saddle-point problem on `(V, Q_X)` using `D` and the
structure-preserving saddle-point problem using `projectedOperator D Q_X`. -/
theorem isSaddleSolution_projectedOperator_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (Q_X : Submodule ℝ Q) [CompleteSpace Q_X]
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q_X) (u : V) (p : Q_X) :
    IsSaddleSolution a (projectedOperator D Q_X) F G u p ↔
      (∀ v : V, a u v + ⟪D v, (p : Q)⟫_ℝ = F v) ∧
        (∀ q : Q_X, ⟪D u, (q : Q)⟫_ℝ = G q) := by
  rw [isSaddleSolution_def]; simp only [inner_projectedOperator_eq]

/-- `v ∈ kerD (projectedOperator D Q_X)` iff `D v` is orthogonal to every `q ∈ Q_X`. -/
theorem mem_kerD_projectedOperator_iff {D : V →L[ℝ] Q} {Q_X : Submodule ℝ Q} [CompleteSpace Q_X]
    {v : V} : v ∈ kerD (projectedOperator D Q_X) ↔ ∀ q : Q_X, ⟪D v, (q : Q)⟫_ℝ = 0 := by
  rw [mem_kerD_iff_inner]; simp only [inner_projectedOperator_eq]

section IterPenalty
variable [CompleteSpace Q]

/-- Canonical two-parameter iterated penalty sequence `(u^n, p^n)` with initial state `(0, 0)`. -/
def iterPenaltyPair (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) : ℕ → V × Q
  | 0 => (0, 0)
  | n + 1 =>
    let pPrev := (iterPenaltyPair a D lam rho F G n).2
    let uNext := (augmentedForm a D lam).inverse (F + lam • (G.comp D) - DStar D pPrev)
    (uNext, pPrev + rho • (D uNext - (InnerProductSpace.toDual ℝ Q).symm G))
section Explicit
variable (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam rho : ℝ)
  (F : StrongDual ℝ V) (G : StrongDual ℝ Q)
/-- Primal iterate `u^n` of the two-parameter iterated penalty method. -/
def iterPenaltyU (n : ℕ) : V := (iterPenaltyPair a D lam rho F G n).1
/-- Multiplier iterate `p^n` of the two-parameter iterated penalty method. -/
def iterPenaltyP (n : ℕ) : Q := (iterPenaltyPair a D lam rho F G n).2
lemma iterPenaltyPair_zero_def : iterPenaltyPair a D lam rho F G 0 = (0, 0) := by rfl
lemma iterPenaltyPair_succ_def (n : ℕ) : iterPenaltyPair a D lam rho F G (n + 1) =
    (let pPrev := (iterPenaltyPair a D lam rho F G n).2
     let uNext := (augmentedForm a D lam).inverse (F + lam • (G.comp D) - DStar D pPrev)
     (uNext, pPrev + rho • (D uNext - (InnerProductSpace.toDual ℝ Q).symm G))) := by rfl
lemma iterPenaltyU_def (n : ℕ) :
    iterPenaltyU a D lam rho F G n = (iterPenaltyPair a D lam rho F G n).1 := by rfl
lemma iterPenaltyP_def (n : ℕ) :
    iterPenaltyP a D lam rho F G n = (iterPenaltyPair a D lam rho F G n).2 := by rfl
end Explicit
variable {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam rho : ℝ}
  {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
@[simp] lemma iterPenaltyU_zero : iterPenaltyU a D lam rho F G 0 = 0 := by rfl
@[simp] lemma iterPenaltyP_zero : iterPenaltyP a D lam rho F G 0 = 0 := by rfl
@[simp] lemma iterPenaltyU_succ (n : ℕ) : iterPenaltyU a D lam rho F G (n + 1) =
    (augmentedForm a D lam).inverse
      (F + lam • (G.comp D) - DStar D (iterPenaltyP a D lam rho F G n)) := by rfl
@[simp] lemma iterPenaltyP_succ (n : ℕ) : iterPenaltyP a D lam rho F G (n + 1) =
    iterPenaltyP a D lam rho F G n + rho •
      (D (iterPenaltyU a D lam rho F G (n + 1)) - (InnerProductSpace.toDual ℝ Q).symm G) := by rfl

/-- Variational characterization of `iterPenaltyU` at `n + 1` when `augmentedForm` is invertible. -/
theorem augmentedForm_iterPenaltyU_succ (hinv : (augmentedForm a D lam).IsInvertible) (n : ℕ)
    (v : V) : augmentedForm a D lam (iterPenaltyU a D lam rho F G (n + 1)) v =
      F v + lam * G (D v) - ⟪D v, iterPenaltyP a D lam rho F G n⟫_ℝ := by
  rw [iterPenaltyU_succ, hinv.self_apply_inverse]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    DStar_apply]
/-- Uniqueness characterization of `iterPenaltyU` at `n + 1` when `augmentedForm` is invertible. -/
theorem eq_iterPenaltyU_succ_of_augmentedForm (hinv : (augmentedForm a D lam).IsInvertible)
    {n : ℕ} {u : V} (hu : ∀ v : V, augmentedForm a D lam u v =
      F v + lam * G (D v) - ⟪D v, iterPenaltyP a D lam rho F G n⟫_ℝ) :
    u = iterPenaltyU a D lam rho F G (n + 1) :=
  hinv.injective <| ContinuousLinearMap.ext fun v ↦
    (hu v).trans (augmentedForm_iterPenaltyU_succ hinv n v).symm

end IterPenalty

end Solutions

/-! ### 5. Appendix A.1 Auxiliary Results -/

section AuxiliaryNormed

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Lower bound `β * ‖q‖ ≤ ‖DStar D q‖` from `(DStar D).SatisfiesInfSupWith β`. -/
theorem beta_mul_norm_le_norm_DStar [CompleteSpace Q] {D : V →L[ℝ] Q} {β : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) (q : Q) :
    β * ‖q‖ ≤ ‖DStar D q‖ := hβ.mul_norm_le q

/-- Lower bound `(1 / M_D) * ‖D v‖ ≤ ‖v‖` whenever `0 < M_D` and `‖D‖ ≤ M_D`. -/
lemma inv_MD_mul_norm_D_le {D : V →L[ℝ] Q} {M_D : ℝ} (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (v : V) : (1 / M_D) * ‖D v‖ ≤ ‖v‖ := by
  rw [one_div_mul_eq_div, div_le_iff₀ hMD_pos]
  calc ‖D v‖ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
    _ ≤ M_D * ‖v‖ := mul_le_mul_of_nonneg_right hMD (norm_nonneg v)
    _ = ‖v‖ * M_D := mul_comm _ _

/-- Disjointness `kerD D ⊓ leftAOrth a D = ⊥` under the primal kernel inf–sup condition. -/
theorem kerD_inf_leftAOrth_eq_bot {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α : ℝ}
    (hα : (aOnKer a D).SatisfiesInfSupWith α) :
    kerD D ⊓ leftAOrth a D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u ⟨hu_ker, hu_orth⟩
  have hker : (⟨u, hu_ker⟩ : kerD D) ∈ (aOnKer a D).ker := by
    rw [LinearMap.mem_ker]; ext w; exact (mem_leftAOrth_iff.mp hu_orth) w.1 w.2
  exact congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hα.ker_eq_bot ⟨u, hu_ker⟩ hker)

/-- Disjointness `kerD D ⊓ rightAOrth a D = ⊥` under the transposed kernel inf–sup condition. -/
theorem kerD_inf_rightAOrth_eq_bot {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α : ℝ}
    (hα : (aOnKer a D).flip.SatisfiesInfSupWith α) :
    kerD D ⊓ rightAOrth a D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u ⟨hu_ker, hu_orth⟩
  have hker : (⟨u, hu_ker⟩ : kerD D) ∈ (aOnKer a D).flip.ker := by
    rw [LinearMap.mem_ker]; ext w; exact (mem_rightAOrth_iff.mp hu_orth) w.1 w.2
  exact congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hα.ker_eq_bot ⟨u, hu_ker⟩ hker)

/-- Interchange identity: if `zt ∈ leftAOrth a D` and `zh ∈ rightAOrth a D` have `D zt = D zh`,
then `a zt zt = a zt zh` and `a zt zh = a zh zh`. -/
theorem apply_eq_of_D_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {zt zh : V} (hzt : zt ∈ leftAOrth a D) (hzh : zh ∈ rightAOrth a D) (hD : D zt = D zh) :
    a zt zt = a zt zh ∧ a zt zh = a zh zh := by
  have hdiff : zt - zh ∈ kerD D := by rw [mem_kerD_iff, map_sub, hD, sub_self]
  have h1 : a zt (zt - zh) = 0 := (mem_leftAOrth_iff.mp hzt) (zt - zh) hdiff
  have h2 : a (zt - zh) zh = 0 := (mem_rightAOrth_iff.mp hzh) (zt - zh) hdiff
  rw [map_sub] at h1; rw [map_sub, sub_apply] at h2
  exact ⟨by linarith, by linarith⟩

/-- Interchange identity for `penalizedForm a D ε`. -/
theorem penalizedForm_apply_eq_of_D_eq [CompleteSpace Q] {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (ε : ℝ) {zt zh : V} (hzt : zt ∈ leftAOrth a D) (hzh : zh ∈ rightAOrth a D)
    (hD : D zt = D zh) :
    penalizedForm a D ε zt zt = penalizedForm a D ε zt zh ∧
      penalizedForm a D ε zt zh = penalizedForm a D ε zh zh := by
  obtain ⟨h1, h2⟩ := apply_eq_of_D_eq hzt hzh hD
  simp only [penalizedForm_apply, hD]; exact ⟨by linarith, by linarith⟩

private lemma sq_norm_le_sq_D_of_le {D : V →L[ℝ] Q} {Υ β : ℝ} (hΥ : 0 < Υ) (hβ : 0 < β)
    {z : V} (hz : ‖z‖ ≤ (Υ / β) * ‖D z‖) :
    (β / Υ) ^ 2 * ‖z‖ ^ 2 ≤ ‖D z‖ ^ 2 := by
  have hmul : (β / Υ) * ‖z‖ ≤ ‖D z‖ := by
    have h := mul_le_mul_of_nonneg_left hz (div_nonneg hβ.le hΥ.le)
    have hcancel : (β / Υ) * (Υ / β) = 1 := by field_simp [hβ.ne', hΥ.ne']
    rwa [← mul_assoc, hcancel, one_mul] at h
  simpa [mul_pow] using
    pow_le_pow_left₀ (mul_nonneg (div_nonneg hβ.le hΥ.le) (norm_nonneg z)) hmul 2

/-- Energy-seminorm and norm stability bounds for the `leftAOrth` decomposition under `(A1)`. -/
theorem decomp_leftAOrth_bounds_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    {u z zt : V} (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    energyNorm a z ≤ energyNorm a u ∧ energyNorm a zt ≤ energyNorm a u ∧
      ‖z‖ ≤ phiA1 M_a αt * ‖u‖ ∧ ‖zt‖ ≤ upsilonA1 M_a αt * ‖u‖ := by
  obtain ⟨hsymm, hαt, hnonneg, hcoer⟩ := hA1
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  have hztz : a zt z = 0 := (mem_leftAOrth_iff.mp hzt) z hz
  have hazz : a z z = a u z := by rw [hu, map_add, add_apply, hztz, add_zero]
  have haztzt : a zt zt = a zt u := by rw [hu, map_add, hztz, zero_add]
  have he_z : energyNorm a z ≤ energyNorm a u := by
    have hcs := sq_apply_le_mul_self_of_symm_nonneg hsymm hnonneg u z
    rw [← hazz] at hcs
    refine Real.sqrt_le_sqrt ?_
    by_cases h0 : a z z = 0
    · rw [h0]; exact hnonneg u
    · have hpos : 0 < a z z := lt_of_le_of_ne (hnonneg z) (Ne.symm h0)
      nlinarith
  have he_zt : energyNorm a zt ≤ energyNorm a u := by
    have hcs := sq_apply_le_mul_self_of_symm_nonneg hsymm hnonneg zt u
    rw [← haztzt] at hcs
    refine Real.sqrt_le_sqrt ?_
    by_cases h0 : a zt zt = 0
    · rw [h0]; exact hnonneg u
    · have hpos : 0 < a zt zt := lt_of_le_of_ne (hnonneg zt) (Ne.symm h0)
      nlinarith
  have hz_le : ‖z‖ ≤ phiA1 M_a αt * ‖u‖ := by
    have h1 : αt * ‖z‖ ^ 2 ≤ M_a * ‖u‖ ^ 2 := by
      calc αt * ‖z‖ ^ 2 ≤ a z z := hcoer z hz
        _ = energyNorm a z ^ 2 := (energyNorm_sq (hnonneg z)).symm
        _ ≤ energyNorm a u ^ 2 := pow_le_pow_left₀ (energyNorm_nonneg a z) he_z 2
        _ = a u u := energyNorm_sq (hnonneg u)
        _ ≤ M_a * ‖u‖ ^ 2 := apply_self_le_mul_norm_sq hMa u
    have hsq : ‖z‖ ^ 2 ≤ (M_a / αt) * ‖u‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαt]; linarith
    rw [phiA1_def, ← Real.sqrt_sq (norm_nonneg z)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (div_nonneg hMa_nn hαt.le), Real.sqrt_sq (norm_nonneg u)])
  have hzt_le : ‖zt‖ ≤ upsilonA1 M_a αt * ‖u‖ := by
    calc ‖zt‖ = ‖u - z‖ := by rw [eq_sub_of_add_eq' hu.symm]
      _ ≤ ‖u‖ + ‖z‖ := norm_sub_le u z
      _ ≤ ‖u‖ + phiA1 M_a αt * ‖u‖ := add_le_add_right hz_le ‖u‖
      _ = upsilonA1 M_a αt * ‖u‖ := by rw [phiA1_def, upsilonA1_def]; ring
  exact ⟨he_z, he_zt, hz_le, hzt_le⟩
/-- Energy-seminorm and norm stability bounds for the `rightAOrth` decomposition under `(A1)`. -/
theorem decomp_rightAOrth_bounds_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a αt : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt) {u z zh : V} (hz : z ∈ kerD D)
    (hzh : zh ∈ rightAOrth a D) (hu : u = z + zh) :
    energyNorm a z ≤ energyNorm a u ∧ energyNorm a zh ≤ energyNorm a u ∧
      ‖z‖ ≤ phiA1 M_a αt * ‖u‖ ∧ ‖zh‖ ≤ upsilonA1 M_a αt * ‖u‖ :=
  decomp_leftAOrth_bounds_A1 hMa hA1 hz (by rwa [leftAOrth_eq_rightAOrth_of_symm hA1.1]) hu

private lemma coercive_orth_bound {a : V →L[ℝ] V →L[ℝ] ℝ} {M_a αt : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt) {u w : V}
    (hw_eq : a w w = a u w ∨ a w w = a w u) : ‖w‖ ≤ (M_a / αt) * ‖u‖ := by
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]
    exact mul_nonneg (div_nonneg ((norm_nonneg a).trans hMa) hA2.1.le) (norm_nonneg u)
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have h1 : αt * ‖w‖ ^ 2 ≤ M_a * ‖u‖ * ‖w‖ := by
      rcases hw_eq with h | h
      · calc αt * ‖w‖ ^ 2 ≤ a w w := hA2.2 w
          _ = a u w := h
          _ ≤ ‖a u w‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self _
          _ ≤ ‖a‖ * ‖u‖ * ‖w‖ := a.le_opNorm₂ u w
          _ ≤ M_a * ‖u‖ * ‖w‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMa (norm_nonneg u)) (norm_nonneg w)
      · calc αt * ‖w‖ ^ 2 ≤ a w w := hA2.2 w
          _ = a w u := h
          _ ≤ ‖a w u‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self _
          _ ≤ ‖a‖ * ‖w‖ * ‖u‖ := a.le_opNorm₂ w u
          _ ≤ M_a * ‖w‖ * ‖u‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMa (norm_nonneg w)) (norm_nonneg u)
          _ = M_a * ‖u‖ * ‖w‖ := by ring
    have h2 : αt * ‖w‖ ≤ M_a * ‖u‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hwpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hA2.1]; linarith

/-- Stability bounds for the `leftAOrth` decomposition under `(A2)`:
`‖z‖ ≤ phiA2 M_a αt * ‖u‖` and `‖zt‖ ≤ upsilonA2 M_a αt * ‖u‖`. -/
theorem decomp_leftAOrth_bounds_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt : ℝ} (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    {u z zt : V} (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ phiA2 M_a αt * ‖u‖ ∧ ‖zt‖ ≤ upsilonA2 M_a αt * ‖u‖ := by
  have hztz : a zt z = 0 := (mem_leftAOrth_iff.mp hzt) z hz
  exact ⟨coercive_orth_bound hMa hA2 (.inl (by rw [hu, map_add, add_apply, hztz, add_zero])),
    coercive_orth_bound hMa hA2 (.inr (by rw [hu, map_add, hztz, zero_add]))⟩

/-- Stability bounds for the `rightAOrth` decomposition under `(A2)`:
`‖z‖ ≤ phiA2 M_a αt * ‖u‖` and `‖zh‖ ≤ upsilonA2 M_a αt * ‖u‖`. -/
theorem decomp_rightAOrth_bounds_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt : ℝ} (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    {u z zh : V} (hz : z ∈ kerD D) (hzh : zh ∈ rightAOrth a D) (hu : u = z + zh) :
    ‖z‖ ≤ phiA2 M_a αt * ‖u‖ ∧ ‖zh‖ ≤ upsilonA2 M_a αt * ‖u‖ := by
  have hzzh : a z zh = 0 := (mem_rightAOrth_iff.mp hzh) z hz
  exact ⟨coercive_orth_bound hMa hA2 (.inr (by rw [hu, map_add, hzzh, add_zero])),
    coercive_orth_bound hMa hA2 (.inl (by rw [hu, map_add, add_apply, hzzh, zero_add]))⟩

/-- Stability bounds for the `leftAOrth` decomposition under `(A3)`:
both components satisfy `‖·‖ ≤ upsilonA3 M_a αt * ‖u‖`. -/
theorem decomp_leftAOrth_bounds_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt : ℝ} (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    {u z zt : V} (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ upsilonA3 M_a αt * ‖u‖ ∧ ‖zt‖ ≤ upsilonA3 M_a αt * ‖u‖ := by
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  have hA1 : SatisfiesA1 a D αt := hA3.satisfiesA1
  obtain ⟨-, he_zt, hz_le, -⟩ := decomp_leftAOrth_bounds_A1 hMa hA1 hz hzt hu
  have h1 : αt * ‖zt‖ ^ 2 ≤ M_a * ‖u‖ ^ 2 := by
    calc αt * ‖zt‖ ^ 2 ≤ a zt zt := hA3.2.2 zt
      _ = energyNorm a zt ^ 2 := (energyNorm_sq (hA1.2.2.1 zt)).symm
      _ ≤ energyNorm a u ^ 2 := pow_le_pow_left₀ (energyNorm_nonneg a zt) he_zt 2
      _ = a u u := energyNorm_sq (hA1.2.2.1 u)
      _ ≤ M_a * ‖u‖ ^ 2 := apply_self_le_mul_norm_sq hMa u
  have hsq : ‖zt‖ ^ 2 ≤ (M_a / αt) * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA3.2.1]; linarith
  have hzt_le : ‖zt‖ ≤ upsilonA3 M_a αt * ‖u‖ := by
    rw [upsilonA3_def, ← Real.sqrt_sq (norm_nonneg zt)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (div_nonneg hMa_nn hA3.2.1.le), Real.sqrt_sq (norm_nonneg u)])
  exact ⟨by simpa [upsilonA3_def, phiA1_def] using hz_le, hzt_le⟩
/-- Norm stability bounds for the `rightAOrth` decomposition under `(A3)`. -/
theorem decomp_rightAOrth_bounds_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a αt : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt) {u z zh : V} (hz : z ∈ kerD D)
    (hzh : zh ∈ rightAOrth a D) (hu : u = z + zh) :
    ‖z‖ ≤ upsilonA3 M_a αt * ‖u‖ ∧ ‖zh‖ ≤ upsilonA3 M_a αt * ‖u‖ :=
  decomp_leftAOrth_bounds_A3 hMa hA3 hz (by rwa [leftAOrth_eq_rightAOrth_of_symm hA3.1]) hu

end AuxiliaryNormed

section AuxiliaryHilbert

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Existence of a bounded linear right inverse `R : Q →L[ℝ] V` to `D` with `‖R‖ ≤ β⁻¹` under
the inf–sup condition `(DStar D).SatisfiesInfSupWith β`. -/
theorem exists_rightInverse_D {D : V →L[ℝ] Q} {β : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) :
    ∃ R : Q →L[ℝ] V, (∀ q : Q, D (R q) = q) ∧ ‖R‖ ≤ β⁻¹ := by
  let S : Q →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (DStar D)
  have hS_inner (q : Q) (v : V) : ⟪S q, v⟫_ℝ = ⟪D v, q⟫_ℝ := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (DStar D q), v⟫_ℝ = ⟪D v, q⟫_ℝ
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (q : Q) : ‖S q‖ = ‖DStar D q‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map (DStar D q)
  have hS_bound (q : Q) : β * ‖(LinearMap.id : Q →ₗ[ℝ] Q) q‖ ≤ ‖S.toLinearMap q‖ := by
    simpa [hS_norm] using hβ.mul_norm_le q
  obtain ⟨R, hR_norm, -, hR_eq⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
      S.toLinearMap (LinearMap.id : Q →ₗ[ℝ] Q) hβ.pos hS_bound
  refine ⟨R, fun q ↦ ?_, hR_norm⟩
  have hinner (r : Q) : ⟪D (R q) - q, r⟫_ℝ = 0 := by
    have h1 : ⟪S r, R q⟫_ℝ = ⟪q, r⟫_ℝ := by rw [real_inner_comm]; exact hR_eq q r
    rw [inner_sub_left, ← hS_inner r (R q), h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (D (R q) - q)))

/-- Pointwise lifting bound: under `(DStar D).SatisfiesInfSupWith β`, every `q : Q` admits `v : V`
with `D v = q` and `‖v‖ ≤ β⁻¹ * ‖q‖`. -/
theorem exists_D_eq_with_norm_le {D : V →L[ℝ] Q} {β : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) (q : Q) :
    ∃ v : V, D v = q ∧ ‖v‖ ≤ β⁻¹ * ‖q‖ := by
  obtain ⟨R, hR_eq, hR_norm⟩ := exists_rightInverse_D hβ
  exact ⟨R q, hR_eq q, (R.le_opNorm q).trans (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg q))⟩

omit [CompleteSpace Q] in
/-- Surjectivity of `projectedOperator D Q_X` from an inf–sup condition on its dual adjoint. -/
theorem projectedOperator_surjective {D : V →L[ℝ] Q} {Q_X : Submodule ℝ Q} [CompleteSpace Q_X]
    {β : ℝ} (hβ : (DStar (projectedOperator D Q_X)).SatisfiesInfSupWith β) :
    Function.Surjective (projectedOperator D Q_X) := by
  obtain ⟨R, hR_eq, -⟩ := exists_rightInverse_D hβ
  exact fun q ↦ ⟨R q, hR_eq q⟩

/-- Unique direct-sum decomposition `V = kerD D ⊕ leftAOrth a D`. -/
theorem existsUnique_decomp_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) (u : V) :
    ∃! p : kerD D × leftAOrth a D, u = p.1.1 + p.2.1 := by
  obtain ⟨z, hz_eq, -⟩ := (aOnKer a D).existsUnique_of_satisfiesInfSupWith hwp.aOnKer_infSup
    hwp.aOnKer_adjointNondegenerate ((a u).comp (kerD D).subtypeL)
  have hzt_mem : u - z.1 ∈ leftAOrth a D := by
    rw [mem_leftAOrth_iff]; intro w hw
    simp only [map_sub, sub_apply]; linarith [show a z.1 w = a u w from hz_eq ⟨w, hw⟩]
  refine ⟨(z, ⟨u - z.1, hzt_mem⟩), (add_sub_cancel z.1 u).symm, fun ⟨z', zt'⟩ hu' ↦ ?_⟩
  have hdiff_orth : z'.1 - z.1 ∈ leftAOrth a D :=
    (by rw [hu']; abel : z'.1 - z.1 = (u - z.1) - zt'.1) ▸ Submodule.sub_mem _ hzt_mem zt'.2
  have hz_eq' : z' = z := Subtype.ext <| sub_eq_zero.mp <|
    (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _
      ⟨Submodule.sub_mem _ z'.2 z.2, hdiff_orth⟩
  refine Prod.ext hz_eq' (Subtype.ext ?_)
  change zt'.1 = u - z.1; rw [hu', congrArg Subtype.val hz_eq']; abel

/-- Unique direct-sum decomposition `V = kerD D ⊕ rightAOrth a D`. -/
theorem existsUnique_decomp_rightAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) (u : V) :
    ∃! p : kerD D × rightAOrth a D, u = p.1.1 + p.2.1 := by
  obtain ⟨z, hz_eq, -⟩ := (aOnKer a D).flip.existsUnique_of_satisfiesInfSupWith
    hwp.aOnKer_flip_infSup hwp.aOnKer_flip_adjointNondegenerate ((a.flip u).comp (kerD D).subtypeL)
  have hzh_mem : u - z.1 ∈ rightAOrth a D := by
    rw [mem_rightAOrth_iff]; intro w hw
    rw [map_sub]; linarith [show a w z.1 = a w u from hz_eq ⟨w, hw⟩]
  refine ⟨(z, ⟨u - z.1, hzh_mem⟩), (add_sub_cancel z.1 u).symm, fun ⟨z', zh'⟩ hu' ↦ ?_⟩
  have hdiff_orth : z'.1 - z.1 ∈ rightAOrth a D :=
    (by rw [hu']; abel : z'.1 - z.1 = (u - z.1) - zh'.1) ▸ Submodule.sub_mem _ hzh_mem zh'.2
  have hz_eq' : z' = z := Subtype.ext <| sub_eq_zero.mp <|
    (Submodule.eq_bot_iff _).mp (kerD_inf_rightAOrth_eq_bot hwp.aOnKer_flip_infSup) _
      ⟨Submodule.sub_mem _ z'.2 z.2, hdiff_orth⟩
  refine Prod.ext hz_eq' (Subtype.ext ?_)
  change zh'.1 = u - z.1; rw [hu', congrArg Subtype.val hz_eq']; abel

omit [CompleteSpace V] in
/-- Stability bounds for the `leftAOrth` decomposition in the general case:
`‖z‖ ≤ phiGen M_a α * ‖u‖` and `‖zt‖ ≤ upsilonGen M_a α * ‖u‖`. -/
theorem decomp_leftAOrth_bounds_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    {u z zt : V} (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ phiGen M_a α * ‖u‖ ∧ ‖zt‖ ≤ upsilonGen M_a α * ‖u‖ := by
  have hnorm_dual : ‖aOnKer a D ⟨z, hz⟩‖ ≤ M_a * ‖u‖ := by
    refine (aOnKer a D ⟨z, hz⟩).opNorm_le_bound
      (mul_nonneg ((norm_nonneg a).trans hMa) (norm_nonneg u)) fun w ↦ ?_
    have h_eq : aOnKer a D ⟨z, hz⟩ w = a u w.1 := by
      change a z w.1 = a u w.1
      rw [hu, map_add, add_apply, (mem_leftAOrth_iff.mp hzt) w.1 w.2, add_zero]
    rw [h_eq]
    exact (a.le_opNorm₂ u w.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMa (norm_nonneg u)) (norm_nonneg w))
  have hz_le : ‖z‖ ≤ phiGen M_a α * ‖u‖ := by
    have h1 : α * ‖z‖ ≤ M_a * ‖u‖ := (hwp.aOnKer_infSup.mul_norm_le ⟨z, hz⟩).trans hnorm_dual
    rw [phiGen_def, div_mul_eq_mul_div, le_div_iff₀ hwp.alpha_pos]; linarith
  have hzt_le : ‖zt‖ ≤ upsilonGen M_a α * ‖u‖ := by
    calc ‖zt‖ = ‖u - z‖ := by rw [eq_sub_of_add_eq' hu.symm]
      _ ≤ ‖u‖ + phiGen M_a α * ‖u‖ := (norm_sub_le u z).trans (add_le_add_right hz_le ‖u‖)
      _ = upsilonGen M_a α * ‖u‖ := by rw [phiGen_def, upsilonGen_def]; ring
  exact ⟨hz_le, hzt_le⟩

omit [CompleteSpace V] in
/-- Stability bounds for the `rightAOrth` decomposition in the general case:
`‖z‖ ≤ phiGen M_a α * ‖u‖` and `‖zh‖ ≤ upsilonGen M_a α * ‖u‖`. -/
theorem decomp_rightAOrth_bounds_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    {u z zh : V} (hz : z ∈ kerD D) (hzh : zh ∈ rightAOrth a D) (hu : u = z + zh) :
    ‖z‖ ≤ phiGen M_a α * ‖u‖ ∧ ‖zh‖ ≤ upsilonGen M_a α * ‖u‖ := by
  have hnorm_dual : ‖(aOnKer a D).flip ⟨z, hz⟩‖ ≤ M_a * ‖u‖ := by
    refine ((aOnKer a D).flip ⟨z, hz⟩).opNorm_le_bound
      (mul_nonneg ((norm_nonneg a).trans hMa) (norm_nonneg u)) fun w ↦ ?_
    have h_eq : (aOnKer a D).flip ⟨z, hz⟩ w = a w.1 u := by
      change a w.1 z = a w.1 u
      rw [hu, map_add, (mem_rightAOrth_iff.mp hzh) w.1 w.2, add_zero]
    rw [h_eq]
    calc ‖a w.1 u‖ ≤ ‖a‖ * ‖w.1‖ * ‖u‖ := a.le_opNorm₂ w.1 u
      _ ≤ M_a * ‖w‖ * ‖u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMa (norm_nonneg w)) (norm_nonneg u)
      _ = M_a * ‖u‖ * ‖w‖ := by ring
  have hz_le : ‖z‖ ≤ phiGen M_a α * ‖u‖ := by
    have h1 : α * ‖z‖ ≤ M_a * ‖u‖ := (hwp.aOnKer_flip_infSup.mul_norm_le ⟨z, hz⟩).trans hnorm_dual
    rw [phiGen_def, div_mul_eq_mul_div, le_div_iff₀ hwp.alpha_pos]; linarith
  have hzh_le : ‖zh‖ ≤ upsilonGen M_a α * ‖u‖ := by
    calc ‖zh‖ = ‖u - z‖ := by rw [eq_sub_of_add_eq' hu.symm]
      _ ≤ ‖u‖ + phiGen M_a α * ‖u‖ := (norm_sub_le u z).trans (add_le_add_right hz_le ‖u‖)
      _ = upsilonGen M_a α * ‖u‖ := by rw [phiGen_def, upsilonGen_def]; ring
  exact ⟨hz_le, hzh_le⟩

/-- Bijectivity of `D` restricted to `leftAOrth a D`. -/
theorem D_bijective_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) :
    Function.Bijective (D.comp (leftAOrth a D).subtypeL) := by
  refine ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp ?_, fun q ↦ ?_⟩
  · have hker : x.1 - y.1 ∈ kerD D := by rw [mem_kerD_iff, map_sub]; exact sub_eq_zero.mpr hxy
    exact (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _
      ⟨hker, Submodule.sub_mem _ x.2 y.2⟩
  · obtain ⟨v, hv_eq, -⟩ := exists_D_eq_with_norm_le hwp.DStar_infSup q
    obtain ⟨⟨z, zt⟩, hv_decomp, -⟩ := existsUnique_decomp_leftAOrth hwp v
    exact ⟨zt, by change D zt.1 = q; rw [← zero_add (D zt.1), ← mem_kerD_iff.mp z.2, ← map_add,
      ← hv_decomp, hv_eq]⟩

/-- Bijectivity of `D` restricted to `rightAOrth a D`. -/
theorem D_bijective_rightAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) :
    Function.Bijective (D.comp (rightAOrth a D).subtypeL) := by
  refine ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp ?_, fun q ↦ ?_⟩
  · have hker : x.1 - y.1 ∈ kerD D := by rw [mem_kerD_iff, map_sub]; exact sub_eq_zero.mpr hxy
    exact (Submodule.eq_bot_iff _).mp (kerD_inf_rightAOrth_eq_bot hwp.aOnKer_flip_infSup) _
      ⟨hker, Submodule.sub_mem _ x.2 y.2⟩
  · obtain ⟨v, hv_eq, -⟩ := exists_D_eq_with_norm_le hwp.DStar_infSup q
    obtain ⟨⟨z, zh⟩, hv_decomp, -⟩ := existsUnique_decomp_rightAOrth hwp v
    exact ⟨zh, by change D zh.1 = q; rw [← zero_add (D zh.1), ← mem_kerD_iff.mp z.2, ← map_add,
      ← hv_decomp, hv_eq]⟩

private lemma norm_le_of_decomp_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β C : ℝ} (hwp : IsSaddleWellPosed a D α β) (hC : 0 ≤ C)
    (hbound : ∀ u z zt : V, z ∈ kerD D → zt ∈ leftAOrth a D → u = z + zt → ‖zt‖ ≤ C * ‖u‖)
    {zt : V} (hzt : zt ∈ leftAOrth a D) : ‖zt‖ ≤ (C / β) * ‖D zt‖ := by
  obtain ⟨v, hv_eq, hv_norm⟩ := exists_D_eq_with_norm_le hwp.DStar_infSup (D zt)
  obtain ⟨⟨w, wt⟩, hv_decomp, -⟩ := existsUnique_decomp_leftAOrth hwp v
  have hwt_eq : wt.1 = zt := by
    have hDwt : D wt.1 = D v := by rw [hv_decomp, map_add, mem_kerD_iff.mp w.2, zero_add]
    have hker : zt - wt.1 ∈ kerD D := by rw [mem_kerD_iff, map_sub, hDwt, hv_eq, sub_self]
    exact (sub_eq_zero.mp <| (Submodule.eq_bot_iff _).mp
      (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _
      ⟨hker, Submodule.sub_mem _ hzt wt.2⟩).symm
  calc ‖zt‖ = ‖wt.1‖ := by rw [hwt_eq]
    _ ≤ C * ‖v‖ := hbound v w.1 wt.1 w.2 wt.2 hv_decomp
    _ ≤ C * (β⁻¹ * ‖D zt‖) := mul_le_mul_of_nonneg_left hv_norm hC
    _ = (C / β) * ‖D zt‖ := by rw [div_eq_mul_inv]; ring

private lemma norm_le_of_decomp_rightAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β C : ℝ} (hwp : IsSaddleWellPosed a D α β) (hC : 0 ≤ C)
    (hbound : ∀ u z zh : V, z ∈ kerD D → zh ∈ rightAOrth a D → u = z + zh → ‖zh‖ ≤ C * ‖u‖)
    {zh : V} (hzh : zh ∈ rightAOrth a D) : ‖zh‖ ≤ (C / β) * ‖D zh‖ := by
  obtain ⟨v, hv_eq, hv_norm⟩ := exists_D_eq_with_norm_le hwp.DStar_infSup (D zh)
  obtain ⟨⟨w, wh⟩, hv_decomp, -⟩ := existsUnique_decomp_rightAOrth hwp v
  have hwh_eq : wh.1 = zh := by
    have hDwh : D wh.1 = D v := by rw [hv_decomp, map_add, mem_kerD_iff.mp w.2, zero_add]
    have hker : zh - wh.1 ∈ kerD D := by rw [mem_kerD_iff, map_sub, hDwh, hv_eq, sub_self]
    exact (sub_eq_zero.mp <| (Submodule.eq_bot_iff _).mp
      (kerD_inf_rightAOrth_eq_bot hwp.aOnKer_flip_infSup) _
      ⟨hker, Submodule.sub_mem _ hzh wh.2⟩).symm
  calc ‖zh‖ = ‖wh.1‖ := by rw [hwh_eq]
    _ ≤ C * ‖v‖ := hbound v w.1 wh.1 w.2 wh.2 hv_decomp
    _ ≤ C * (β⁻¹ * ‖D zh‖) := mul_le_mul_of_nonneg_left hv_norm hC
    _ = (C / β) * ‖D zh‖ := by rw [div_eq_mul_inv]; ring

/-- Norm equivalence on `leftAOrth a D` in the general case. -/
theorem norm_leftAOrth_le_norm_D_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β) {zt : V}
    (hzt : zt ∈ leftAOrth a D) : ‖zt‖ ≤ (upsilonGen M_a α / β) * ‖D zt‖ :=
  norm_le_of_decomp_leftAOrth hwp (upsilonGen_pos ((norm_nonneg a).trans hMa) hwp.alpha_pos).le
    (fun _ _ _ hz hzt' hu ↦ (decomp_leftAOrth_bounds_gen hMa hwp hz hzt' hu).2) hzt
/-- Norm equivalence on `rightAOrth a D` in the general case. -/
theorem norm_rightAOrth_le_norm_D_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β) {zh : V}
    (hzh : zh ∈ rightAOrth a D) : ‖zh‖ ≤ (upsilonGen M_a α / β) * ‖D zh‖ :=
  norm_le_of_decomp_rightAOrth hwp (upsilonGen_pos ((norm_nonneg a).trans hMa) hwp.alpha_pos).le
    (fun _ _ _ hz hzh' hu ↦ (decomp_rightAOrth_bounds_gen hMa hwp hz hzh' hu).2) hzh
/-- Norm equivalence on `leftAOrth a D` under `(A1)`. -/
theorem norm_leftAOrth_le_norm_D_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    ‖zt‖ ≤ (upsilonA1 M_a αt / β) * ‖D zt‖ :=
  norm_le_of_decomp_leftAOrth (hA1.isSaddleWellPosed hβ) (upsilonA1_pos M_a αt).le
    (fun _ _ _ hz hzt' hu ↦ (decomp_leftAOrth_bounds_A1 hMa hA1 hz hzt' hu).2.2.2) hzt
/-- Norm equivalence on `rightAOrth a D` under `(A1)`. -/
theorem norm_rightAOrth_le_norm_D_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a αt β : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    {zh : V} (hzh : zh ∈ rightAOrth a D) : ‖zh‖ ≤ (upsilonA1 M_a αt / β) * ‖D zh‖ :=
  norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ (by rwa [leftAOrth_eq_rightAOrth_of_symm hA1.1])
/-- Norm equivalence on `leftAOrth a D` under `(A2)`. -/
theorem norm_leftAOrth_le_norm_D_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    ‖zt‖ ≤ (upsilonA2 M_a αt / β) * ‖D zt‖ :=
  norm_le_of_decomp_leftAOrth (hA2.isSaddleWellPosed hβ)
    (div_nonneg ((norm_nonneg a).trans hMa) hA2.1.le)
    (fun _ _ _ hz hzt' hu ↦ (decomp_leftAOrth_bounds_A2 hMa hA2 hz hzt' hu).2) hzt
/-- Norm equivalence on `rightAOrth a D` under `(A2)`. -/
theorem norm_rightAOrth_le_norm_D_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    ‖zh‖ ≤ (upsilonA2 M_a αt / β) * ‖D zh‖ :=
  norm_le_of_decomp_rightAOrth (hA2.isSaddleWellPosed hβ)
    (div_nonneg ((norm_nonneg a).trans hMa) hA2.1.le)
    (fun _ _ _ hz hzh' hu ↦ (decomp_rightAOrth_bounds_A2 hMa hA2 hz hzh' hu).2) hzh
/-- Norm equivalence on `leftAOrth a D` under `(A3)`. -/
theorem norm_leftAOrth_le_norm_D_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    ‖zt‖ ≤ (upsilonA3 M_a αt / β) * ‖D zt‖ :=
  norm_le_of_decomp_leftAOrth ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ)
    (Real.sqrt_nonneg _)
    (fun _ _ _ hz hzt' hu ↦ (decomp_leftAOrth_bounds_A3 hMa hA3 hz hzt' hu).2) hzt
/-- Norm equivalence on `rightAOrth a D` under `(A3)`. -/
theorem norm_rightAOrth_le_norm_D_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a αt β : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    {zh : V} (hzh : zh ∈ rightAOrth a D) : ‖zh‖ ≤ (upsilonA3 M_a αt / β) * ‖D zh‖ :=
  norm_leftAOrth_le_norm_D_A3 hMa hA3 hβ (by rwa [leftAOrth_eq_rightAOrth_of_symm hA3.1])

/-- Energy-seminorm bound `energyNorm a zt ≤ (√M_a / β) * ‖D zt‖` on `leftAOrth a D` under
`(A1)`. -/
theorem energyNorm_leftAOrth_le_norm_D_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    energyNorm a zt ≤ (Real.sqrt M_a / β) * ‖D zt‖ := by
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  have hwp := hA1.isSaddleWellPosed hβ
  obtain ⟨v, hv_eq, hv_norm⟩ := exists_D_eq_with_norm_le hβ (D zt)
  obtain ⟨⟨w, wt⟩, hv_decomp, -⟩ := existsUnique_decomp_leftAOrth hwp v
  have hwt_eq : wt.1 = zt := by
    have hDwt : D wt.1 = D v := by rw [hv_decomp, map_add, mem_kerD_iff.mp w.2, zero_add]
    have hker : zt - wt.1 ∈ kerD D := by rw [mem_kerD_iff, map_sub, hDwt, hv_eq, sub_self]
    exact (sub_eq_zero.mp <| (Submodule.eq_bot_iff _).mp
      (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _
      ⟨hker, Submodule.sub_mem _ hzt wt.2⟩).symm
  calc energyNorm a zt = energyNorm a wt.1 := by rw [hwt_eq]
    _ ≤ energyNorm a v := (decomp_leftAOrth_bounds_A1 hMa hA1 w.2 wt.2 hv_decomp).2.1
    _ ≤ Real.sqrt (M_a * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (apply_self_le_mul_norm_sq hMa v)
    _ = Real.sqrt M_a * ‖v‖ := by rw [Real.sqrt_mul hMa_nn, Real.sqrt_sq (norm_nonneg v)]
    _ ≤ Real.sqrt M_a * (β⁻¹ * ‖D zt‖) := mul_le_mul_of_nonneg_left hv_norm (Real.sqrt_nonneg M_a)
    _ = (Real.sqrt M_a / β) * ‖D zt‖ := by rw [div_eq_mul_inv]; ring
/-- Bound `energyNorm a zh ≤ (√M_a / β) * ‖D zh‖` on `rightAOrth a D` under `(A1)`. -/
theorem energyNorm_rightAOrth_le_norm_D_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a αt β : ℝ}
    (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    {zh : V} (hzh : zh ∈ rightAOrth a D) : energyNorm a zh ≤ (Real.sqrt M_a / β) * ‖D zh‖ :=
  energyNorm_leftAOrth_le_norm_D_A1 hMa hA1 hβ (by rwa [leftAOrth_eq_rightAOrth_of_symm hA1.1])

omit [CompleteSpace V] in
private lemma penalizedForm_coercivity_gen_aux {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hα : 0 < α) (hβ : 0 < β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β)
    {z : V} (hz_norm : ‖z‖ ≤ (upsilonGen M_a α / β) * ‖D z‖) :
    (1 / ε - 1 / eps0Gen M_a α β) * ‖D z‖ ^ 2 ≤ penalizedForm a D ε z z ∧
      M_a * ((eps0Gen M_a α β - ε) / ε) * ‖z‖ ^ 2 ≤
        (1 / ε - 1 / eps0Gen M_a α β) * ‖D z‖ ^ 2 := by
  have hυ : 0 < upsilonGen M_a α := upsilonGen_pos hMa_pos.le hα
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hα hβ
  have hinv_eps0 : 1 / eps0Gen M_a α β = M_a * (upsilonGen M_a α / β) ^ 2 := by
    rw [one_div, inv_eps0Gen]
  have hnorm_sq : ‖z‖ ^ 2 ≤ (upsilonGen M_a α / β) ^ 2 * ‖D z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
  have habs : |a z z| ≤ M_a * ‖z‖ ^ 2 := by
    calc |a z z| = ‖a z z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖a‖ * ‖z‖ * ‖z‖ := a.le_opNorm₂ z z
      _ ≤ M_a * ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMa (norm_nonneg z)) (norm_nonneg z)
      _ = M_a * ‖z‖ ^ 2 := by ring
  have hazz_lower : -(M_a * (upsilonGen M_a α / β) ^ 2) * ‖D z‖ ^ 2 ≤ a z z := by
    have hmul : M_a * ‖z‖ ^ 2 ≤ M_a * (upsilonGen M_a α / β) ^ 2 * ‖D z‖ ^ 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnorm_sq hMa_pos.le
    linarith [(abs_le.mp habs).1]
  have h1 : (1 / ε - 1 / eps0Gen M_a α β) * ‖D z‖ ^ 2 ≤ penalizedForm a D ε z z := by
    rw [penalizedForm_apply, real_inner_self_eq_norm_sq, hinv_eps0, one_div]; linarith
  have hcoeff_pos : 0 < 1 / ε - 1 / eps0Gen M_a α β :=
    sub_pos.mpr ((one_div_lt_one_div hε0 hε_pos).mpr hε_lt)
  have h2 : M_a * ((eps0Gen M_a α β - ε) / ε) * ‖z‖ ^ 2 ≤
      (1 / ε - 1 / eps0Gen M_a α β) * ‖D z‖ ^ 2 := by
    have hident : M_a * ((eps0Gen M_a α β - ε) / ε) =
        (1 / ε - 1 / eps0Gen M_a α β) * (β / upsilonGen M_a α) ^ 2 := by
      rw [eps0Gen_def]; field_simp
    rw [hident, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_norm_le_sq_D_of_le hυ hβ hz_norm) hcoeff_pos.le
  exact ⟨h1, h2⟩

/-- Coercivity of `penalizedForm a D ε` on `leftAOrth a D` in the general case for
`0 < ε < eps0Gen M_a α β`. -/
theorem penalizedForm_coercivity_leftAOrth_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    (1 / ε - 1 / eps0Gen M_a α β) * ‖D zt‖ ^ 2 ≤ penalizedForm a D ε zt zt ∧
      M_a * ((eps0Gen M_a α β - ε) / ε) * ‖zt‖ ^ 2 ≤
        (1 / ε - 1 / eps0Gen M_a α β) * ‖D zt‖ ^ 2 :=
  penalizedForm_coercivity_gen_aux hMa_pos hMa hwp.alpha_pos hwp.beta_pos hε_pos hε_lt
    (norm_leftAOrth_le_norm_D_gen hMa hwp hzt)
/-- Coercivity of `penalizedForm a D ε` on `rightAOrth a D` in the general case for
`0 < ε < eps0Gen M_a α β`. -/
theorem penalizedForm_coercivity_rightAOrth_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    (1 / ε - 1 / eps0Gen M_a α β) * ‖D zh‖ ^ 2 ≤ penalizedForm a D ε zh zh ∧
      M_a * ((eps0Gen M_a α β - ε) / ε) * ‖zh‖ ^ 2 ≤
        (1 / ε - 1 / eps0Gen M_a α β) * ‖D zh‖ ^ 2 :=
  penalizedForm_coercivity_gen_aux hMa_pos hMa hwp.alpha_pos hwp.beta_pos hε_pos hε_lt
    (norm_rightAOrth_le_norm_D_gen hMa hwp hzh)

/-- Coercivity of `penalizedForm a D ε` on `leftAOrth a D` under `(A1)` for every `ε > 0`. -/
theorem penalizedForm_coercivity_leftAOrth_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    (1 / ε) * ‖D zt‖ ^ 2 ≤ penalizedForm a D ε zt zt ∧
      (1 / ε) * (β / upsilonA1 M_a αt) ^ 2 * ‖zt‖ ^ 2 ≤ (1 / ε) * ‖D zt‖ ^ 2 := by
  have h1 : (1 / ε) * ‖D zt‖ ^ 2 ≤ penalizedForm a D ε zt zt := by
    rw [penalizedForm_apply, real_inner_self_eq_norm_sq, one_div]; linarith [hA1.2.2.1 zt]
  have hD_lower := sq_norm_le_sq_D_of_le (upsilonA1_pos M_a αt) hβ.pos
    (norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ hzt)
  exact ⟨h1, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD_lower (by positivity)⟩
/-- Coercivity of `penalizedForm a D ε` on `rightAOrth a D` under `(A1)` for every `ε > 0`. -/
theorem penalizedForm_coercivity_rightAOrth_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    (1 / ε) * ‖D zh‖ ^ 2 ≤ penalizedForm a D ε zh zh ∧
      (1 / ε) * (β / upsilonA1 M_a αt) ^ 2 * ‖zh‖ ^ 2 ≤ (1 / ε) * ‖D zh‖ ^ 2 :=
  penalizedForm_coercivity_leftAOrth_A1 hMa hA1 hβ hε_pos
    (by rwa [leftAOrth_eq_rightAOrth_of_symm hA1.1])

omit [CompleteSpace V] in
/-- Coercivity of `penalizedForm a D ε` in `‖D ·‖_Q` under `(A2)` for every `ε > 0`. -/
theorem penalizedForm_coercivity_D_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt M_D ε : ℝ} (hA2 : SatisfiesA2 a αt) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D) (v : V) :
    (αt / M_D ^ 2 + 1 / ε) * ‖D v‖ ^ 2 ≤ penalizedForm a D ε v v := by
  have hD_sq : (1 / M_D ^ 2) * ‖D v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [mul_pow, one_div_pow] using
      pow_le_pow_left₀ (by positivity) (inv_MD_mul_norm_D_le hMD_pos hMD v) 2
  have ha_lower : (αt / M_D ^ 2) * ‖D v‖ ^ 2 ≤ a v v :=
    (by ring : (αt / M_D ^ 2) * ‖D v‖ ^ 2 = αt * ((1 / M_D ^ 2) * ‖D v‖ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left hD_sq hA2.1.le).trans (hA2.2 v))
  rw [penalizedForm_apply, real_inner_self_eq_norm_sq, one_div, add_mul]; linarith

omit [CompleteSpace V] in
private lemma penalizedForm_coercivity_V_of_norm_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt Υ β ε : ℝ} (hA2 : SatisfiesA2 a αt) (hΥ : 0 < Υ) (hβ : 0 < β) (hε : 0 < ε)
    {z : V} (hz_norm : ‖z‖ ≤ (Υ / β) * ‖D z‖) :
    (αt + (1 / ε) * (β / Υ) ^ 2) * ‖z‖ ^ 2 ≤ penalizedForm a D ε z z := by
  have hpen : (1 / ε) * (β / Υ) ^ 2 * ‖z‖ ^ 2 ≤ ε⁻¹ * ‖D z‖ ^ 2 := by
    rw [one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_norm_le_sq_D_of_le hΥ hβ hz_norm) (inv_nonneg.mpr hε.le)
  rw [penalizedForm_apply, real_inner_self_eq_norm_sq, add_mul]; linarith [hA2.2 z]

/-- Coercivity of `penalizedForm a D ε` in `‖·‖_V` on `leftAOrth a D` under `(A2)` for `ε > 0`. -/
theorem penalizedForm_coercivity_leftAOrth_V_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    (αt + (1 / ε) * (β / upsilonA2 M_a αt) ^ 2) * ‖zt‖ ^ 2 ≤ penalizedForm a D ε zt zt :=
  penalizedForm_coercivity_V_of_norm_le hA2 (upsilonA2_pos hMa_pos hA2.1) hβ.pos hε_pos
    (norm_leftAOrth_le_norm_D_A2 hMa hA2 hβ hzt)
/-- Coercivity of `penalizedForm a D ε` in `‖·‖_V` on `rightAOrth a D` under `(A2)` for `ε > 0`. -/
theorem penalizedForm_coercivity_rightAOrth_V_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    (αt + (1 / ε) * (β / upsilonA2 M_a αt) ^ 2) * ‖zh‖ ^ 2 ≤ penalizedForm a D ε zh zh :=
  penalizedForm_coercivity_V_of_norm_le hA2 (upsilonA2_pos hMa_pos hA2.1) hβ.pos hε_pos
    (norm_rightAOrth_le_norm_D_A2 hMa hA2 hβ hzh)
/-- Coercivity of `penalizedForm a D ε` in `‖·‖_V` on `leftAOrth a D` under `(A3)` for `ε > 0`. -/
theorem penalizedForm_coercivity_leftAOrth_V_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    (αt + (1 / ε) * (β / upsilonA3 M_a αt) ^ 2) * ‖zt‖ ^ 2 ≤ penalizedForm a D ε zt zt :=
  penalizedForm_coercivity_V_of_norm_le hA3.satisfiesA2 (upsilonA3_pos hMa_pos hA3.2.1) hβ.pos
    hε_pos (norm_leftAOrth_le_norm_D_A3 hMa hA3 hβ hzt)
/-- Coercivity of `penalizedForm a D ε` in `‖·‖_V` on `rightAOrth a D` under `(A3)` for `ε > 0`. -/
theorem penalizedForm_coercivity_rightAOrth_V_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    (αt + (1 / ε) * (β / upsilonA3 M_a αt) ^ 2) * ‖zh‖ ^ 2 ≤ penalizedForm a D ε zh zh :=
  penalizedForm_coercivity_leftAOrth_V_A3 hMa_pos hMa hA3 hβ hε_pos
    (by rwa [leftAOrth_eq_rightAOrth_of_symm hA3.1])

/-- Energy-norm coercivity of `penalizedForm a D ε` on `leftAOrth a D` under `(A3)` for `ε > 0`:
`(1 + (1 / ε) * (β / √M_a) ^ 2) * energyNorm a zt ^ 2 ≤ penalizedForm a D ε zt zt`. -/
theorem penalizedForm_coercivity_leftAOrth_energy_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zt : V} (hzt : zt ∈ leftAOrth a D) :
    (1 + (1 / ε) * (β / Real.sqrt M_a) ^ 2) * energyNorm a zt ^ 2 ≤
      penalizedForm a D ε zt zt := by
  have hA1 : SatisfiesA1 a D αt := hA3.satisfiesA1
  have he := energyNorm_leftAOrth_le_norm_D_A1 hMa hA1 hβ hzt
  have hsqrt : 0 < Real.sqrt M_a := Real.sqrt_pos.mpr hMa_pos
  have hmul : (β / Real.sqrt M_a) * energyNorm a zt ≤ ‖D zt‖ := by
    have h := mul_le_mul_of_nonneg_left he (div_nonneg hβ.pos.le hsqrt.le)
    have hc : (β / Real.sqrt M_a) * (Real.sqrt M_a / β) = 1 := by field_simp [hβ.pos.ne', hsqrt.ne']
    rwa [← mul_assoc, hc, one_mul] at h
  have hD_lower : (β / Real.sqrt M_a) ^ 2 * energyNorm a zt ^ 2 ≤ ‖D zt‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀
      (mul_nonneg (div_nonneg hβ.pos.le hsqrt.le) (energyNorm_nonneg a zt)) hmul 2
  have hpen : (1 / ε) * (β / Real.sqrt M_a) ^ 2 * energyNorm a zt ^ 2 ≤ ε⁻¹ * ‖D zt‖ ^ 2 := by
    rw [one_div, mul_assoc]; exact mul_le_mul_of_nonneg_left hD_lower (inv_nonneg.mpr hε_pos.le)
  have hsq : energyNorm a zt ^ 2 = a zt zt := energyNorm_sq (hA1.2.2.1 zt)
  rw [penalizedForm_apply, real_inner_self_eq_norm_sq, add_mul, one_mul, hsq]; rw [hsq] at hpen
  linarith
/-- Energy-norm coercivity of `penalizedForm a D ε` on `rightAOrth a D` under `(A3)` (`ε > 0`). -/
theorem penalizedForm_coercivity_rightAOrth_energy_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {zh : V} (hzh : zh ∈ rightAOrth a D) :
    (1 + (1 / ε) * (β / Real.sqrt M_a) ^ 2) * energyNorm a zh ^ 2 ≤ penalizedForm a D ε zh zh :=
  penalizedForm_coercivity_leftAOrth_energy_A3 hMa_pos hMa hA3 hβ hε_pos
    (by rwa [leftAOrth_eq_rightAOrth_of_symm hA3.1])

end AuxiliaryHilbert
end Papers.arxiv_2605_27069
end
