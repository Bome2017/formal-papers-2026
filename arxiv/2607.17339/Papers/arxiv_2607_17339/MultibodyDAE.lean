module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with applications
   to frictional multibody systems", arXiv:2607.17339v1, https://arxiv.org/abs/2607.17339v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Frictional Multibody Systems as Differential-Algebraic Equations

Formalization of Section 2 (`\label{ch:Multibody}`) of Alexander Schütz, Fabia Bayer, and
Remco I. Leine, *Koopman-based stability analysis of differential-algebraic equations with
applications to frictional multibody systems* (`arXiv:2607.17339`,
`main.tex`, lines 54–172).

## Main declarations

* `stateSumEquiv`, `multibodyState`: packaging `[q, v, λ]` on `Fin f ⊕ Fin f ⊕ Fin c` and
  reindexing to `Fin (f + f + c)`.
* `pseudoMassMatrix`, `pseudoMassMatrixFin`: block-diagonal constant pseudo-mass matrix
  `diag(I, M, 0)`.
* `multibodyRHS`: first-order DAE right-hand side `[v, h + W *ᵥ λ, g]`.
* `IsSecondOrderMultibodySol`, `isSecondOrderMultibodySol_inv_iff`: constrained second-order
  multibody DAE solutions and mass-matrix inversion equivalence.
* `velConstraint`, `hasFDerivAt_velConstraint`: velocity-level constraints
  `W_vel^T *ᵥ v + χ` and their velocity Jacobian.
* `IsFirstOrderDAESol`, `isFirstOrderDAESol_one_iff`, `isFirstOrderDAESol_iff_of_isUnit`:
  general first-order DAEs `A *ᵥ dx = F t x`, regular `A`, and ODE recovery for `A = 1`.
* `isSecondOrderMultibodySol_iff_isFirstOrderDAESol`, `isFirstOrderDAESol_multibody_iff`,
  `isSecondOrderMultibodySol_iff_isFirstOrderDAESol_fin`: exact equivalence between the
  second-order multibody DAE and its first-order reduction.
* `rank_pseudoMassMatrix_of_posDef`, `rank_pseudoMassMatrixFin_of_posDef`,
  `rank_pseudoMassMatrixFin_eq_sub`: rank `2 * f = n - c` for positive definite `M`.
* `periodic_multibodyRHS`: preservation of `T`-periodicity under `T`-periodic `h`, `W`, and `g`.
* `coulombInclusionLaw`, `coulombProximalResidual`,
  `coulombInclusionLaw_iff_coulombProximalResidual_eq_zero`: set-valued Coulomb friction law via
  `ODE.setValuedSgn` and exact algebraic equivalence with the proximal point residual equation.
* `coulombSmoothedResidual`, `abs_neg_le_of_coulombSmoothedResidual_eq_zero`,
  `eq_zero_of_coulombSmoothedResidual_zero`, `exists_sticking_coulombInclusionLaw_ne_smoothed`:
  smoothed `tanh` approximation, friction-cone bound, and qualitative separation at sticking
  (`γT = 0`).
* `witnessMassMatrix`, `witness_multibody_sticking_sliding`: concrete `f = 1, c = 1` frictional
  multibody witness verifying rank, DAE reduction, and sticking/sliding Coulomb friction.

## Source correspondence

All declarations below live in `namespace Papers.«arxiv-2607.17339»`, matching
`main.tex`, Section 2 (`\label{ch:Multibody}`, lines 54–172):
* `\label{eq:Multibody:Lagrange1}`, `\label{eq:Multibody:Lagrange1:ode}` (lines 59–68):
  `IsSecondOrderMultibodySol`, `isSecondOrderMultibodySol_inv_iff`.
* Velocity-level constraint direction identity (lines 75–83): `velConstraint`,
  `hasFDerivAt_velConstraint`.
* `\label{eq:Multibody:Inclusionlaw}` (lines 90–98): `coulombInclusionLaw` and
  sliding/sticking characterizations.
* `\label{eq:Multibody:Inclusionlaw:smoothed}` (lines 109–118): `coulombSmoothedResidual`,
  `abs_neg_le_of_coulombSmoothedResidual_eq_zero`, `abs_neg_lt_of_coulombSmoothedResidual_eq_zero`,
  `eq_zero_of_coulombSmoothedResidual_zero`, `exists_sticking_coulombInclusionLaw_ne_smoothed`.
* `\label{eq:Multibody:FrictionProx}` (lines 120–135): `coulombProximalResidual`,
  `coulombInclusionLaw_iff_coulombProximalResidual_eq_zero`,
  `coulombProximalResidual_min_eq_zero_or_max_eq_zero`.
* `\label{eq:Multibody:nonlinDAE}` (lines 136–155): `pseudoMassMatrix`, `pseudoMassMatrixFin`,
  `multibodyRHS`, `IsFirstOrderDAESol`, `isSecondOrderMultibodySol_iff_isFirstOrderDAESol`,
  `rank_pseudoMassMatrix_of_posDef`, `rank_pseudoMassMatrixFin_of_posDef`.
* Periodicity (lines 157–161): `periodic_multibodyRHS`.
* `\label{eq:Multibody:nonlinODE}` (lines 166–171): `isFirstOrderDAESol_one_iff`,
  `isFirstOrderDAESol_iff_of_isUnit`.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2607_17339

/-! ## 1. Constrained Second-Order Multibody DAEs and First-Order Reduction -/

section StateAndMatrices

/-- Equivalence identifying the partitioned state space `Fin f ⊕ Fin f ⊕ Fin c` for
`[q, v, λ]` with the flat coordinate space `Fin (f + f + c)`. -/
def stateSumEquiv (f c : ℕ) : Fin f ⊕ Fin f ⊕ Fin c ≃ Fin (f + f + c) :=
  (Equiv.sumAssoc (Fin f) (Fin f) (Fin c)).symm.trans
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin c))).trans finSumFinEquiv)

/-- Definitional unfolding of `stateSumEquiv`. -/
theorem stateSumEquiv_def (f c : ℕ) :
    stateSumEquiv f c =
      (Equiv.sumAssoc (Fin f) (Fin f) (Fin c)).symm.trans
        ((finSumFinEquiv.sumCongr (Equiv.refl (Fin c))).trans finSumFinEquiv) := by rfl

@[simp]
theorem stateSumEquiv_inl {f c : ℕ} (i : Fin f) :
    stateSumEquiv f c (Sum.inl i) = Fin.castAdd c (Fin.castAdd f i) := by
  simp [stateSumEquiv_def]

@[simp]
theorem stateSumEquiv_inr_inl {f c : ℕ} (i : Fin f) :
    stateSumEquiv f c (Sum.inr (Sum.inl i)) = Fin.castAdd c (Fin.natAdd f i) := by
  simp [stateSumEquiv_def]

@[simp]
theorem stateSumEquiv_inr_inr {f c : ℕ} (j : Fin c) :
    stateSumEquiv f c (Sum.inr (Sum.inr j)) = Fin.natAdd (f + f) j := by
  simp [stateSumEquiv_def]

/-- Assemble generalized coordinates `q`, generalized velocities `v`, and constraint forces `lam`
into the partitioned first-order state vector `[q, v, λ]` on `Fin f ⊕ Fin f ⊕ Fin c`. -/
def multibodyState {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    Fin f ⊕ Fin f ⊕ Fin c → ℝ :=
  Sum.elim q (Sum.elim v lam)

/-- Definitional unfolding of `multibodyState`. -/
theorem multibodyState_def {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    multibodyState q v lam = Sum.elim q (Sum.elim v lam) := by rfl

@[simp]
theorem multibodyState_inl {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) (i : Fin f) :
    multibodyState q v lam (Sum.inl i) = q i := by rfl

@[simp]
theorem multibodyState_inr_inl {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) (i : Fin f) :
    multibodyState q v lam (Sum.inr (Sum.inl i)) = v i := by rfl

@[simp]
theorem multibodyState_inr_inr {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) (j : Fin c) :
    multibodyState q v lam (Sum.inr (Sum.inr j)) = lam j := by rfl

@[simp]
theorem multibodyState_comp_inl {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    multibodyState q v lam ∘ Sum.inl = q := by rfl

@[simp]
theorem multibodyState_comp_inr_inl {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    multibodyState q v lam ∘ Sum.inr ∘ Sum.inl = v := by rfl

@[simp]
theorem multibodyState_comp_inr_inr {f c : ℕ} (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    multibodyState q v lam ∘ Sum.inr ∘ Sum.inr = lam := by rfl

/-- Eta reconstruction of any state vector on `Fin f ⊕ Fin f ⊕ Fin c` from its three blocks. -/
@[simp]
theorem multibodyState_eta {f c : ℕ} (x : Fin f ⊕ Fin f ⊕ Fin c → ℝ) :
    multibodyState (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr) = x := by
  ext i
  rcases i with i | i | j <;> rfl

/-- Injectivity characterization for `multibodyState`. -/
@[simp]
theorem multibodyState_inj {f c : ℕ} {q₁ q₂ v₁ v₂ : Fin f → ℝ} {lam₁ lam₂ : Fin c → ℝ} :
    multibodyState q₁ v₁ lam₁ = multibodyState q₂ v₂ lam₂ ↔
      q₁ = q₂ ∧ v₁ = v₂ ∧ lam₁ = lam₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg (· ∘ Sum.inl) h
    · exact congrArg (· ∘ Sum.inr ∘ Sum.inl) h
    · exact congrArg (· ∘ Sum.inr ∘ Sum.inr) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Block-diagonal constant pseudo-mass matrix `diag(I_f, M, 0_c)` on `Fin f ⊕ Fin f ⊕ Fin c`. -/
def pseudoMassMatrix {f : ℕ} (M : Matrix (Fin f) (Fin f) ℝ) (c : ℕ) :
    Matrix (Fin f ⊕ Fin f ⊕ Fin c) (Fin f ⊕ Fin f ⊕ Fin c) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin f) (Fin f) ℝ) 0 0
    (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin c) (Fin c) ℝ))

/-- Definitional unfolding of `pseudoMassMatrix`. -/
theorem pseudoMassMatrix_def {f : ℕ} (M : Matrix (Fin f) (Fin f) ℝ) (c : ℕ) :
    pseudoMassMatrix M c =
      Matrix.fromBlocks (1 : Matrix (Fin f) (Fin f) ℝ) 0 0
        (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin c) (Fin c) ℝ)) := by rfl

/-- Reindexed pseudo-mass matrix `diag(I_f, M, 0_c)` on `Fin (f + f + c)`. -/
def pseudoMassMatrixFin {f : ℕ} (M : Matrix (Fin f) (Fin f) ℝ) (c : ℕ) :
    Matrix (Fin (f + f + c)) (Fin (f + f + c)) ℝ :=
  (pseudoMassMatrix M c).reindex (stateSumEquiv f c) (stateSumEquiv f c)

/-- Definitional unfolding of `pseudoMassMatrixFin`. -/
theorem pseudoMassMatrixFin_def {f : ℕ} (M : Matrix (Fin f) (Fin f) ℝ) (c : ℕ) :
    pseudoMassMatrixFin M c =
      (pseudoMassMatrix M c).reindex (stateSumEquiv f c) (stateSumEquiv f c) := by rfl

@[simp]
theorem pseudoMassMatrix_mulVec_state {f c : ℕ} (M : Matrix (Fin f) (Fin f) ℝ)
    (dq dv : Fin f → ℝ) (dlam : Fin c → ℝ) :
    pseudoMassMatrix M c *ᵥ multibodyState dq dv dlam =
      multibodyState dq (M *ᵥ dv) 0 := by
  simp [pseudoMassMatrix_def, multibodyState_def, Matrix.fromBlocks_mulVec]

theorem pseudoMassMatrix_mulVec {f c : ℕ} (M : Matrix (Fin f) (Fin f) ℝ)
    (x : Fin f ⊕ Fin f ⊕ Fin c → ℝ) :
    pseudoMassMatrix M c *ᵥ x =
      multibodyState (x ∘ Sum.inl) (M *ᵥ (x ∘ Sum.inr ∘ Sum.inl)) 0 := by
  conv_lhs => rw [← multibodyState_eta x]
  exact pseudoMassMatrix_mulVec_state M _ _ _

/-- Right-hand side `[v, h(t, q, v) + W(t, q) *ᵥ λ, g(t, q, v, λ)]` of the first-order
multibody DAE reduction. -/
def multibodyRHS {f c : ℕ}
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (t : ℝ) (x : Fin f ⊕ Fin f ⊕ Fin c → ℝ) : Fin f ⊕ Fin f ⊕ Fin c → ℝ :=
  multibodyState (x ∘ Sum.inr ∘ Sum.inl)
    (h t (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) +
      W t (x ∘ Sum.inl) *ᵥ (x ∘ Sum.inr ∘ Sum.inr))
    (g t (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr))

/-- Definitional unfolding of `multibodyRHS`. -/
theorem multibodyRHS_def {f c : ℕ}
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (t : ℝ) (x : Fin f ⊕ Fin f ⊕ Fin c → ℝ) :
    multibodyRHS h W g t x =
      multibodyState (x ∘ Sum.inr ∘ Sum.inl)
        (h t (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) +
          W t (x ∘ Sum.inl) *ᵥ (x ∘ Sum.inr ∘ Sum.inr))
        (g t (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)) := by rfl

@[simp]
theorem multibodyRHS_apply_state {f c : ℕ}
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (t : ℝ) (q v : Fin f → ℝ) (lam : Fin c → ℝ) :
    multibodyRHS h W g t (multibodyState q v lam) =
      multibodyState v (h t q v + W t q *ᵥ lam) (g t q v lam) := by
  simp [multibodyRHS_def]

end StateAndMatrices

section SecondAndFirstOrderDAEs

/-- Classical global solution `(q, v, λ)` of the constrained second-order multibody DAE
`M *ᵥ v̇ = h(t, q, v) + W(t, q) *ᵥ λ`, `0 = g(t, q, v, λ)`, with `q̇ = v`. -/
def IsSecondOrderMultibodySol {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (q v : ℝ → Fin f → ℝ) (lam : ℝ → Fin c → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt q (v t) t ∧
      (∃ a : Fin f → ℝ, HasDerivAt v a t ∧ M *ᵥ a = h t (q t) (v t) + W t (q t) *ᵥ lam t) ∧
      g t (q t) (v t) (lam t) = 0

/-- Definitional unfolding of `IsSecondOrderMultibodySol`. -/
theorem isSecondOrderMultibodySol_def {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (q v : ℝ → Fin f → ℝ) (lam : ℝ → Fin c → ℝ) :
    IsSecondOrderMultibodySol M h W g q v lam =
      (∀ t : ℝ,
        HasDerivAt q (v t) t ∧
          (∃ a : Fin f → ℝ, HasDerivAt v a t ∧ M *ᵥ a = h t (q t) (v t) + W t (q t) *ᵥ lam t) ∧
          g t (q t) (v t) (lam t) = 0) := by rfl

/-- Characterization of `IsSecondOrderMultibodySol`. -/
@[simp, grind =]
theorem isSecondOrderMultibodySol_iff {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (q v : ℝ → Fin f → ℝ) (lam : ℝ → Fin c → ℝ) :
    IsSecondOrderMultibodySol M h W g q v lam ↔
      ∀ t : ℝ,
        HasDerivAt q (v t) t ∧
          (∃ a : Fin f → ℝ, HasDerivAt v a t ∧ M *ᵥ a = h t (q t) (v t) + W t (q t) *ᵥ lam t) ∧
          g t (q t) (v t) (lam t) = 0 := Iff.rfl

/-- Pre-multiplying the second-order multibody equation by `M⁻¹` when `M` is positive definite
reduces the mass matrix to the identity. -/
theorem isSecondOrderMultibodySol_inv_iff {f c : ℕ}
    {M : Matrix (Fin f) (Fin f) ℝ} (hM : M.PosDef)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (q v : ℝ → Fin f → ℝ) (lam : ℝ → Fin c → ℝ) :
    IsSecondOrderMultibodySol M h W g q v lam ↔
      IsSecondOrderMultibodySol 1
        (fun t q' v' ↦ M⁻¹ *ᵥ h t q' v')
        (fun t q' ↦ M⁻¹ * W t q')
        g q v lam := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  refine forall_congr' fun t ↦ and_congr Iff.rfl (and_congr (exists_congr fun a ↦
    and_congr Iff.rfl ?_) Iff.rfl)
  simp only [Matrix.one_mulVec]
  constructor
  · intro heq
    have hinv := congrArg (M⁻¹ *ᵥ ·) heq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.mulVec_add] using hinv
  · intro heq
    have hmul := congrArg (M *ᵥ ·) heq
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet,
      Matrix.mulVec_add] using hmul

/-- Velocity-level constraint `g_vel(t, q, v) = W_vel(t, q)^T *ᵥ v + χ(t, q)`. -/
def velConstraint {f c : ℕ}
    (Wvel : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (χ : ℝ → (Fin f → ℝ) → (Fin c → ℝ))
    (t : ℝ) (q v : Fin f → ℝ) : Fin c → ℝ :=
  (Wvel t q)ᵀ *ᵥ v + χ t q

/-- Definitional unfolding of `velConstraint`. -/
theorem velConstraint_def {f c : ℕ}
    (Wvel : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (χ : ℝ → (Fin f → ℝ) → (Fin c → ℝ))
    (t : ℝ) (q v : Fin f → ℝ) :
    velConstraint Wvel χ t q v = (Wvel t q)ᵀ *ᵥ v + χ t q := by rfl

/-- The velocity Jacobian of `velConstraint` with respect to `v` is the continuous
linear map represented by `(Wvel t q)ᵀ`, so its transpose recovers `Wvel t q`. -/
theorem hasFDerivAt_velConstraint {f c : ℕ}
    (Wvel : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (χ : ℝ → (Fin f → ℝ) → (Fin c → ℝ))
    (t : ℝ) (q v : Fin f → ℝ) :
    HasFDerivAt (fun v' ↦ velConstraint Wvel χ t q v')
      ((Wvel t q)ᵀ.mulVecLin.toContinuousLinearMap) v :=
  ((Wvel t q)ᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt).add_const (χ t q)

/-- Classical global solution of the first-order nonlinear differential-algebraic equation
`A *ᵥ dx = F(t, x)`. -/
def IsFirstOrderDAESol {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dx : ι → ℝ, HasDerivAt x dx t ∧ A *ᵥ dx = F t (x t)

/-- Definitional unfolding of `IsFirstOrderDAESol`. -/
theorem isFirstOrderDAESol_def {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) :
    IsFirstOrderDAESol A F x =
      (∀ t : ℝ, ∃ dx : ι → ℝ, HasDerivAt x dx t ∧ A *ᵥ dx = F t (x t)) := by rfl

/-- Characterization of `IsFirstOrderDAESol`. -/
@[simp, grind =]
theorem isFirstOrderDAESol_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) :
    IsFirstOrderDAESol A F x ↔
      ∀ t : ℝ, ∃ dx : ι → ℝ, HasDerivAt x dx t ∧ A *ᵥ dx = F t (x t) := Iff.rfl

/-- For `A = 1`, `IsFirstOrderDAESol` reduces to the standard first-order ODE
`ẋ = F(t, x)`. -/
theorem isFirstOrderDAESol_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) :
    IsFirstOrderDAESol (1 : Matrix ι ι ℝ) F x ↔ ∀ t : ℝ, HasDerivAt x (F t (x t)) t := by
  rw [isFirstOrderDAESol_iff]
  refine forall_congr' fun t ↦ ⟨?_, fun h ↦ ⟨F t (x t), h, Matrix.one_mulVec _⟩⟩
  rintro ⟨dx, hdx, heq⟩
  rw [Matrix.one_mulVec] at heq
  rwa [← heq]

/-- For any invertible matrix `A`, `IsFirstOrderDAESol A F x` is equivalent to the
explicit ODE `ẋ = A⁻¹ *ᵥ F(t, x)`. -/
theorem isFirstOrderDAESol_iff_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) :
    IsFirstOrderDAESol A F x ↔ ∀ t : ℝ, HasDerivAt x (A⁻¹ *ᵥ F t (x t)) t := by
  rw [isFirstOrderDAESol_iff]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine forall_congr' fun t ↦ ⟨?_, fun h ↦ ⟨A⁻¹ *ᵥ F t (x t), h, ?_⟩⟩
  · rintro ⟨dx, hdx, heq⟩
    have hinv : dx = A⁻¹ *ᵥ F t (x t) := by
      have := congrArg (A⁻¹ *ᵥ ·) heq
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet] using this
    rwa [← hinv]
  · simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]

private theorem hasDerivAt_comp_equiv_symm {ι κ : Type*}
    (e : ι ≃ κ) {x : ℝ → ι → ℝ} {dx : ι → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ x s ∘ e.symm) (dx ∘ e.symm) t ↔ HasDerivAt x dx t := by
  simp only [hasDerivAt_pi, Function.comp_apply]
  exact e.symm.forall_congr (fun _ ↦ Iff.rfl)

private theorem reindex_mulVec_comp_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (A.reindex e e) *ᵥ (v ∘ e.symm) = (A *ᵥ v) ∘ e.symm := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact e.symm.sum_comp (fun i ↦ A (e.symm j) i * v i)

/-- Reindexing the index type preserves `IsFirstOrderDAESol`. -/
theorem isFirstOrderDAESol_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) :
    IsFirstOrderDAESol (A.reindex e e) (fun t y ↦ F t (y ∘ e) ∘ e.symm)
        (fun t ↦ x t ∘ e.symm) ↔
      IsFirstOrderDAESol A F x := by
  simp only [isFirstOrderDAESol_iff]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨dy, hdy, heq⟩
    refine ⟨dy ∘ e, ?_, ?_⟩
    · have hdx : HasDerivAt (fun s ↦ x s ∘ e.symm) ((dy ∘ e) ∘ e.symm) t := by
        simpa [Function.comp_def] using hdy
      exact (hasDerivAt_comp_equiv_symm e (x := x) (dx := dy ∘ e)).mp hdx
    · have heq' : (A.reindex e e) *ᵥ ((dy ∘ e) ∘ e.symm) = F t (x t) ∘ e.symm := by
        simpa [Function.comp_def] using heq
      rw [reindex_mulVec_comp_symm] at heq'
      ext i
      simpa using congrFun heq' (e i)
  · rintro ⟨dx, hdx, heq⟩
    refine ⟨dx ∘ e.symm, (hasDerivAt_comp_equiv_symm e (x := x) (dx := dx)).mpr hdx, ?_⟩
    rw [reindex_mulVec_comp_symm, heq]
    ext j
    simp [Function.comp_def]

private theorem hasDerivAt_multibodyState_iff {f c : ℕ}
    {q v : ℝ → Fin f → ℝ} {lam : ℝ → Fin c → ℝ}
    {dq dv : Fin f → ℝ} {dlam : Fin c → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ multibodyState (q s) (v s) (lam s))
        (multibodyState dq dv dlam) t ↔
      HasDerivAt q dq t ∧ HasDerivAt v dv t ∧ HasDerivAt lam dlam t := by
  simp only [hasDerivAt_pi, Sum.forall, multibodyState_inl, multibodyState_inr_inl,
    multibodyState_inr_inr]

/-- Every first-order solution of the multibody DAE yields a second-order multibody DAE solution
by projection onto `(q, v, λ)`. -/
theorem isSecondOrderMultibodySol_of_isFirstOrderDAESol {f c : ℕ}
    {M : Matrix (Fin f) (Fin f) ℝ}
    {h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ)}
    {W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ}
    {g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ)}
    {x : ℝ → Fin f ⊕ Fin f ⊕ Fin c → ℝ}
    (hx : IsFirstOrderDAESol (pseudoMassMatrix M c) (multibodyRHS h W g) x) :
    IsSecondOrderMultibodySol M h W g
      (fun t ↦ x t ∘ Sum.inl)
      (fun t ↦ x t ∘ Sum.inr ∘ Sum.inl)
      (fun t ↦ x t ∘ Sum.inr ∘ Sum.inr) := by
  rw [isSecondOrderMultibodySol_iff]
  rw [isFirstOrderDAESol_iff] at hx
  intro t
  obtain ⟨dx, hdx, heq⟩ := hx t
  have hdx' : HasDerivAt
      (fun s ↦ multibodyState (x s ∘ Sum.inl) (x s ∘ Sum.inr ∘ Sum.inl) (x s ∘ Sum.inr ∘ Sum.inr))
      (multibodyState (dx ∘ Sum.inl) (dx ∘ Sum.inr ∘ Sum.inl) (dx ∘ Sum.inr ∘ Sum.inr)) t := by
    simpa only [multibodyState_eta] using hdx
  obtain ⟨hdq, hdv, _⟩ := hasDerivAt_multibodyState_iff.mp hdx'
  rw [pseudoMassMatrix_mulVec, ← multibodyState_eta (x t), multibodyRHS_apply_state] at heq
  obtain ⟨hq_eq, hv_eq, hg_eq⟩ := multibodyState_inj.mp heq
  refine ⟨?_, ⟨dx ∘ Sum.inr ∘ Sum.inl, hdv, hv_eq⟩, hg_eq.symm⟩
  simpa [hq_eq] using hdq

/-- Exact equivalence between first-order solutions of the multibody DAE and second-order
multibody solutions paired with differentiability of the multiplier trajectory `λ`. -/
theorem isFirstOrderDAESol_multibody_iff {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    (x : ℝ → Fin f ⊕ Fin f ⊕ Fin c → ℝ) :
    IsFirstOrderDAESol (pseudoMassMatrix M c) (multibodyRHS h W g) x ↔
      IsSecondOrderMultibodySol M h W g
        (fun t ↦ x t ∘ Sum.inl)
        (fun t ↦ x t ∘ Sum.inr ∘ Sum.inl)
        (fun t ↦ x t ∘ Sum.inr ∘ Sum.inr) ∧
        Differentiable ℝ (fun t ↦ x t ∘ Sum.inr ∘ Sum.inr) := by
  constructor
  · intro hx
    refine ⟨isSecondOrderMultibodySol_of_isFirstOrderDAESol hx, fun t ↦ ?_⟩
    rw [isFirstOrderDAESol_iff] at hx
    obtain ⟨dx, hdx, _⟩ := hx t
    have hdx' : HasDerivAt
        (fun s ↦ multibodyState (x s ∘ Sum.inl) (x s ∘ Sum.inr ∘ Sum.inl)
          (x s ∘ Sum.inr ∘ Sum.inr))
        (multibodyState (dx ∘ Sum.inl) (dx ∘ Sum.inr ∘ Sum.inl)
          (dx ∘ Sum.inr ∘ Sum.inr)) t := by
      simpa only [multibodyState_eta] using hdx
    exact (hasDerivAt_multibodyState_iff.mp hdx').2.2.differentiableAt
  · rintro ⟨hsol, hlam⟩
    rw [isFirstOrderDAESol_iff]
    rw [isSecondOrderMultibodySol_iff] at hsol
    intro t
    obtain ⟨hdq, ⟨a, hdv, ha⟩, hg⟩ := hsol t
    have hdlam : HasDerivAt (fun s ↦ x s ∘ Sum.inr ∘ Sum.inr)
        (deriv (fun s ↦ x s ∘ Sum.inr ∘ Sum.inr) t) t :=
      (hlam t).hasDerivAt
    refine ⟨multibodyState (x t ∘ Sum.inr ∘ Sum.inl) a
        (deriv (fun s ↦ x s ∘ Sum.inr ∘ Sum.inr) t), ?_, ?_⟩
    · have hst := hasDerivAt_multibodyState_iff.mpr ⟨hdq, hdv, hdlam⟩
      simpa only [multibodyState_eta] using hst
    · rw [pseudoMassMatrix_mulVec_state]
      conv_rhs => rw [← multibodyState_eta (x t), multibodyRHS_apply_state]
      simp [ha, hg]

/-- Equivalence between the second-order multibody DAE and its first-order reduction
`A *ᵥ ẋ = f(t, x)` along differentiable multiplier trajectories `λ`. -/
theorem isSecondOrderMultibodySol_iff_isFirstOrderDAESol {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    {q v : ℝ → Fin f → ℝ} {lam : ℝ → Fin c → ℝ}
    (hlam : Differentiable ℝ lam) :
    IsSecondOrderMultibodySol M h W g q v lam ↔
      IsFirstOrderDAESol (pseudoMassMatrix M c) (multibodyRHS h W g)
        (fun t ↦ multibodyState (q t) (v t) (lam t)) := by
  rw [isFirstOrderDAESol_multibody_iff]
  simpa [Function.comp_def] using (and_iff_left hlam).symm

/-- Equivalence between the second-order multibody DAE and the flat `Fin (f + f + c)` first-order
reduction using `pseudoMassMatrixFin`. -/
theorem isSecondOrderMultibodySol_iff_isFirstOrderDAESol_fin {f c : ℕ}
    (M : Matrix (Fin f) (Fin f) ℝ)
    (h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ)
    (g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ))
    {q v : ℝ → Fin f → ℝ} {lam : ℝ → Fin c → ℝ}
    (hlam : Differentiable ℝ lam) :
    IsSecondOrderMultibodySol M h W g q v lam ↔
      IsFirstOrderDAESol (pseudoMassMatrixFin M c)
        (fun t y ↦ multibodyRHS h W g t (y ∘ stateSumEquiv f c) ∘ (stateSumEquiv f c).symm)
        (fun t ↦ multibodyState (q t) (v t) (lam t) ∘ (stateSumEquiv f c).symm) := by
  rw [isSecondOrderMultibodySol_iff_isFirstOrderDAESol M h W g hlam, pseudoMassMatrixFin_def,
    isFirstOrderDAESol_reindex_iff]

end SecondAndFirstOrderDAEs

section RankAndPeriodicity

/-- Whenever the mechanical mass matrix `M` is invertible, the pseudo-mass matrix
`diag(I_f, M, 0_c)` has rank `2 * f`. -/
theorem rank_pseudoMassMatrix_of_isUnit {f : ℕ} {M : Matrix (Fin f) (Fin f) ℝ}
    (hM : IsUnit M) (c : ℕ) :
    (pseudoMassMatrix M c).rank = 2 * f := by
  let e := (Equiv.sumAssoc (Fin f) (Fin f) (Fin c)).symm
  have hre : (pseudoMassMatrix M c).reindex e e =
      Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix (Fin f) (Fin f) ℝ) 0 0 M) 0 0
        (0 : Matrix (Fin c) (Fin c) ℝ) := by
    ext ((i | i) | i) ((j | j) | j) <;> rfl
  let U : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin f) (Fin f) ℝ) 0 0 M
  have hU_det : IsUnit U.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  let L : Matrix ((Fin f ⊕ Fin f) ⊕ Fin c) ((Fin f ⊕ Fin f) ⊕ Fin c) ℝ :=
    Matrix.fromBlocks U 0 0 (1 : Matrix (Fin c) (Fin c) ℝ)
  have hL_det : IsUnit L.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hU_det
  let D : Matrix ((Fin f ⊕ Fin f) ⊕ Fin c) ((Fin f ⊕ Fin f) ⊕ Fin c) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)))
  have hD : D = Matrix.fromBlocks (1 : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ) 0 0
      (0 : Matrix (Fin c) (Fin c) ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal]
  have hmul : L * D = (pseudoMassMatrix M c).reindex e e := by
    rw [hre, hD]
    dsimp [L]
    rw [Matrix.fromBlocks_multiply]
    simp [U]
  rw [← Matrix.rank_reindex e e (pseudoMassMatrix M c), ← hmul,
    Matrix.rank_mul_eq_right_of_isUnit_det L D hL_det, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : (Fin f ⊕ Fin f) ⊕ Fin c //
      Sum.elim (fun _ : Fin f ⊕ Fin f ↦ (1 : ℝ)) (fun _ : Fin c ↦ (0 : ℝ)) i ≠ 0} =
      Fintype.card (Fin f ⊕ Fin f) := by
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦ match i with
          | Sum.inl x => x
          | Sum.inr _ => False.elim (hi rfl)
        invFun := fun x ↦ ⟨Sum.inl x, one_ne_zero⟩
        left_inv := fun ⟨i, hi⟩ ↦ match i with
          | Sum.inl _ => rfl
          | Sum.inr _ => False.elim (hi rfl)
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- If the mass matrix `M` is positive definite, the pseudo-mass matrix `diag(I_f, M, 0_c)` has rank
`2 * f`. -/
theorem rank_pseudoMassMatrix_of_posDef {f : ℕ} {M : Matrix (Fin f) (Fin f) ℝ}
    (hM : M.PosDef) (c : ℕ) :
    (pseudoMassMatrix M c).rank = 2 * f :=
  rank_pseudoMassMatrix_of_isUnit hM.isUnit c

/-- If the mass matrix `M` is positive definite, the flat reindexed pseudo-mass matrix
`pseudoMassMatrixFin M c` of size `n = 2 * f + c` has rank `2 * f`. -/
theorem rank_pseudoMassMatrixFin_of_posDef {f : ℕ} {M : Matrix (Fin f) (Fin f) ℝ}
    (hM : M.PosDef) (c : ℕ) :
    (pseudoMassMatrixFin M c).rank = 2 * f := by
  rw [pseudoMassMatrixFin_def, Matrix.rank_reindex, rank_pseudoMassMatrix_of_posDef hM c]

/-- Matching `rank(A) = 2f = n - c` for `n = f + f + c` when `M` is positive definite. -/
theorem rank_pseudoMassMatrixFin_eq_sub {f : ℕ} {M : Matrix (Fin f) (Fin f) ℝ}
    (hM : M.PosDef) (c : ℕ) :
    (pseudoMassMatrixFin M c).rank = (f + f + c) - c := by
  rw [rank_pseudoMassMatrixFin_of_posDef hM c, Nat.add_sub_cancel, two_mul]

/-- If `h`, `W`, and `g` are `T`-periodic in time `t`, then `t ↦ multibodyRHS h W g t x` is
`T`-periodic for every state `x`. -/
theorem periodic_multibodyRHS {f c : ℕ}
    {h : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin f → ℝ)}
    {W : ℝ → (Fin f → ℝ) → Matrix (Fin f) (Fin c) ℝ}
    {g : ℝ → (Fin f → ℝ) → (Fin f → ℝ) → (Fin c → ℝ) → (Fin c → ℝ)}
    {T : ℝ}
    (hh : ∀ q v, Function.Periodic (fun t ↦ h t q v) T)
    (hW : ∀ q, Function.Periodic (fun t ↦ W t q) T)
    (hg : ∀ q v lam, Function.Periodic (fun t ↦ g t q v lam) T)
    (x : Fin f ⊕ Fin f ⊕ Fin c → ℝ) :
    Function.Periodic (fun t ↦ multibodyRHS h W g t x) T := by
  intro t
  have hh' := hh (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) t
  have hW' := hW (x ∘ Sum.inl) t
  have hg' := hg (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr) t
  simp only [multibodyRHS_def, hh', hW', hg']

end RankAndPeriodicity

/-! ## 2. Coulomb Friction Inclusion, Proximal Point Equation, and Smoothed Regularization -/

section CoulombFriction

/-- Nonsmooth set-valued Coulomb friction law `-λ_T ∈ μ * λ_N • Sgn(γ_T)` using
`ODE.setValuedSgn`. -/
def coulombInclusionLaw (μ lamN γT lamT : ℝ) : Prop :=
  -lamT ∈ (μ * lamN) • ODE.setValuedSgn γT

/-- Definitional unfolding of `coulombInclusionLaw`. -/
theorem coulombInclusionLaw_def (μ lamN γT lamT : ℝ) :
    coulombInclusionLaw μ lamN γT lamT = (-lamT ∈ (μ * lamN) • ODE.setValuedSgn γT) := by rfl

/-- Characterization of `coulombInclusionLaw`. -/
@[simp, grind =]
theorem coulombInclusionLaw_iff {μ lamN γT lamT : ℝ} :
    coulombInclusionLaw μ lamN γT lamT ↔ -lamT ∈ (μ * lamN) • ODE.setValuedSgn γT := Iff.rfl

/-- Algebraic characterization of the Coulomb friction inclusion for nonnegative `μ` and `λ_N`:
`|λ_T| ≤ μ * λ_N` and `γ_T * (-λ_T) = |γ_T| * (μ * λ_N)`. -/
theorem coulombInclusionLaw_iff_abs_le_and_mul_eq {μ lamN γT lamT : ℝ}
    (hμ : 0 ≤ μ) (hlamN : 0 ≤ lamN) :
    coulombInclusionLaw μ lamN γT lamT ↔
      |lamT| ≤ μ * lamN ∧ γT * (-lamT) = |γT| * (μ * lamN) := by
  have hF : 0 ≤ μ * lamN := mul_nonneg hμ hlamN
  rw [coulombInclusionLaw_iff, Set.mem_smul_set]
  constructor
  · rintro ⟨η, hη, hmul⟩
    rw [ODE.mem_setValuedSgn_iff] at hη
    have heq : (μ * lamN) * η = -lamT := hmul
    refine ⟨?_, ?_⟩
    · rw [← abs_neg lamT, ← heq, abs_mul, abs_of_nonneg hF]
      exact mul_le_of_le_one_right hF hη.1
    · calc γT * (-lamT) = γT * ((μ * lamN) * η) := by rw [heq]
        _ = (γT * η) * (μ * lamN) := by ring
        _ = |γT| * (μ * lamN) := by rw [hη.2]
  · rintro ⟨habs, hmul⟩
    rcases hF.eq_or_lt with hF0 | hFpos
    · have hlam0 : lamT = 0 :=
        abs_eq_zero.mp (le_antisymm (habs.trans_eq hF0.symm) (abs_nonneg _))
      refine ⟨ODE.scalarSgn γT, ODE.scalarSgn_mem_setValuedSgn γT, ?_⟩
      simp [← hF0, hlam0]
    · refine ⟨-lamT / (μ * lamN), ODE.mem_setValuedSgn_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [abs_div, abs_neg, abs_of_pos hFpos]
        exact div_le_one_of_le₀ habs hFpos.le
      · rw [mul_div_assoc', hmul, mul_div_cancel_right₀ _ hFpos.ne']
      · exact mul_div_cancel₀ (-lamT) hFpos.ne'

/-- Positive-velocity sliding law (`γ_T > 0`): `λ_T = -(μ * λ_N)`. -/
theorem coulombInclusionLaw_of_pos {μ lamN γT lamT : ℝ}
    (hμ : 0 ≤ μ) (hlamN : 0 ≤ lamN) (hγ : 0 < γT) :
    coulombInclusionLaw μ lamN γT lamT ↔ lamT = -(μ * lamN) := by
  rw [coulombInclusionLaw_iff_abs_le_and_mul_eq hμ hlamN, abs_of_pos hγ]
  constructor
  · rintro ⟨_, hmul⟩
    have hneg : -lamT = μ * lamN := mul_left_cancel₀ hγ.ne' hmul
    linarith
  · rintro rfl
    refine ⟨?_, by ring⟩
    rw [abs_neg, abs_of_nonneg (mul_nonneg hμ hlamN)]

/-- Negative-velocity sliding law (`γ_T < 0`): `λ_T = μ * λ_N`. -/
theorem coulombInclusionLaw_of_neg {μ lamN γT lamT : ℝ}
    (hμ : 0 ≤ μ) (hlamN : 0 ≤ lamN) (hγ : γT < 0) :
    coulombInclusionLaw μ lamN γT lamT ↔ lamT = μ * lamN := by
  rw [coulombInclusionLaw_iff_abs_le_and_mul_eq hμ hlamN, abs_of_neg hγ]
  constructor
  · rintro ⟨_, hmul⟩
    have hneg : -lamT = -(μ * lamN) := mul_left_cancel₀ hγ.ne (by linarith)
    linarith
  · rintro rfl
    refine ⟨?_, by ring⟩
    rw [abs_of_nonneg (mul_nonneg hμ hlamN)]

/-- Sticking friction law (`γ_T = 0`): `λ_T` may take any value in `[-(μ * λ_N), μ * λ_N]`. -/
theorem coulombInclusionLaw_zero {μ lamN lamT : ℝ} (hμ : 0 ≤ μ) (hlamN : 0 ≤ lamN) :
    coulombInclusionLaw μ lamN 0 lamT ↔ lamT ∈ Set.Icc (-(μ * lamN)) (μ * lamN) := by
  rw [coulombInclusionLaw_iff_abs_le_and_mul_eq hμ hlamN]
  simp [abs_le]

/-- Proximal point equation residual
`γ_T + min(0, ρ(λ_T + μ λ_N) - γ_T) + max(0, ρ(λ_T - μ λ_N) - γ_T)`
for planar Coulomb friction. -/
def coulombProximalResidual (μ ρ lamN γT lamT : ℝ) : ℝ :=
  γT + min 0 (ρ * (lamT + μ * lamN) - γT) + max 0 (ρ * (lamT - μ * lamN) - γT)

/-- Definitional unfolding of `coulombProximalResidual`. -/
theorem coulombProximalResidual_def (μ ρ lamN γT lamT : ℝ) :
    coulombProximalResidual μ ρ lamN γT lamT =
      γT + min 0 (ρ * (lamT + μ * lamN) - γT) + max 0 (ρ * (lamT - μ * lamN) - γT) := by rfl

/-- At most one of the `min` and `max` terms in `coulombProximalResidual` is nonzero
when `0 ≤ μ`, `0 < ρ`, and `0 ≤ λ_N`. -/
theorem coulombProximalResidual_min_eq_zero_or_max_eq_zero {μ ρ lamN γT lamT : ℝ}
    (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hlamN : 0 ≤ lamN) :
    min 0 (ρ * (lamT + μ * lamN) - γT) = 0 ∨ max 0 (ρ * (lamT - μ * lamN) - γT) = 0 := by
  have hle : ρ * (lamT - μ * lamN) - γT ≤ ρ * (lamT + μ * lamN) - γT := by
    have hF : 0 ≤ μ * lamN := mul_nonneg hμ hlamN
    nlinarith
  rcases le_total 0 (ρ * (lamT + μ * lamN) - γT) with ha | ha
  · exact Or.inl (min_eq_left ha)
  · exact Or.inr (max_eq_left (hle.trans ha))

/-- Exact equivalence between the set-valued Coulomb friction inclusion and the proximal point
residual equation `coulombProximalResidual μ ρ lamN γT lamT = 0`, covering all cases including
`λ_N = 0` and `γ_T = 0`. -/
theorem coulombInclusionLaw_iff_coulombProximalResidual_eq_zero {μ ρ lamN γT lamT : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hlamN : 0 ≤ lamN) :
    coulombInclusionLaw μ lamN γT lamT ↔ coulombProximalResidual μ ρ lamN γT lamT = 0 := by
  have hF : 0 ≤ μ * lamN := mul_nonneg hμ.le hlamN
  rw [coulombInclusionLaw_iff_abs_le_and_mul_eq hμ.le hlamN, coulombProximalResidual_def]
  set a : ℝ := ρ * (lamT + μ * lamN) - γT
  set b : ℝ := ρ * (lamT - μ * lamN) - γT
  have hba : b ≤ a := by
    dsimp [a, b]
    nlinarith
  rcases le_or_gt a 0 with ha | ha
  · have hb : b ≤ 0 := hba.trans ha
    rw [min_eq_right ha, max_eq_left hb]
    have hres : γT + a + 0 = ρ * (lamT + μ * lamN) := by dsimp [a]; ring
    rw [hres, mul_eq_zero, or_iff_right hρ.ne']
    constructor
    · rintro ⟨habs, hmul⟩
      rcases lt_trichotomy γT 0 with hγ | rfl | hγ
      · rw [abs_of_neg hγ] at hmul
        have hneg : -lamT = -(μ * lamN) := mul_left_cancel₀ hγ.ne (by linarith)
        have hlam : lamT = μ * lamN := by linarith
        have hle0 : ρ * (2 * (μ * lamN)) - γT ≤ 0 := by
          have : a = ρ * (2 * (μ * lamN)) - γT := by dsimp [a]; rw [hlam]; ring
          linarith
        have hzero : μ * lamN = 0 := by nlinarith
        linarith
      · have hle0 : ρ * (lamT + μ * lamN) ≤ 0 := by simpa [a] using ha
        have hge : -(μ * lamN) ≤ lamT := (abs_le.mp habs).1
        have hge0 : 0 ≤ ρ * (lamT + μ * lamN) := mul_nonneg hρ.le (by linarith)
        have hzero : ρ * (lamT + μ * lamN) = 0 := le_antisymm hle0 hge0
        exact (mul_eq_zero.mp hzero).resolve_left hρ.ne'
      · rw [abs_of_pos hγ] at hmul
        have hneg : -lamT = μ * lamN := mul_left_cancel₀ hγ.ne' hmul
        linarith
    · intro hsum
      have hlam : lamT = -(μ * lamN) := eq_neg_of_add_eq_zero_left hsum
      have hγ : 0 ≤ γT := by
        have : -γT ≤ 0 := by simpa [a, hsum] using ha
        linarith
      rw [hlam, abs_neg, abs_of_nonneg hF, abs_of_nonneg hγ]
      exact ⟨le_rfl, by ring⟩
  · rcases le_or_gt 0 b with hb | hb
    · rw [min_eq_left ha.le, max_eq_right hb]
      have hres : γT + 0 + b = ρ * (lamT - μ * lamN) := by dsimp [b]; ring
      rw [hres, mul_eq_zero, or_iff_right hρ.ne']
      constructor
      · rintro ⟨habs, hmul⟩
        rcases lt_trichotomy γT 0 with hγ | rfl | hγ
        · rw [abs_of_neg hγ] at hmul
          have hneg : -lamT = -(μ * lamN) := mul_left_cancel₀ hγ.ne (by linarith)
          linarith
        · have hge0 : 0 ≤ ρ * (lamT - μ * lamN) := by simpa [b] using hb
          have hle : lamT ≤ μ * lamN := (abs_le.mp habs).2
          have hle0 : ρ * (lamT - μ * lamN) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith)
          have hzero : ρ * (lamT - μ * lamN) = 0 := le_antisymm hle0 hge0
          exact (mul_eq_zero.mp hzero).resolve_left hρ.ne'
        · rw [abs_of_pos hγ] at hmul
          have hneg : -lamT = μ * lamN := mul_left_cancel₀ hγ.ne' hmul
          have hlam : lamT = -(μ * lamN) := by linarith
          have hge0 : 0 ≤ ρ * (-(2 * (μ * lamN))) - γT := by
            have : b = ρ * (-(2 * (μ * lamN))) - γT := by dsimp [b]; rw [hlam]; ring
            linarith
          nlinarith
      · intro hdiff
        have hlam : lamT = μ * lamN := sub_eq_zero.mp hdiff
        have hγ : γT ≤ 0 := by
          have : 0 ≤ -γT := by simpa [b, hdiff] using hb
          linarith
        rw [hlam, abs_of_nonneg hF, abs_of_nonpos hγ]
        exact ⟨le_rfl, by ring⟩
    · rw [min_eq_left ha.le, max_eq_left hb.le, add_zero, add_zero]
      constructor
      · rintro ⟨habs, hmul⟩
        rcases lt_trichotomy γT 0 with hγ | rfl | hγ
        · rw [abs_of_neg hγ] at hmul
          have hlam : lamT = μ * lamN := by
            have hneg : -lamT = -(μ * lamN) := mul_left_cancel₀ hγ.ne (by linarith)
            linarith
          exfalso
          have : 0 ≤ b := by dsimp [b]; rw [hlam]; linarith
          linarith
        · rfl
        · rw [abs_of_pos hγ] at hmul
          have hlam : lamT = -(μ * lamN) := by
            have hneg : -lamT = μ * lamN := mul_left_cancel₀ hγ.ne' hmul
            linarith
          exfalso
          have : a ≤ 0 := by dsimp [a]; rw [hlam]; linarith
          linarith
      · rintro rfl
        have ha0 : 0 < ρ * (lamT + μ * lamN) := by simpa [a] using ha
        have hb0 : ρ * (lamT - μ * lamN) < 0 := by simpa [b] using hb
        have h1 : -(μ * lamN) < lamT := by nlinarith
        have h2 : lamT < μ * lamN := by nlinarith
        refine ⟨abs_le.mpr ⟨h1.le, h2.le⟩, by simp⟩

/-- Residual of the smoothed Coulomb friction regularization
`-λ_T - μ * λ_N * tanh(α * γ_T) = 0`. -/
noncomputable def coulombSmoothedResidual (μ lamN α γT lamT : ℝ) : ℝ :=
  -lamT - μ * lamN * Real.tanh (α * γT)

/-- Definitional unfolding of `coulombSmoothedResidual`. -/
theorem coulombSmoothedResidual_def (μ lamN α γT lamT : ℝ) :
    coulombSmoothedResidual μ lamN α γT lamT = -lamT - μ * lamN * Real.tanh (α * γT) := by rfl

/-- Zero-residual characterization for `coulombSmoothedResidual`. -/
theorem coulombSmoothedResidual_eq_zero_iff (μ lamN α γT lamT : ℝ) :
    coulombSmoothedResidual μ lamN α γT lamT = 0 ↔ -lamT = μ * lamN * Real.tanh (α * γT) := by
  rw [coulombSmoothedResidual_def, sub_eq_zero]

/-- Any pair satisfying the smoothed Coulomb equation `-λ_T = μ * λ_N * tanh(α * γ_T)` with
`0 ≤ μ` and `0 ≤ λ_N` lies inside the Coulomb friction bound `|-λ_T| ≤ μ * λ_N`. -/
theorem abs_neg_le_of_coulombSmoothedResidual_eq_zero {μ lamN α γT lamT : ℝ}
    (hμ : 0 ≤ μ) (hlamN : 0 ≤ lamN)
    (h : coulombSmoothedResidual μ lamN α γT lamT = 0) :
    |-lamT| ≤ μ * lamN := by
  rw [coulombSmoothedResidual_eq_zero_iff] at h
  have hF : 0 ≤ μ * lamN := mul_nonneg hμ hlamN
  rw [h, abs_mul, abs_of_nonneg hF]
  exact mul_le_of_le_one_right hF (Real.abs_tanh_lt_one (α * γT)).le

/-- For strictly positive `μ` and `λ_N`, the smoothed Coulomb equation never attains the boundary
friction values `±μ * λ_N` at finite velocity: `|-λ_T| < μ * λ_N`. -/
theorem abs_neg_lt_of_coulombSmoothedResidual_eq_zero {μ lamN α γT lamT : ℝ}
    (hμ : 0 < μ) (hlamN : 0 < lamN)
    (h : coulombSmoothedResidual μ lamN α γT lamT = 0) :
    |-lamT| < μ * lamN := by
  rw [coulombSmoothedResidual_eq_zero_iff] at h
  have hF : 0 < μ * lamN := mul_pos hμ hlamN
  rw [h, abs_mul, abs_of_pos hF]
  exact mul_lt_of_lt_one_right hF (Real.abs_tanh_lt_one (α * γT))

/-- At zero relative velocity (`γ_T = 0`), the smoothed Coulomb residual vanishes if and only if
`λ_T = 0`. -/
theorem coulombSmoothedResidual_zero_eq_zero_iff (μ lamN α lamT : ℝ) :
    coulombSmoothedResidual μ lamN α 0 lamT = 0 ↔ lamT = 0 := by
  simp [coulombSmoothedResidual_def]

/-- At sticking (`γ_T = 0`), the smoothed Coulomb equation forces `λ_T = 0`. -/
theorem eq_zero_of_coulombSmoothedResidual_zero {μ lamN α lamT : ℝ}
    (h : coulombSmoothedResidual μ lamN α 0 lamT = 0) :
    lamT = 0 :=
  (coulombSmoothedResidual_zero_eq_zero_iff μ lamN α lamT).mp h

/-- Qualitative separation at sticking (`γ_T = 0`): for `0 < μ` and `0 < λ_N`, the set-valued
Coulomb inclusion admits nonzero sticking forces in `[-μ * λ_N, μ * λ_N]` that violate the
smoothed `tanh` equation for every regularization slope `α`. -/
theorem exists_sticking_coulombInclusionLaw_ne_smoothed {μ lamN : ℝ}
    (hμ : 0 < μ) (hlamN : 0 < lamN) :
    ∃ lamT : ℝ, coulombInclusionLaw μ lamN 0 lamT ∧
      ∀ α : ℝ, coulombSmoothedResidual μ lamN α 0 lamT ≠ 0 := by
  refine ⟨μ * lamN, ?_, fun α h ↦ ?_⟩
  · rw [coulombInclusionLaw_zero hμ.le hlamN.le, Set.mem_Icc]
    have hF : 0 < μ * lamN := mul_pos hμ hlamN
    exact ⟨by linarith, le_rfl⟩
  · have hzero := eq_zero_of_coulombSmoothedResidual_zero h
    exact (mul_pos hμ hlamN).ne' hzero

end CoulombFriction

/-! ## 3. Intended-Domain Witness (`f = 1, c = 1` Frictional Multibody System) -/

section Witness

/-- Concrete positive definite `1 × 1` mass matrix `M = [2]`. -/
def witnessMassMatrix : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 2

/-- Definitional unfolding of `witnessMassMatrix`. -/
theorem witnessMassMatrix_def :
    witnessMassMatrix = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := by rfl

@[simp]
theorem witnessMassMatrix_apply (i j : Fin 1) : witnessMassMatrix i j = 2 := by rfl

/-- Positive definiteness of `witnessMassMatrix`. -/
theorem witnessMassMatrix_posDef : witnessMassMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i
    fin_cases j
    rfl
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hval : star x ⬝ᵥ (witnessMassMatrix *ᵥ x) = 2 * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]
      ring
    rw [hval]
    positivity

/-- Rank `2 * 1 = 2` of the `1`-DOF, `1`-constraint pseudo-mass matrix and its flat `Fin 3`
reindexing. -/
theorem witness_pseudoMassMatrix_rank :
    (pseudoMassMatrix witnessMassMatrix 1).rank = 2 ∧
      (pseudoMassMatrixFin witnessMassMatrix 1).rank = 2 :=
  ⟨rank_pseudoMassMatrix_of_posDef witnessMassMatrix_posDef 1,
    rank_pseudoMassMatrixFin_of_posDef witnessMassMatrix_posDef 1⟩

/-- Concrete `f = 1, c = 1` frictional multibody witness exhibiting:
1. rank `2` of `pseudoMassMatrix witnessMassMatrix 1` and `pseudoMassMatrixFin witnessMassMatrix 1`;
2. a nontrivial sticking trajectory (`γ_T = 0`, `λ_T = -1 ≠ 0`) solving both the second-order
   DAE and its first-order reduction, verifying the proximal/inclusion equivalence and violating the
   smoothed `tanh` equation for every `α`;
3. a sliding trajectory (`γ_T = 1 > 0`, `λ_T = -2`) solving both the second-order DAE and its
   first-order reduction via the proximal equation;
4. a negative Coulomb benchmark (`(γ_T, λ_T) = (1, 0)`) violating both the inclusion and the
   proximal residual; and
5. `2π`-periodicity of the harmonic-excitation RHS via `periodic_multibodyRHS`. -/
theorem witness_multibody_sticking_sliding :
    let W : ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let g : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ _ v lam _ ↦ coulombProximalResidual (1 / 2) 1 4 (v 0) (lam 0)
    let hStick : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ _ ↦ 1
    let qStick : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let vStick : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let lamStick : ℝ → Fin 1 → ℝ := fun _ _ ↦ -1
    let hSlide : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ _ ↦ 2
    let qSlide : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    let vSlide : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let lamSlide : ℝ → Fin 1 → ℝ := fun _ _ ↦ -2
    let hPer : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t _ _ _ ↦ 2 + Real.cos t
    witnessMassMatrix.PosDef ∧
      (pseudoMassMatrix witnessMassMatrix 1).rank = 2 ∧
      (pseudoMassMatrixFin witnessMassMatrix 1).rank = 2 ∧
      IsSecondOrderMultibodySol witnessMassMatrix hStick W g qStick vStick lamStick ∧
      IsFirstOrderDAESol (pseudoMassMatrix witnessMassMatrix 1) (multibodyRHS hStick W g)
        (fun t ↦ multibodyState (qStick t) (vStick t) (lamStick t)) ∧
      (coulombInclusionLaw (1 / 2) 4 0 (-1) ∧
        coulombProximalResidual (1 / 2) 1 4 0 (-1) = 0 ∧
        ∀ α : ℝ, coulombSmoothedResidual (1 / 2) 4 α 0 (-1) ≠ 0) ∧
      IsSecondOrderMultibodySol witnessMassMatrix hSlide W g qSlide vSlide lamSlide ∧
      IsFirstOrderDAESol (pseudoMassMatrix witnessMassMatrix 1) (multibodyRHS hSlide W g)
        (fun t ↦ multibodyState (qSlide t) (vSlide t) (lamSlide t)) ∧
      (coulombInclusionLaw (1 / 2) 4 1 (-2) ∧
        coulombProximalResidual (1 / 2) 1 4 1 (-2) = 0) ∧
      (¬ coulombInclusionLaw (1 / 2) 4 1 0 ∧
        coulombProximalResidual (1 / 2) 1 4 1 0 ≠ 0) ∧
      (∀ x, Function.Periodic (fun t ↦ multibodyRHS hPer W g t x) (2 * Real.pi)) := by
  intro W g hStick qStick vStick lamStick hSlide qSlide vSlide lamSlide hPer
  have hμ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hlamN : (0 : ℝ) ≤ 4 := by norm_num
  have hProxStick : coulombProximalResidual (1 / 2) 1 4 0 (-1) = 0 := by
    rw [coulombProximalResidual_def]
    norm_num
  have hIncStick : coulombInclusionLaw (1 / 2) 4 0 (-1) :=
    (coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ hρ hlamN).mpr hProxStick
  have hProxSlide : coulombProximalResidual (1 / 2) 1 4 1 (-2) = 0 := by
    rw [coulombProximalResidual_def]
    norm_num
  have hIncSlide : coulombInclusionLaw (1 / 2) 4 1 (-2) :=
    (coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ hρ hlamN).mpr hProxSlide
  have hSolStick :
      IsSecondOrderMultibodySol witnessMassMatrix hStick W g qStick vStick lamStick := by
    rw [isSecondOrderMultibodySol_iff]
    intro t
    refine ⟨hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t (1 : ℝ),
      ⟨fun _ ↦ 0, hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t (0 : ℝ), ?_⟩, ?_⟩
    · ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, hStick, W, lamStick]
    · ext i
      fin_cases i
      simpa [g, vStick, lamStick] using hProxStick
  have hSolSlide :
      IsSecondOrderMultibodySol witnessMassMatrix hSlide W g qSlide vSlide lamSlide := by
    rw [isSecondOrderMultibodySol_iff]
    intro t
    refine ⟨hasDerivAt_pi.mpr fun _ ↦ by dsimp only [qSlide, vSlide]; exact hasDerivAt_id t,
      ⟨fun _ ↦ 0, hasDerivAt_pi.mpr fun _ ↦ by dsimp only [vSlide]; exact hasDerivAt_const t 1,
        ?_⟩, ?_⟩
    · ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, hSlide, W, lamSlide]
    · ext i
      fin_cases i
      simpa [g, vSlide, lamSlide] using hProxSlide
  refine ⟨witnessMassMatrix_posDef,
    witness_pseudoMassMatrix_rank.1,
    witness_pseudoMassMatrix_rank.2,
    hSolStick,
    (isSecondOrderMultibodySol_iff_isFirstOrderDAESol witnessMassMatrix hStick W g
      (differentiable_const _)).mp hSolStick,
    ⟨hIncStick, hProxStick, fun α hsm ↦ by
      have h0 := eq_zero_of_coulombSmoothedResidual_zero hsm
      norm_num at h0⟩,
    hSolSlide,
    (isSecondOrderMultibodySol_iff_isFirstOrderDAESol witnessMassMatrix hSlide W g
      (differentiable_const _)).mp hSolSlide,
    ⟨hIncSlide, hProxSlide⟩,
    ⟨?_, ?_⟩,
    fun x ↦ periodic_multibodyRHS
      (fun _ _ u ↦ by simp [hPer, Real.cos_add_two_pi])
      (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl)
      x⟩
  · rw [coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ hρ hlamN,
      coulombProximalResidual_def]
    norm_num
  · rw [coulombProximalResidual_def]
    norm_num

end Witness

end Papers.arxiv_2607_17339
