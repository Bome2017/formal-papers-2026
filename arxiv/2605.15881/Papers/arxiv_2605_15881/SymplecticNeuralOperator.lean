module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15881.GradientNeuralFunctional
public import Papers.arxiv_2605_15881.SymplecticOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Fourier.Kronecker

/-!
# The Architecture of Symplectic Neural Operators

Multi-layer Symplectic Neural Operator (SNO) architecture on canonical Hilbert phase spaces and
concrete Fourier neural-operator realizations on $\mathbb{T}^n$, under standard Lean axioms:

1. **Gradient shear blocks**: `upperGradientShearBlock`, `lowerGradientShearBlock`, and two-shear
   step `snoShearStep` ($\mathcal{T}^{\mathrm{up}} \circ \mathcal{T}^{\mathrm{low}}$) on
   `CanonicalPhaseSpace H`, with explicit $C^1$ inverses, Fréchet derivatives, and symplecticity.
2. **$L$-layer Symplectic Neural Operator**: alternating composition `symplecticNeuralOperator`,
   hidden-state trajectory `snoStateSeq`, structure preservation
   (`isSymplectomorphism_symplecticNeuralOperator`, pullback conservation, Hilbert-adjoint
   Jacobian identity $(D\mathrm{SNO})^* J (D\mathrm{SNO}) = J$), backward-in-time $C^1$
   symplectomorphism invertibility, and multi-step `rollout` symplecticity.
3. **Torus & finite-mode realizations and infinite-dimensional witness**:
   `torusSymplecticNeuralOperator`, unconditional `finiteModeSymplecticNeuralOperator`, and the
   non-identity non-affine infinite-dimensional $C^1$ symplectomorphism `concreteTorusSNO` on
   `CanonicalPhaseSpace (TorusL2Real 1 1)`.

## Source correspondence
* `arXiv:2605.15881v1`, Section 4.4 (`\label{subsec:arch-sympno}`,
  `template.tex` lines 817–857) and Section 1 (`template.tex` lines 274–279).

## Formalization Notes
None beyond the $L^2 \to L^\infty$ smoothing condition for $C^2$ regularity of
`neuralEnergyFunctional` documented in `GradientNeuralFunctional`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_15881
open UnitAddTorus MeasureTheory Filter Set SymplecticGeometry TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Topology

/-! ### 1. Gradient Shear Blocks on Canonical Hilbert Phase Space -/

section GradientShearBlocks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
section UpperBlock
variable (E_q : H → ℝ) (hEq : ContDiff ℝ 2 E_q)
/-- Upper gradient shear block $\mathcal{T}^{\mathrm{up}}(q, p) = (q + \nabla E^q(p), p)$. -/
def upperGradientShearBlock :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H := nonlinearUpperShear E_q hEq
/-- Definitional unfolding of `upperGradientShearBlock`. -/
theorem upperGradientShearBlock_def :
    upperGradientShearBlock E_q hEq = nonlinearUpperShear E_q hEq := by rfl
/-- Pointwise evaluation of `upperGradientShearBlock`. -/
@[simp] theorem upperGradientShearBlock_apply (u : CanonicalPhaseSpace H) :
    upperGradientShearBlock E_q hEq u =
      WithLp.toLp 2 (u.ofLp.1 + gradient E_q u.ofLp.2, u.ofLp.2) :=
  nonlinearUpperShear_apply E_q hEq u
/-- Explicit $C^1$ inverse $(\mathcal{T}^{\mathrm{up}})^{-1}(q, p) = (q - \nabla E^q(p), p)$. -/
@[simp] theorem upperGradientShearBlock_symm_apply (u : CanonicalPhaseSpace H) :
    (upperGradientShearBlock E_q hEq).symm u =
      WithLp.toLp 2 (u.ofLp.1 - gradient E_q u.ofLp.2, u.ofLp.2) :=
  nonlinearUpperShear_symm_apply E_q hEq u
/-- Fréchet derivative of `upperGradientShearBlock` as a linear upper shear. -/
theorem fderiv_upperGradientShearBlock (u : CanonicalPhaseSpace H) :
    fderiv ℝ (upperGradientShearBlock E_q hEq) u =
      (linearUpperShear (fderiv ℝ (gradient E_q) u.ofLp.2)).toContinuousLinearMap := by
  have hfun : ⇑(upperGradientShearBlock E_q hEq) =
      ⇑(nonlinearUpperShearOfMap (gradient E_q) (hEq.gradient_right (by norm_num))) :=
    funext fun v ↦ (upperGradientShearBlock_apply E_q hEq v).trans
      (nonlinearUpperShearOfMap_apply _ _ v).symm
  rw [hfun]; exact fderiv_nonlinearUpperShearOfMap (gradient E_q) _ u
/-- Every `upperGradientShearBlock` for $C^2$ $E^q$ is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_upperGradientShearBlock :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (upperGradientShearBlock E_q hEq) :=
  isSymplectomorphism_nonlinearUpperShear_of_contDiff E_q hEq
/-- The inverse of `upperGradientShearBlock` is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_upperGradientShearBlock_symm :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (upperGradientShearBlock E_q hEq).symm :=
  isSymplectomorphism_c1_symm (isSymplectomorphism_upperGradientShearBlock E_q hEq)
end UpperBlock

section LowerBlock
variable (E_p : H → ℝ) (hEp : ContDiff ℝ 2 E_p)
/-- Lower gradient shear block $\mathcal{T}^{\mathrm{low}}(q, p) = (q, p + \nabla E^p(q))$. -/
def lowerGradientShearBlock :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H := nonlinearLowerShear E_p hEp
/-- Definitional unfolding of `lowerGradientShearBlock`. -/
theorem lowerGradientShearBlock_def :
    lowerGradientShearBlock E_p hEp = nonlinearLowerShear E_p hEp := by rfl
/-- Pointwise evaluation of `lowerGradientShearBlock`. -/
@[simp] theorem lowerGradientShearBlock_apply (u : CanonicalPhaseSpace H) :
    lowerGradientShearBlock E_p hEp u =
      WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 + gradient E_p u.ofLp.1) :=
  nonlinearLowerShear_apply E_p hEp u
/-- Explicit $C^1$ inverse $(\mathcal{T}^{\mathrm{low}})^{-1}(q, p) = (q, p - \nabla E^p(q))$. -/
@[simp] theorem lowerGradientShearBlock_symm_apply (u : CanonicalPhaseSpace H) :
    (lowerGradientShearBlock E_p hEp).symm u =
      WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 - gradient E_p u.ofLp.1) :=
  nonlinearLowerShear_symm_apply E_p hEp u
/-- Fréchet derivative of `lowerGradientShearBlock` as a linear lower shear. -/
theorem fderiv_lowerGradientShearBlock (u : CanonicalPhaseSpace H) :
    fderiv ℝ (lowerGradientShearBlock E_p hEp) u =
      (linearLowerShear (fderiv ℝ (gradient E_p) u.ofLp.1)).toContinuousLinearMap := by
  have hfun : ⇑(lowerGradientShearBlock E_p hEp) =
      ⇑(nonlinearLowerShearOfMap (gradient E_p) (hEp.gradient_right (by norm_num))) :=
    funext fun v ↦ (lowerGradientShearBlock_apply E_p hEp v).trans
      (nonlinearLowerShearOfMap_apply _ _ v).symm
  rw [hfun]; exact fderiv_nonlinearLowerShearOfMap (gradient E_p) _ u
/-- Every `lowerGradientShearBlock` for $C^2$ $E^p$ is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_lowerGradientShearBlock :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (lowerGradientShearBlock E_p hEp) :=
  isSymplectomorphism_nonlinearLowerShear_of_contDiff E_p hEp
/-- The inverse of `lowerGradientShearBlock` is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_lowerGradientShearBlock_symm :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (lowerGradientShearBlock E_p hEp).symm :=
  isSymplectomorphism_c1_symm (isSymplectomorphism_lowerGradientShearBlock E_p hEp)
end LowerBlock

section TwoShearStep
variable (E_q : H → ℝ) (hEq : ContDiff ℝ 2 E_q) (E_p : H → ℝ) (hEp : ContDiff ℝ 2 E_p)
/-- Single two-shear SNO step $\mathcal{T}^{\mathrm{up}} \circ \mathcal{T}^{\mathrm{low}}$. -/
def snoShearStep :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H :=
  (lowerGradientShearBlock E_p hEp).trans (upperGradientShearBlock E_q hEq)
/-- Definitional unfolding of `snoShearStep`. -/
theorem snoShearStep_def : snoShearStep E_q hEq E_p hEp =
    (lowerGradientShearBlock E_p hEp).trans (upperGradientShearBlock E_q hEq) := by rfl
/-- Function-level composition identity for `snoShearStep`. -/
theorem coe_snoShearStep : ⇑(snoShearStep E_q hEq E_p hEp) =
    ⇑(upperGradientShearBlock E_q hEq) ∘ ⇑(lowerGradientShearBlock E_p hEp) := by rfl
/-- Explicit update $(q, p) \mapsto (q + \nabla E^q(p + \nabla E^p(q)),\, p + \nabla E^p(q))$. -/
@[simp] theorem snoShearStep_apply (u : CanonicalPhaseSpace H) :
    snoShearStep E_q hEq E_p hEp u =
      WithLp.toLp 2 (u.ofLp.1 + gradient E_q (u.ofLp.2 + gradient E_p u.ofLp.1),
        u.ofLp.2 + gradient E_p u.ofLp.1) := by
  change upperGradientShearBlock E_q hEq (lowerGradientShearBlock E_p hEp u) = _; simp
/-- Explicit two-stage inverse of `snoShearStep`. -/
@[simp] theorem snoShearStep_symm_apply (u : CanonicalPhaseSpace H) :
    (snoShearStep E_q hEq E_p hEp).symm u =
      WithLp.toLp 2 (u.ofLp.1 - gradient E_q u.ofLp.2,
        u.ofLp.2 - gradient E_p (u.ofLp.1 - gradient E_q u.ofLp.2)) := by
  change (lowerGradientShearBlock E_p hEp).symm ((upperGradientShearBlock E_q hEq).symm u) = _
  simp
/-- Every `snoShearStep` is a $C^1$ symplectomorphism on `CanonicalPhaseSpace H`. -/
theorem isSymplectomorphism_snoShearStep :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (snoShearStep E_q hEq E_p hEp) :=
  isSymplectomorphism_c1_comp (isSymplectomorphism_lowerGradientShearBlock E_p hEp)
    (isSymplectomorphism_upperGradientShearBlock E_q hEq)
/-- The inverse of `snoShearStep` is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_snoShearStep_symm :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (snoShearStep E_q hEq E_p hEp).symm :=
  isSymplectomorphism_c1_symm (isSymplectomorphism_snoShearStep E_q hEq E_p hEp)
end TwoShearStep
end GradientShearBlocks

/-! ### 2. Multi-Layer Symplectic Neural Operator and Structure Preservation -/

section SymplecticNeuralOperator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **$L$-layer Symplectic Neural Operator** $\mathcal{T}^{\mathrm{up}}_L \circ
\mathcal{T}^{\mathrm{low}}_L \circ \cdots \circ \mathcal{T}^{\mathrm{up}}_1 \circ
\mathcal{T}^{\mathrm{low}}_1$ on `CanonicalPhaseSpace H`. -/
def symplecticNeuralOperator :
    (L : ℕ) → (E_q E_p : Fin L → H → ℝ) →
      (∀ ℓ : Fin L, ContDiff ℝ 2 (E_q ℓ)) → (∀ ℓ : Fin L, ContDiff ℝ 2 (E_p ℓ)) →
      CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
        CanonicalPhaseSpace H
  | 0, _, _, _, _ => Diffeomorph.refl 𝓘(ℝ, CanonicalPhaseSpace H) (CanonicalPhaseSpace H) 1
  | L + 1, E_q, E_p, hEq, hEp =>
      (symplecticNeuralOperator L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
        (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc)).trans
        (snoShearStep (E_q (Fin.last L)) (hEq (Fin.last L)) (E_p (Fin.last L)) (hEp (Fin.last L)))
/-- Base case $L = 0$: `symplecticNeuralOperator` is the identity $C^1$ diffeomorphism. -/
@[simp] theorem symplecticNeuralOperator_zero (E_q E_p : Fin 0 → H → ℝ)
    (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)) :
    symplecticNeuralOperator 0 E_q E_p hEq hEp =
      Diffeomorph.refl 𝓘(ℝ, CanonicalPhaseSpace H) (CanonicalPhaseSpace H) 1 := by rfl
/-- Single-layer case $L = 1$: `symplecticNeuralOperator 1` equals `snoShearStep` at index `0`. -/
@[simp] theorem symplecticNeuralOperator_one (E_q E_p : Fin 1 → H → ℝ)
    (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)) :
    symplecticNeuralOperator 1 E_q E_p hEq hEp = snoShearStep (E_q 0) (hEq 0) (E_p 0) (hEp 0) :=
  Diffeomorph.refl_trans _

section SuccLayer
variable (L : ℕ) (E_q E_p : Fin (L + 1) → H → ℝ)
  (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ))
/-- Top-layer recursion unfolding `symplecticNeuralOperator (L + 1)`. -/
theorem symplecticNeuralOperator_succ :
    symplecticNeuralOperator (L + 1) E_q E_p hEq hEp =
      (symplecticNeuralOperator L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
        (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc)).trans
        (snoShearStep (E_q (Fin.last L)) (hEq (Fin.last L))
          (E_p (Fin.last L)) (hEp (Fin.last L))) := by rfl
/-- Function-level alternating composition for `symplecticNeuralOperator (L + 1)`. -/
theorem coe_symplecticNeuralOperator_succ :
    ⇑(symplecticNeuralOperator (L + 1) E_q E_p hEq hEp) =
      ⇑(upperGradientShearBlock (E_q (Fin.last L)) (hEq (Fin.last L))) ∘
        ⇑(lowerGradientShearBlock (E_p (Fin.last L)) (hEp (Fin.last L))) ∘
          ⇑(symplecticNeuralOperator L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
            (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc)) := by rfl
/-- Reverse-order layer factorization of the exact $C^1$ inverse $(\mathrm{SNO}_{L+1})^{-1}$. -/
theorem symplecticNeuralOperator_symm_succ :
    (symplecticNeuralOperator (L + 1) E_q E_p hEq hEp).symm =
      (snoShearStep (E_q (Fin.last L)) (hEq (Fin.last L))
        (E_p (Fin.last L)) (hEp (Fin.last L))).symm.trans
        (symplecticNeuralOperator L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
          (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc)).symm := by rfl
end SuccLayer

/-- Input-side factorization peeling off layer `0` first. -/
theorem symplecticNeuralOperator_succ_first :
    ∀ (L : ℕ) (E_q E_p : Fin (L + 1) → H → ℝ)
      (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)),
      symplecticNeuralOperator (L + 1) E_q E_p hEq hEp =
        (snoShearStep (E_q 0) (hEq 0) (E_p 0) (hEp 0)).trans
          (symplecticNeuralOperator L (fun ℓ ↦ E_q ℓ.succ) (fun ℓ ↦ E_p ℓ.succ)
            (fun ℓ ↦ hEq ℓ.succ) (fun ℓ ↦ hEp ℓ.succ))
  | 0, _, _, _, _ => by simp
  | L + 1, E_q, E_p, hEq, hEp => by
      rw [symplecticNeuralOperator_succ (L + 1),
        symplecticNeuralOperator_succ_first L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
          (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc)]
      ext u; simp only [Diffeomorph.coe_trans, Function.comp_apply, symplecticNeuralOperator_succ,
        Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ]
/-- Top-layer decomposition for $L \ge 1$, isolating the terminal block at index $L - 1$. -/
theorem symplecticNeuralOperator_apply_of_one_le {L : ℕ} (hL : 1 ≤ L)
    (E_q E_p : Fin L → H → ℝ) (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ))
    (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)) (u : CanonicalPhaseSpace H) :
    symplecticNeuralOperator L E_q E_p hEq hEp u =
      snoShearStep (E_q ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩)
        (hEq ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) (E_p ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩)
        (hEp ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩)
        (symplecticNeuralOperator (L - 1)
          (fun ℓ ↦ E_q ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.sub_le L 1)⟩)
          (fun ℓ ↦ E_p ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.sub_le L 1)⟩)
          (fun ℓ ↦ hEq ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.sub_le L 1)⟩)
          (fun ℓ ↦ hEp ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.sub_le L 1)⟩) u) := by
  cases L with | zero => omega | succ _ => rfl

section StateSeq
variable (L : ℕ) (E_q E_p : Fin L → H → ℝ)
  (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ))
/-- $L$-step hidden-state sequence $u_0, \dots, u_L \in \mathbb{P}$. -/
def snoStateSeq (u₀ : CanonicalPhaseSpace H) : Fin (L + 1) → CanonicalPhaseSpace H :=
  Fin.induction u₀ fun ℓ u ↦ snoShearStep (E_q ℓ) (hEq ℓ) (E_p ℓ) (hEp ℓ) u
/-- Initial state of `snoStateSeq`. -/
@[simp] theorem snoStateSeq_zero (u₀ : CanonicalPhaseSpace H) :
    snoStateSeq L E_q E_p hEq hEp u₀ 0 = u₀ := Fin.induction_zero _ _
/-- Layer transition of `snoStateSeq`. -/
@[simp] theorem snoStateSeq_succ (u₀ : CanonicalPhaseSpace H) (ℓ : Fin L) :
    snoStateSeq L E_q E_p hEq hEp u₀ ℓ.succ = snoShearStep (E_q ℓ) (hEq ℓ) (E_p ℓ) (hEp ℓ)
      (snoStateSeq L E_q E_p hEq hEp u₀ ℓ.castSucc) := Fin.induction_succ _ _ ℓ
end StateSeq

private theorem snoStateSeq_castSucc (L : ℕ) (E_q E_p : Fin (L + 1) → H → ℝ)
    (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ))
    (u₀ : CanonicalPhaseSpace H) (j : Fin (L + 1)) :
    snoStateSeq (L + 1) E_q E_p hEq hEp u₀ j.castSucc =
      snoStateSeq L (fun ℓ ↦ E_q ℓ.castSucc) (fun ℓ ↦ E_p ℓ.castSucc)
        (fun ℓ ↦ hEq ℓ.castSucc) (fun ℓ ↦ hEp ℓ.castSucc) u₀ j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ _ ih => rw [Fin.castSucc_succ, snoStateSeq_succ, snoStateSeq_succ, ih]
/-- Equivalence of `symplecticNeuralOperator` with the terminal state $u_L$ of `snoStateSeq`. -/
theorem symplecticNeuralOperator_apply_eq_snoStateSeq (L : ℕ) :
    ∀ (E_q E_p : Fin L → H → ℝ) (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ))
      (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)) (u₀ : CanonicalPhaseSpace H),
      symplecticNeuralOperator L E_q E_p hEq hEp u₀ =
        snoStateSeq L E_q E_p hEq hEp u₀ (Fin.last L) := by
  induction L with
  | zero => intros; rfl
  | succ L ih =>
      intro E_q E_p hEq hEp u₀
      rw [symplecticNeuralOperator_succ, Diffeomorph.coe_trans, Function.comp_apply,
        ← Fin.succ_last L, snoStateSeq_succ, snoStateSeq_castSucc, ih]
/-- **Structure preservation by construction**: `symplecticNeuralOperator` is a $C^1$
symplectomorphism for every depth $L$ and $C^2$ layer energy family. -/
theorem isSymplectomorphism_symplecticNeuralOperator (L : ℕ) :
    ∀ (E_q E_p : Fin L → H → ℝ) (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ))
      (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ)),
      (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism
        (symplecticNeuralOperator L E_q E_p hEq hEp) := by
  induction L with
  | zero => intros; exact SmoothTwoForm.IsSymplectomorphism.refl (canonicalPhaseSmoothTwoForm H) 1
  | succ _ ih =>
      intros
      exact isSymplectomorphism_c1_comp (ih _ _ _ _) (isSymplectomorphism_snoShearStep _ _ _ _)

section StructurePreservation
variable (L : ℕ) (E_q E_p : Fin L → H → ℝ)
  (hEq : ∀ ℓ, ContDiff ℝ 2 (E_q ℓ)) (hEp : ∀ ℓ, ContDiff ℝ 2 (E_p ℓ))
/-- Differential-form pullback conservation $(\mathrm{SNO})^* \omega = \omega$. -/
theorem mpullback_symplecticNeuralOperator :
    TauCeti.mpullback 𝓘(ℝ, CanonicalPhaseSpace H) 𝓘(ℝ, CanonicalPhaseSpace H)
        (symplecticNeuralOperator L E_q E_p hEq hEp) (canonicalPhaseSmoothTwoForm H).1 =
      (canonicalPhaseSmoothTwoForm H).1 :=
  (canonicalPhaseSmoothTwoForm H).isSymplectomorphism_iff.mp
    (isSymplectomorphism_symplecticNeuralOperator L E_q E_p hEq hEp)
/-- Pointwise Hilbert-adjoint Jacobian identity $(D\,\mathrm{SNO})^* J\, D\,\mathrm{SNO} = J$. -/
theorem adjoint_fderiv_comp_J_symplecticNeuralOperator (u : CanonicalPhaseSpace H) :
    ContinuousLinearMap.adjoint (fderiv ℝ (symplecticNeuralOperator L E_q E_p hEq hEp) u) ∘L
        (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        fderiv ℝ (symplecticNeuralOperator L E_q E_p hEq hEp) u =
      (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hsymp := isSymplectomorphism_symplecticNeuralOperator L E_q E_p hEq hEp
  rw [canonicalPhaseSmoothTwoForm_def] at hsymp
  exact (isSymplectomorphism_c1_hilbert_iff _ (adjoint_canonicalPhaseJ H) _).mp hsymp u
/-- Backward-in-time symplectic invertibility: the $C^1$ inverse SNO is symplectic. -/
theorem isSymplectomorphism_symplecticNeuralOperator_symm :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism
      (symplecticNeuralOperator L E_q E_p hEq hEp).symm :=
  isSymplectomorphism_c1_symm (isSymplectomorphism_symplecticNeuralOperator L E_q E_p hEq hEp)
/-- Multi-step `rollout` symplecticity for every horizon $k \in \mathbb{N}$. -/
theorem isSymplectomorphism_rollout_symplecticNeuralOperator (k : ℕ) :
    (⇑((symplecticNeuralOperator L E_q E_p hEq hEp) ^ k) =
        rollout ⇑(symplecticNeuralOperator L E_q E_p hEq hEp) k) ∧
      (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism
        ((symplecticNeuralOperator L E_q E_p hEq hEp) ^ k) :=
  isSymplectomorphism_c1_rollout
    (isSymplectomorphism_symplecticNeuralOperator L E_q E_p hEq hEp) k
/-- Exact $k$-step backward-in-time state reconstruction via `rollout` of the inverse SNO. -/
@[simp] theorem rollout_symplecticNeuralOperator_symm_cancel
    (k : ℕ) (u₀ : CanonicalPhaseSpace H) :
    rollout ⇑(symplecticNeuralOperator L E_q E_p hEq hEp).symm k
      (rollout ⇑(symplecticNeuralOperator L E_q E_p hEq hEp) k u₀) = u₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 (g : CanonicalPhaseSpace H → CanonicalPhaseSpace H) (x) : rollout g 1 x = g x := by
        simp
      rw [rollout_add _ k 1, h1, rollout_succ, Diffeomorph.symm_apply_apply, ih]
end StructurePreservation
end SymplecticNeuralOperator

/-! ### 3. Torus and Finite-Mode Symplectic Neural Operator Realizations -/

section TorusRealization
variable {n d m : ℕ}

section SingleStepTorus
variable (K_q K_p : TorusL2Real n d →L[ℝ] TorusL2Real n m)
  (Φ_q Φ_p : EuclideanSpace ℝ (Fin m) → ℝ)
  (hΦq : ContDiff ℝ 2 Φ_q) (hBddq : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ_q) z‖))
  (hSmoothq : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_q h x‖ ≤ C * ‖h‖)
  (hΦp : ContDiff ℝ 2 Φ_p) (hBddp : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ_p) z‖))
  (hSmoothp : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_p h x‖ ≤ C * ‖h‖)
/-- Explicit upper gradient shear action $(q, p) \mapsto (q + K_q^*(\nabla \Phi_q(K_q p)), p)$. -/
theorem upperGradientShearBlock_neuralEnergyFunctional_apply
    (u : CanonicalPhaseSpace (TorusL2Real n d)) :
    upperGradientShearBlock (neuralEnergyFunctional K_q Φ_q)
        (contDiff_two_neuralEnergyFunctional_of_ae_norm_le K_q Φ_q hΦq hBddq hSmoothq) u =
      WithLp.toLp 2 (u.ofLp.1 + ContinuousLinearMap.adjoint K_q
        (torusPointwiseGrad Φ_q hΦq hBddq (K_q u.ofLp.2)), u.ofLp.2) := by
  rw [upperGradientShearBlock_apply, gradient_neuralEnergyFunctional K_q Φ_q hΦq hBddq,
    neuralGradientOperator_apply]
/-- Explicit lower gradient shear action $(q, p) \mapsto (q, p + K_p^*(\nabla \Phi_p(K_p q)))$. -/
theorem lowerGradientShearBlock_neuralEnergyFunctional_apply
    (u : CanonicalPhaseSpace (TorusL2Real n d)) :
    lowerGradientShearBlock (neuralEnergyFunctional K_p Φ_p)
        (contDiff_two_neuralEnergyFunctional_of_ae_norm_le K_p Φ_p hΦp hBddp hSmoothp) u =
      WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 + ContinuousLinearMap.adjoint K_p
        (torusPointwiseGrad Φ_p hΦp hBddp (K_p u.ofLp.1))) := by
  rw [lowerGradientShearBlock_apply, gradient_neuralEnergyFunctional K_p Φ_p hΦp hBddp,
    neuralGradientOperator_apply]
/-- Explicit two-shear step action for torus neural energy functionals. -/
theorem snoShearStep_neuralEnergyFunctional_apply (u : CanonicalPhaseSpace (TorusL2Real n d)) :
    snoShearStep (neuralEnergyFunctional K_q Φ_q)
        (contDiff_two_neuralEnergyFunctional_of_ae_norm_le K_q Φ_q hΦq hBddq hSmoothq)
        (neuralEnergyFunctional K_p Φ_p)
        (contDiff_two_neuralEnergyFunctional_of_ae_norm_le K_p Φ_p hΦp hBddp hSmoothp) u =
      let p' := u.ofLp.2 +
        ContinuousLinearMap.adjoint K_p (torusPointwiseGrad Φ_p hΦp hBddp (K_p u.ofLp.1))
      WithLp.toLp 2 (u.ofLp.1 + ContinuousLinearMap.adjoint K_q
        (torusPointwiseGrad Φ_q hΦq hBddq (K_q p')), p') := by
  rw [snoShearStep_apply, gradient_neuralEnergyFunctional K_p Φ_p hΦp hBddp,
    gradient_neuralEnergyFunctional K_q Φ_q hΦq hBddq, neuralGradientOperator_apply,
    neuralGradientOperator_apply]
end SingleStepTorus

section SmoothingLayers
variable (L : ℕ) (K_q K_p : Fin L → TorusL2Real n d →L[ℝ] TorusL2Real n m)
  (Φ_q Φ_p : Fin L → EuclideanSpace ℝ (Fin m) → ℝ) (hΦq : ∀ ℓ, ContDiff ℝ 2 (Φ_q ℓ))
  (hBddq : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_q ℓ)) z‖))
  (hSmoothq : ∀ ℓ, ∃ C ≥ 0, ∀ h : TorusL2Real n d,
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_q ℓ h x‖ ≤ C * ‖h‖)
  (hΦp : ∀ ℓ, ContDiff ℝ 2 (Φ_p ℓ))
  (hBddp : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_p ℓ)) z‖))
  (hSmoothp : ∀ ℓ, ∃ C ≥ 0, ∀ h : TorusL2Real n d,
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_p ℓ h x‖ ≤ C * ‖h‖)
/-- **$L$-layer Torus Symplectic Neural Operator** from $L^2 \to L^\infty$-smoothing linear
operators $K^q_\ell, K^p_\ell$ and $C^2$ bounded-Hessian potentials $\Phi^q_\ell, \Phi^p_\ell$. -/
def torusSymplecticNeuralOperator :
    CanonicalPhaseSpace (TorusL2Real n d) ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real n d)),
      𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real n d))⟯ CanonicalPhaseSpace (TorusL2Real n d) :=
  symplecticNeuralOperator L (fun ℓ ↦ neuralEnergyFunctional (K_q ℓ) (Φ_q ℓ))
    (fun ℓ ↦ neuralEnergyFunctional (K_p ℓ) (Φ_p ℓ))
    (fun ℓ ↦ contDiff_two_neuralEnergyFunctional_of_ae_norm_le (K_q ℓ) (Φ_q ℓ)
      (hΦq ℓ) (hBddq ℓ) (hSmoothq ℓ))
    (fun ℓ ↦ contDiff_two_neuralEnergyFunctional_of_ae_norm_le (K_p ℓ) (Φ_p ℓ)
      (hΦp ℓ) (hBddp ℓ) (hSmoothp ℓ))
/-- Definitional unfolding of `torusSymplecticNeuralOperator`. -/
theorem torusSymplecticNeuralOperator_def :
    torusSymplecticNeuralOperator L K_q K_p Φ_q Φ_p hΦq hBddq hSmoothq hΦp hBddp hSmoothp =
      symplecticNeuralOperator L (fun ℓ ↦ neuralEnergyFunctional (K_q ℓ) (Φ_q ℓ))
        (fun ℓ ↦ neuralEnergyFunctional (K_p ℓ) (Φ_p ℓ))
        (fun ℓ ↦ contDiff_two_neuralEnergyFunctional_of_ae_norm_le (K_q ℓ) (Φ_q ℓ)
          (hΦq ℓ) (hBddq ℓ) (hSmoothq ℓ))
        (fun ℓ ↦ contDiff_two_neuralEnergyFunctional_of_ae_norm_le (K_p ℓ) (Φ_p ℓ)
          (hΦp ℓ) (hBddp ℓ) (hSmoothp ℓ)) := by rfl
/-- Symplecticity of `torusSymplecticNeuralOperator`. -/
theorem isSymplectomorphism_torusSymplecticNeuralOperator :
    (canonicalPhaseSmoothTwoForm (TorusL2Real n d)).IsSymplectomorphism
      (torusSymplecticNeuralOperator L K_q K_p Φ_q Φ_p hΦq hBddq hSmoothq hΦp hBddp hSmoothp) :=
  isSymplectomorphism_symplecticNeuralOperator L _ _ _ _
/-- Multi-step `rollout` symplecticity of `torusSymplecticNeuralOperator`. -/
theorem isSymplectomorphism_rollout_torusSymplecticNeuralOperator (k : ℕ) :
    (⇑((torusSymplecticNeuralOperator L K_q K_p Φ_q Φ_p
          hΦq hBddq hSmoothq hΦp hBddp hSmoothp) ^ k) =
        rollout ⇑(torusSymplecticNeuralOperator L K_q K_p Φ_q Φ_p
          hΦq hBddq hSmoothq hΦp hBddp hSmoothp) k) ∧
      (canonicalPhaseSmoothTwoForm (TorusL2Real n d)).IsSymplectomorphism
        ((torusSymplecticNeuralOperator L K_q K_p Φ_q Φ_p
          hΦq hBddq hSmoothq hΦp hBddp hSmoothp) ^ k) :=
  isSymplectomorphism_rollout_symplecticNeuralOperator L _ _ _ _ k
end SmoothingLayers

/-- Explicit single-layer ($L = 1$) update formula for `torusSymplecticNeuralOperator`. -/
theorem torusSymplecticNeuralOperator_one_apply
    (K_q K_p : Fin 1 → TorusL2Real n d →L[ℝ] TorusL2Real n m)
    (Φ_q Φ_p : Fin 1 → EuclideanSpace ℝ (Fin m) → ℝ) (hΦq : ∀ ℓ, ContDiff ℝ 2 (Φ_q ℓ))
    (hBddq : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_q ℓ)) z‖))
    (hSmoothq : ∀ ℓ, ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_q ℓ h x‖ ≤ C * ‖h‖)
    (hΦp : ∀ ℓ, ContDiff ℝ 2 (Φ_p ℓ))
    (hBddp : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_p ℓ)) z‖))
    (hSmoothp : ∀ ℓ, ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K_p ℓ h x‖ ≤ C * ‖h‖)
    (u : CanonicalPhaseSpace (TorusL2Real n d)) :
    torusSymplecticNeuralOperator 1 K_q K_p Φ_q Φ_p hΦq hBddq hSmoothq hΦp hBddp hSmoothp u =
      let p' := u.ofLp.2 + ContinuousLinearMap.adjoint (K_p 0)
        (torusPointwiseGrad (Φ_p 0) (hΦp 0) (hBddp 0) (K_p 0 u.ofLp.1))
      WithLp.toLp 2 (u.ofLp.1 + ContinuousLinearMap.adjoint (K_q 0)
        (torusPointwiseGrad (Φ_q 0) (hΦq 0) (hBddq 0) (K_q 0 p')), p') := by
  rw [torusSymplecticNeuralOperator_def, symplecticNeuralOperator_one]
  exact snoShearStep_neuralEnergyFunctional_apply (K_q 0) (K_p 0) (Φ_q 0) (Φ_p 0)
    (hΦq 0) (hBddq 0) (hSmoothq 0) (hΦp 0) (hBddp 0) (hSmoothp 0) u

section FiniteModeLayers
variable (L : ℕ) (S_q S_p : Fin L → Finset (Fin n → ℤ))
  (A_q A_p : Fin L → (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)))
  (Φ_q Φ_p : Fin L → EuclideanSpace ℝ (Fin m) → ℝ) (hΦq : ∀ ℓ, ContDiff ℝ 2 (Φ_q ℓ))
  (hBddq : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_q ℓ)) z‖))
  (hΦp : ∀ ℓ, ContDiff ℝ 2 (Φ_p ℓ))
  (hBddp : ∀ ℓ, BddAbove (range fun z ↦ ‖fderiv ℝ (gradient (Φ_p ℓ)) z‖))
/-- **Unconditional Finite-Mode Symplectic Neural Operator** parameterized by finite frequency
sets $S^q_\ell, S^p_\ell$, modewise operators $A^q_\ell, A^p_\ell$, and $C^2$ bounded-Hessian
potentials. -/
def finiteModeSymplecticNeuralOperator :
    CanonicalPhaseSpace (TorusL2Real n d) ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real n d)),
      𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real n d))⟯ CanonicalPhaseSpace (TorusL2Real n d) :=
  torusSymplecticNeuralOperator L (fun ℓ ↦ realFiniteModeFNOCLM (S_q ℓ) (A_q ℓ))
    (fun ℓ ↦ realFiniteModeFNOCLM (S_p ℓ) (A_p ℓ)) Φ_q Φ_p hΦq hBddq
    (fun ℓ ↦ exists_ae_norm_realFiniteModeFNOCLM_le (S_q ℓ) (A_q ℓ)) hΦp hBddp
    (fun ℓ ↦ exists_ae_norm_realFiniteModeFNOCLM_le (S_p ℓ) (A_p ℓ))
/-- Definitional unfolding of `finiteModeSymplecticNeuralOperator`. -/
theorem finiteModeSymplecticNeuralOperator_def :
    finiteModeSymplecticNeuralOperator L S_q S_p A_q A_p Φ_q Φ_p hΦq hBddq hΦp hBddp =
      torusSymplecticNeuralOperator L (fun ℓ ↦ realFiniteModeFNOCLM (S_q ℓ) (A_q ℓ))
        (fun ℓ ↦ realFiniteModeFNOCLM (S_p ℓ) (A_p ℓ)) Φ_q Φ_p hΦq hBddq
        (fun ℓ ↦ exists_ae_norm_realFiniteModeFNOCLM_le (S_q ℓ) (A_q ℓ)) hΦp hBddp
        (fun ℓ ↦ exists_ae_norm_realFiniteModeFNOCLM_le (S_p ℓ) (A_p ℓ)) := by rfl
/-- Unconditional symplecticity of `finiteModeSymplecticNeuralOperator`. -/
theorem isSymplectomorphism_finiteModeSymplecticNeuralOperator :
    (canonicalPhaseSmoothTwoForm (TorusL2Real n d)).IsSymplectomorphism
      (finiteModeSymplecticNeuralOperator L S_q S_p A_q A_p Φ_q Φ_p hΦq hBddq hΦp hBddp) :=
  isSymplectomorphism_torusSymplecticNeuralOperator L _ _ _ _ _ _ _ _ _ _
/-- Unconditional $k$-step `rollout` symplecticity of `finiteModeSymplecticNeuralOperator`. -/
theorem isSymplectomorphism_rollout_finiteModeSymplecticNeuralOperator (k : ℕ) :
    (⇑((finiteModeSymplecticNeuralOperator L S_q S_p A_q A_p Φ_q Φ_p hΦq hBddq hΦp hBddp) ^ k) =
        rollout ⇑(finiteModeSymplecticNeuralOperator L S_q S_p A_q A_p Φ_q Φ_p
          hΦq hBddq hΦp hBddp) k) ∧
      (canonicalPhaseSmoothTwoForm (TorusL2Real n d)).IsSymplectomorphism
        ((finiteModeSymplecticNeuralOperator L S_q S_p A_q A_p Φ_q Φ_p
          hΦq hBddq hΦp hBddp) ^ k) :=
  isSymplectomorphism_rollout_torusSymplecticNeuralOperator L _ _ _ _ _ _ _ _ _ _ k
end FiniteModeLayers
end TorusRealization

/-! ### 4. Concrete Non-Identity Infinite-Dimensional Witness on $\mathbb{T}^1$ -/

section ConcreteInfiniteDimWitness
private abbrev μT1 : Measure (UnitAddTorus (Fin 1)) := volume
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma inner_realCosMode_pos_nat (j k : ℕ) :
    ⟪ContinuousMap.toLp (E := E1) 2 μT1 ℝ
        (realCosModeSynthCLM (fun _ : Fin 1 ↦ ((j + 1 : ℕ) : ℤ)) (EuclideanSpace.single 0 1)),
      ContinuousMap.toLp (E := E1) 2 μT1 ℝ
        (realCosModeSynthCLM (fun _ : Fin 1 ↦ ((k + 1 : ℕ) : ℤ)) (EuclideanSpace.single 0 1))⟫_ℝ =
      if j = k then (1 / 2 : ℝ) else 0 := by
  let aj : Fin 1 → ℤ := fun _ ↦ ((j + 1 : ℕ) : ℤ)
  let ak : Fin 1 → ℤ := fun _ ↦ ((k + 1 : ℕ) : ℤ)
  let e₀ : E1 := EuclideanSpace.single 0 1
  let F12 (x : UnitAddTorus (Fin 1)) := mFourier (aj + ak) x + mFourier (aj - ak) x
  let F123 (x : UnitAddTorus (Fin 1)) := F12 x + mFourier (-aj + ak) x
  let F (x : UnitAddTorus (Fin 1)) := F123 x + mFourier (-aj - ak) x
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  rw [L2.inner_def]
  have hae : (fun x : UnitAddTorus (Fin 1) ↦
        ⟪(ContinuousMap.toLp (E := E1) 2 μT1 ℝ (realCosModeSynthCLM aj e₀)) x,
          (ContinuousMap.toLp (E := E1) 2 μT1 ℝ (realCosModeSynthCLM ak e₀)) x⟫_ℝ)
      =ᵐ[μT1] fun x ↦ (F x / 4).re := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μT1 (realCosModeSynthCLM aj e₀),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μT1 (realCosModeSynthCLM ak e₀)] with x hxj hxk
    rw [hxj, hxk, realCosModeSynthCLM_apply, realCosModeSynthCLM_apply,
      real_inner_smul_left, real_inner_smul_right, he₀, mul_one]
    have hprod :
        (mFourier aj x + mFourier (-aj) x) * (mFourier ak x + mFourier (-ak) x) = F x := by
      dsimp only [F, F123, F12]; simp only [sub_eq_add_neg, mFourier_add]; ring
    rw [← hprod, mFourier_neg, mFourier_neg]
    simp [Complex.add_conj, Complex.mul_re, Complex.div_ofNat_re]; ring
  rw [integral_congr_ae hae]
  have hint (ξ : Fin 1 → ℤ) : Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier ξ x) μT1 :=
    (mFourier ξ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h12 : Integrable F12 μT1 := (hint (aj + ak)).add (hint (aj - ak))
  have h123 : Integrable F123 μT1 := h12.add (hint (-aj + ak))
  have hF : Integrable F μT1 := h123.add (hint (-aj - ak))
  have hre := Complex.reCLM.integral_comp_comm (hF.div_const 4)
  change ∫ x, (F x / 4).re = (∫ x, F x / 4).re at hre
  rw [hre, integral_div]; dsimp only [F]; rw [integral_add h123 (hint (-aj - ak))]
  dsimp only [F123]; rw [integral_add h12 (hint (-aj + ak))]; dsimp only [F12]
  rw [integral_add (hint (aj + ak)) (hint (aj - ak))]
  simp only [TauCeti.UnitAddTorus.integral_mFourier]
  have hpp : aj + ak ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [aj, ak] at h0; omega
  have hnn : -aj - ak ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [aj, ak] at h0; omega
  by_cases hjk : j = k
  · subst hjk; have h1 : aj - ak = 0 := sub_self aj; have h2 : -aj + ak = 0 := neg_add_cancel aj
    simp [hpp, hnn, h1, h2]; norm_num
  · have h1 : aj - ak ≠ 0 := fun h ↦ hjk <| by have h0 := congrFun h 0; simp [aj, ak] at h0; omega
    have h2 : -aj + ak ≠ 0 := fun h ↦ hjk <| by
      have h0 := congrFun h 0; simp [aj, ak] at h0; omega
    simp [hjk, hpp, hnn, h1, h2]
/-- The real Hilbert space `TorusL2Real 1 1` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_torusL2Real_one_one : ¬ FiniteDimensional ℝ (TorusL2Real 1 1) := by
  let v : ℕ → TorusL2Real 1 1 := fun k ↦ ContinuousMap.toLp (E := E1) 2 μT1 ℝ
    (realCosModeSynthCLM (fun _ : Fin 1 ↦ ((k + 1 : ℕ) : ℤ)) (EuclideanSpace.single 0 1))
  have hv_ne : ∀ k : ℕ, v k ≠ 0 := fun k hk ↦ by
    have h := inner_realCosMode_pos_nat k k; change ⟪v k, v k⟫_ℝ = _ at h
    rw [hk, inner_zero_left] at h; simp at h
  have hv_orth : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0 := fun j k hjk ↦ by
    simpa [v, hjk] using inner_realCosMode_pos_nat j k
  exact fun _ ↦ Infinite.not_finite
    (linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth).finite
/-- `CanonicalPhaseSpace (TorusL2Real 1 1)` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_canonicalPhaseSpace_torusL2Real :
    ¬ FiniteDimensional ℝ (CanonicalPhaseSpace (TorusL2Real 1 1)) := by
  intro _
  let ι : TorusL2Real 1 1 →ₗ[ℝ] CanonicalPhaseSpace (TorusL2Real 1 1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TorusL2Real 1 1)
      (TorusL2Real 1 1)).symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ _ _)
  exact not_finiteDimensional_torusL2Real_one_one <| FiniteDimensional.of_injective ι <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.injective.comp (Prod.mk_left_injective 0)
/-- Concrete single-layer SNO on `CanonicalPhaseSpace (TorusL2Real 1 1)` built from
`torusRealSmoothingSAFNO` and `cosPotential`. -/
def concreteTorusSNO :
    CanonicalPhaseSpace (TorusL2Real 1 1) ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real 1 1)),
      𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real 1 1))⟯ CanonicalPhaseSpace (TorusL2Real 1 1) :=
  torusSymplecticNeuralOperator 1 (fun _ ↦ torusRealSmoothingSAFNO)
    (fun _ ↦ torusRealSmoothingSAFNO) (fun _ ↦ cosPotential) (fun _ ↦ cosPotential)
    (fun _ ↦ contDiff_cosPotential) (fun _ ↦ bddAbove_hessian_cosPotential)
    (fun _ ↦ exists_ae_norm_torusRealSmoothingSAFNO_le) (fun _ ↦ contDiff_cosPotential)
    (fun _ ↦ bddAbove_hessian_cosPotential) (fun _ ↦ exists_ae_norm_torusRealSmoothingSAFNO_le)
/-- `concreteTorusSNO` is a $C^1$ symplectomorphism of `CanonicalPhaseSpace (TorusL2Real 1 1)`. -/
theorem isSymplectomorphism_concreteTorusSNO :
    (canonicalPhaseSmoothTwoForm (TorusL2Real 1 1)).IsSymplectomorphism concreteTorusSNO :=
  isSymplectomorphism_torusSymplecticNeuralOperator 1 _ _ _ _ _ _ _ _ _ _
/-- Every $k$-step rollout of `concreteTorusSNO` preserves the canonical symplectic form. -/
theorem isSymplectomorphism_rollout_concreteTorusSNO (k : ℕ) :
    (⇑(concreteTorusSNO ^ k) = rollout ⇑concreteTorusSNO k) ∧
      (canonicalPhaseSmoothTwoForm (TorusL2Real 1 1)).IsSymplectomorphism
        (concreteTorusSNO ^ k) :=
  isSymplectomorphism_rollout_torusSymplecticNeuralOperator 1 _ _ _ _ _ _ _ _ _ _ k
private lemma gradient_cosPotential_eq' (z : E1) :
    gradient cosPotential z = (-Real.sin (z 0)) • EuclideanSpace.single 0 1 := by
  rw [cosPotential_def]
  have hf := (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_))
  ext w; simp [EuclideanSpace.single, PiLp.inner_apply, mul_comm]
private abbrev torusConst1 (r : ℝ) : TorusL2Real 1 1 :=
  Lp.const 2 μT1 (EuclideanSpace.single (0 : Fin 1) r)
private lemma torusConst1_zero : torusConst1 0 = 0 := by
  ext1; filter_upwards [Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)),
    Lp.coeFn_zero E1 2 μT1] with x hc hz; rw [hc, hz]; ext i; fin_cases i; simp
private lemma torusConst1_ne_zero {r : ℝ} (hr : r ≠ 0) : torusConst1 r ≠ 0 := by
  let c : E1 := EuclideanSpace.single (0 : Fin 1) r
  have hc_norm : ‖c‖ = |r| := by simp [c]
  intro h0
  have hae : ∀ᵐ _ : UnitAddTorus (Fin 1), c = 0 := by
    filter_upwards [Lp.coeFn_const 2 μT1 c, h0 ▸ Lp.coeFn_zero E1 2 μT1] with x hc0 hz
    simpa [Function.const_apply] using hc0.symm.trans hz
  obtain ⟨_, hx⟩ := hae.exists
  rw [hx, norm_zero] at hc_norm; exact hr (abs_eq_zero.mp hc_norm.symm)
private lemma torusConst1_add (a b : ℝ) :
    torusConst1 a + torusConst1 b = torusConst1 (a + b) := by
  ext1; filter_upwards [Lp.coeFn_add (torusConst1 a) (torusConst1 b),
    Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) a),
    Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) b),
    Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) (a + b))] with x hadd ha hb hab
  simp only [Pi.add_apply] at hadd; rw [hadd, ha, hb, hab]; ext i; fin_cases i; simp
private lemma torusRealSmoothingSAFNO_const_eq (c : E1) :
    torusRealSmoothingSAFNO (Lp.const 2 μT1 c) = Lp.const 2 μT1 c := by
  classical
  have hk01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  ext1; filter_upwards [coeFn_realFiniteModeFNOCLM ({0, fun _ ↦ 1} : Finset (Fin 1 → ℤ))
    (fun _ ↦ ContinuousLinearMap.id ℝ E1) (Lp.const 2 μT1 c),
    Lp.coeFn_const 2 μT1 c] with x hx hc
  change torusRealSmoothingSAFNO (Lp.const 2 μT1 c) x = (Lp.const 2 μT1 c) x
  rw [torusRealSmoothingSAFNO_def, hx, hc, Function.const_apply, Finset.sum_pair hk01,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    realCosModeCoeffCLM_const, realCosModeCoeffCLM_const]; simp [hk01.symm, mFourier_zero]
private lemma concreteTorusSNO_snd_at_const (r : ℝ) :
    (concreteTorusSNO (WithLp.toLp 2 (torusConst1 r, 0))).ofLp.2 = torusConst1 (-Real.sin r) := by
  have hKq : torusRealSmoothingSAFNO (torusConst1 r) = torusConst1 r :=
    torusRealSmoothingSAFNO_const_eq _
  have hgrad : torusPointwiseGrad cosPotential contDiff_cosPotential
      bddAbove_hessian_cosPotential (torusConst1 r) = torusConst1 (-Real.sin r) := by
    ext1; filter_upwards [coeFn_torusPointwiseGrad cosPotential contDiff_cosPotential
      bddAbove_hessian_cosPotential (torusConst1 r),
      Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) r),
      Lp.coeFn_const 2 μT1 (EuclideanSpace.single (0 : Fin 1) (-Real.sin r))] with x hg hq hc
    rw [hg, hq, hc, Function.const_apply, Function.const_apply, gradient_cosPotential_eq']
    ext i; fin_cases i; simp
  rw [concreteTorusSNO, torusSymplecticNeuralOperator_one_apply]; dsimp only
  rw [zero_add, hKq, hgrad, isSelfAdjoint_torusRealSmoothingSAFNO.adjoint_eq,
    torusRealSmoothingSAFNO_const_eq]
/-- `concreteTorusSNO` is genuinely nonlinear and non-affine: it differs from every continuous
affine map $u \mapsto S u + c$ on `CanonicalPhaseSpace (TorusL2Real 1 1)`. -/
theorem coe_concreteTorusSNO_ne_affine
    (S : CanonicalPhaseSpace (TorusL2Real 1 1) →L[ℝ] CanonicalPhaseSpace (TorusL2Real 1 1))
    (c : CanonicalPhaseSpace (TorusL2Real 1 1)) :
    ⇑concreteTorusSNO ≠ fun u ↦ S u + c := by
  intro haff
  let u_half : CanonicalPhaseSpace _ := WithLp.toLp 2 (torusConst1 (Real.pi / 2), 0)
  let u_pi : CanonicalPhaseSpace _ := WithLp.toLp 2 (torusConst1 Real.pi, 0)
  have hsum : u_half + u_half = u_pi := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (add_zero 0))
    change torusConst1 (Real.pi / 2) + torusConst1 (Real.pi / 2) = torusConst1 Real.pi
    rw [torusConst1_add, add_halves]
  have hmid : concreteTorusSNO u_pi + concreteTorusSNO 0 =
      concreteTorusSNO u_half + concreteTorusSNO u_half := by
    rw [congrFun haff u_pi, congrFun haff 0, congrFun haff u_half, ← hsum, map_add, map_zero]
    abel
  have hsnd := congrArg (fun u : CanonicalPhaseSpace (TorusL2Real 1 1) ↦ u.ofLp.2) hmid
  change (concreteTorusSNO u_pi).ofLp.2 + (concreteTorusSNO 0).ofLp.2 =
    (concreteTorusSNO u_half).ofLp.2 + (concreteTorusSNO u_half).ofLp.2 at hsnd
  have h0_eq : (0 : CanonicalPhaseSpace (TorusL2Real 1 1)) = WithLp.toLp 2 (torusConst1 0, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext torusConst1_zero.symm rfl)
  rw [concreteTorusSNO_snd_at_const Real.pi, h0_eq, concreteTorusSNO_snd_at_const 0,
    concreteTorusSNO_snd_at_const (Real.pi / 2), Real.sin_pi, Real.sin_zero,
    Real.sin_pi_div_two, neg_zero, torusConst1_zero, add_zero, torusConst1_add] at hsnd
  exact torusConst1_ne_zero (by norm_num : (-1 + -1 : ℝ) ≠ 0) hsnd.symm
/-- `concreteTorusSNO` is not equal to any bounded linear operator on
`CanonicalPhaseSpace (TorusL2Real 1 1)`. -/
theorem coe_concreteTorusSNO_ne_continuousLinearMap
    (S : CanonicalPhaseSpace (TorusL2Real 1 1) →L[ℝ] CanonicalPhaseSpace (TorusL2Real 1 1)) :
    ⇑concreteTorusSNO ≠ ⇑S := by
  simpa using coe_concreteTorusSNO_ne_affine S 0
/-- `concreteTorusSNO` is non-identity on `CanonicalPhaseSpace (TorusL2Real 1 1)`. -/
theorem coe_concreteTorusSNO_ne_id : ⇑concreteTorusSNO ≠ id :=
  coe_concreteTorusSNO_ne_continuousLinearMap (ContinuousLinearMap.id ℝ _)
/-- `concreteTorusSNO` is distinct from the identity $C^1$ diffeomorphism. -/
theorem concreteTorusSNO_ne_refl :
    concreteTorusSNO ≠ Diffeomorph.refl 𝓘(ℝ, CanonicalPhaseSpace (TorusL2Real 1 1))
      (CanonicalPhaseSpace (TorusL2Real 1 1)) 1 :=
  fun h ↦ coe_concreteTorusSNO_ne_id (congrArg DFunLike.coe h)
end ConcreteInfiniteDimWitness
end Papers.arxiv_2605_15881
end
