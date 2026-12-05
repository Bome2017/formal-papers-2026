module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.Complementarity.KuhnLowen
public import PaperLib.Optimization.Complementarity.MixedP
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_2604_15690.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit

/-!
# MPEC First-Order Stationarity, KKT Equivalence, and $LH^*$ Specialization

First-order stationarity for general complementarity-constrained Mathematical Programs with
Equilibrium Constraints (`MPECProgram`) from Jiguang Yu's workshop notes
(`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **Bouligand tangent-cone stationarity (`MPECProgram.IsStationary`)**:
   feasibility `u* ∈ P.feasibleSet` together with `0 ≤ fderiv ℝ obj u* d` for every direction `d`
   in the positive tangent cone `posTangentConeAt P.feasibleSet u*`.
2. **Partial gradients, Jacobian blocks, and $M^*$ (`objGradX/Y/W/Z`, `eqJacX/Y/W/Z`,
   `mStarMat`)**:
   coordinate partial derivatives extracted from `fderiv ℝ`, `fderiv` expansion identities, and
   the interior-point block matrix `M^* = Complementarity.interiorBlock ∇_y F ∇_w F ∇_z F w^* y^*`.
3. **KKT equivalence under strict complementarity
   (`MPECProgram.isStationary_iff_exists_kktMultipliers`)**:
   under feasibility, strict complementarity, nonsingularity of `M^*`, differentiability of the
   objective, and strict differentiability of `eqMap`, Bouligand stationarity holds iff there exist
   multipliers `(ζ, π, ξ)` satisfying the four KKT stationarity equations and upper-level
   complementarity `ζ ≥ 0`, `ζ ⬝ᵥ (a - G x^*) = 0`.
4. **MPEC $LH^*$ specialization and Computational Problem 1**:
   canonical index partition equivalence `alphaBetaGammaEquiv`, instantiation of
   `Complementarity.lhStarMap` on `(P.eqJacY u*, P.eqJacW u*, P.eqJacZ u*)`, global bi-Lipschitz
   homeomorphism equivalence under strict complementarity and nonsingular `M^*`, and explicit
   evaluation on `compProblem1Program`.
5. **Non-degenerate intended-domain witnesses**:
   concrete stationary KKT and feasible nonstationary witnesses on `MPECProgram 1 2 0 1` with
   an active upper-level constraint and nonempty `alphaSet` and `gammaSet`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- Section 2: `MPECProgram.IsStationary`, `MPECProgram.mStarMat`,
  `MPECProgram.isStationary_iff_exists_kktMultipliers` (Theorem 2.2), and $LH^*$ specialization.
- Section 7.2 Computational Problem 1: `compProblem1_lhStar_and_nonstationary_witness` and
  Theorem 2.2 witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2604_15690

namespace MPECProgram

section Stationarity

variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- First-order Bouligand tangent-cone stationarity for `P` at `uStar`. -/
noncomputable def IsStationary
    (uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : Prop :=
  uStar ∈ P.feasibleSet ∧
    ∀ d ∈ posTangentConeAt P.feasibleSet uStar,
      0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d

theorem isStationary_def (uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    P.IsStationary uStar ↔ uStar ∈ P.feasibleSet ∧
      ∀ d ∈ posTangentConeAt P.feasibleSet uStar,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d := Iff.rfl

@[simp, grind =]
theorem isStationary_iff {uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)} :
    P.IsStationary uStar ↔ uStar ∈ P.feasibleSet ∧
      ∀ d ∈ posTangentConeAt P.feasibleSet uStar,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d := Iff.rfl

theorem IsStationary.mem_feasibleSet
    {uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (h : P.IsStationary uStar) : uStar ∈ P.feasibleSet := h.1

theorem IsStationary.fderiv_nonneg
    {uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (h : P.IsStationary uStar) {d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (hd : d ∈ posTangentConeAt P.feasibleSet uStar) :
    0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d := h.2 d hd

end Stationarity

section Jacobians

variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- Partial gradient `∇_x f(u)` extracted from the Fréchet derivative of `P.obj`. -/
noncomputable def objGradX (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Fin n → ℝ :=
  fun j ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (Pi.single j 1, 0, 0, 0)
theorem objGradX_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.objGradX u =
    fun j ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (Pi.single j 1, 0, 0, 0) := rfl
@[simp, grind =] theorem objGradX_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (j : Fin n) : P.objGradX u j =
      fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (Pi.single j 1, 0, 0, 0) := rfl

/-- Partial gradient `∇_y f(u)` extracted from the Fréchet derivative of `P.obj`. -/
noncomputable def objGradY (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, Pi.single i 1, 0, 0)
theorem objGradY_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.objGradY u =
    fun i ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, Pi.single i 1, 0, 0) := rfl
@[simp, grind =] theorem objGradY_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (i : Fin m) : P.objGradY u i =
      fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, Pi.single i 1, 0, 0) := rfl

/-- Partial gradient `∇_w f(u)` extracted from the Fréchet derivative of `P.obj`. -/
noncomputable def objGradW (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, Pi.single i 1, 0)
theorem objGradW_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.objGradW u =
    fun i ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, Pi.single i 1, 0) := rfl
@[simp, grind =] theorem objGradW_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (i : Fin m) : P.objGradW u i =
      fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, Pi.single i 1, 0) := rfl

/-- Partial gradient `∇_z f(u)` extracted from the Fréchet derivative of `P.obj`. -/
noncomputable def objGradZ (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Fin l → ℝ :=
  fun r ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, 0, Pi.single r 1)
theorem objGradZ_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.objGradZ u =
    fun r ↦ fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, 0, Pi.single r 1) := rfl
@[simp, grind =] theorem objGradZ_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (r : Fin l) : P.objGradZ u r =
      fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, 0, Pi.single r 1) := rfl

/-- Partial Jacobian matrix `∇_x F(u)` of `P.eqMap` with respect to `x`. -/
noncomputable def eqJacX (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Matrix (Fin (m + l)) (Fin n) ℝ := Matrix.of fun row j ↦
  fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (Pi.single j 1, 0, 0, 0) row
theorem eqJacX_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.eqJacX u =
    Matrix.of fun row j ↦ fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u
      (Pi.single j 1, 0, 0, 0) row := rfl
@[simp, grind =] theorem eqJacX_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (row : Fin (m + l)) (j : Fin n) : P.eqJacX u row j =
      fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (Pi.single j 1, 0, 0, 0) row := rfl

/-- Partial Jacobian matrix `∇_y F(u)` of `P.eqMap` with respect to `y`. -/
noncomputable def eqJacY (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Matrix (Fin (m + l)) (Fin m) ℝ := Matrix.of fun row i ↦
  fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, Pi.single i 1, 0, 0) row
theorem eqJacY_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.eqJacY u =
    Matrix.of fun row i ↦ fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u
      (0, Pi.single i 1, 0, 0) row := rfl
@[simp, grind =] theorem eqJacY_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (row : Fin (m + l)) (i : Fin m) : P.eqJacY u row i =
      fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, Pi.single i 1, 0, 0) row := rfl

/-- Partial Jacobian matrix `∇_w F(u)` of `P.eqMap` with respect to `w`. -/
noncomputable def eqJacW (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Matrix (Fin (m + l)) (Fin m) ℝ := Matrix.of fun row i ↦
  fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, Pi.single i 1, 0) row
theorem eqJacW_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.eqJacW u =
    Matrix.of fun row i ↦ fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u
      (0, 0, Pi.single i 1, 0) row := rfl
@[simp, grind =] theorem eqJacW_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (row : Fin (m + l)) (i : Fin m) : P.eqJacW u row i =
      fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, Pi.single i 1, 0) row := rfl

/-- Partial Jacobian matrix `∇_z F(u)` of `P.eqMap` with respect to `z`. -/
noncomputable def eqJacZ (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Matrix (Fin (m + l)) (Fin l) ℝ := Matrix.of fun row r ↦
  fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, 0, Pi.single r 1) row
theorem eqJacZ_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) : P.eqJacZ u =
    Matrix.of fun row r ↦ fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u
      (0, 0, 0, Pi.single r 1) row := rfl
@[simp, grind =] theorem eqJacZ_apply (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (row : Fin (m + l)) (r : Fin l) : P.eqJacZ u row r =
      fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u (0, 0, 0, Pi.single r 1) row := rfl

/-- The lower-level complementarity Jacobian block
`M^* = [[∇_y F, ∇_w F, ∇_z F], [diag(w), diag(y), 0]]` built via `Complementarity.interiorBlock`. -/
noncomputable def mStarMat (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    Matrix (Fin (m + l) ⊕ Fin m) (Fin m ⊕ Fin m ⊕ Fin l) ℝ :=
  Complementarity.interiorBlock (P.eqJacY u) (P.eqJacW u) (P.eqJacZ u) u.2.2.1 u.2.1

theorem mStarMat_def (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    P.mStarMat u =
      Complementarity.interiorBlock (P.eqJacY u) (P.eqJacW u) (P.eqJacZ u) u.2.2.1 u.2.1 :=
  rfl

@[simp, grind =]
theorem mStarMat_apply_inl (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (row : Fin (m + l)) (col : Fin m ⊕ Fin m ⊕ Fin l) :
    P.mStarMat u (Sum.inl row) col =
      Sum.elim (P.eqJacY u row) (Sum.elim (P.eqJacW u row) (P.eqJacZ u row)) col :=
  Complementarity.interiorBlock_apply_inl (P.eqJacY u) (P.eqJacW u) (P.eqJacZ u)
    u.2.2.1 u.2.1 row col

@[simp, grind =]
theorem mStarMat_apply_inr (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (i : Fin m) (col : Fin m ⊕ Fin m ⊕ Fin l) :
    P.mStarMat u (Sum.inr i) col =
      Sum.elim (Matrix.diagonal u.2.2.1 i) (Sum.elim (Matrix.diagonal u.2.1 i) 0) col :=
  Complementarity.interiorBlock_apply_inr (P.eqJacY u) (P.eqJacW u) (P.eqJacZ u)
    u.2.2.1 u.2.1 i col

private lemma prod_eq_sum_single (d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    d =
      (∑ j : Fin n, d.1 j • ((Pi.single j 1, 0, 0, 0) :
          (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))) +
        (∑ i : Fin m, d.2.1 i • ((0, Pi.single i 1, 0, 0) :
          (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))) +
        (∑ i : Fin m, d.2.2.1 i • ((0, 0, Pi.single i 1, 0) :
          (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))) +
        (∑ r : Fin l, d.2.2.2 r • ((0, 0, 0, Pi.single r 1) :
          (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))) := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Directional Fréchet derivative of `P.obj` expanded via partial gradients. -/
theorem fderiv_obj_apply (u d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    fderiv ℝ (fun v ↦ P.obj v.1 v.2.1 v.2.2.1 v.2.2.2) u d =
      P.objGradX u ⬝ᵥ d.1 + P.objGradY u ⬝ᵥ d.2.1 +
        P.objGradW u ⬝ᵥ d.2.2.1 + P.objGradZ u ⬝ᵥ d.2.2.2 := by
  conv_lhs => rw [prod_eq_sum_single d]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]; rfl

/-- Directional Fréchet derivative of `P.eqMap` expanded via Jacobian blocks. -/
theorem fderiv_eqMap_apply (u d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :
    fderiv ℝ (fun v ↦ P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) u d =
      P.eqJacX u *ᵥ d.1 + P.eqJacY u *ᵥ d.2.1 +
        P.eqJacW u *ᵥ d.2.2.1 + P.eqJacZ u *ᵥ d.2.2.2 := by
  conv_lhs => rw [prod_eq_sum_single d]
  ext row
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]; rfl

end Jacobians

section KKTTheorem

variable {n m l k : ℕ} (P : MPECProgram n m l k)

private def mpecLinearizedCone
    (xStar : Fin n → ℝ) (yStar wStar : Fin m → ℝ) (zStar : Fin l → ℝ) :
    Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :=
  {d | (∀ j : Fin k, (P.upperMat *ᵥ xStar) j = P.upperRhs j → (P.upperMat *ᵥ d.1) j ≤ 0) ∧
    fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (xStar, yStar, wStar, zStar) d = 0 ∧
    Matrix.diagonal wStar *ᵥ d.2.1 + Matrix.diagonal yStar *ᵥ d.2.2.1 = 0}

private lemma posTangentConeAt_subset_mpecLinearizedCone
    {xStar : Fin n → ℝ} {yStar wStar : Fin m → ℝ} {zStar : Fin l → ℝ}
    (hfeas : P.IsFeasible xStar yStar wStar zStar)
    (hF : DifferentiableAt ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
      (xStar, yStar, wStar, zStar)) :
    posTangentConeAt P.feasibleSet (xStar, yStar, wStar, zStar) ⊆
      P.mpecLinearizedCone xStar yStar wStar zStar := by
  intro d hd
  let uStar := (xStar, yStar, wStar, zStar)
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hd with
    ⟨h, w, hhpos, hh₀, hw, hmem⟩
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · have hle : ∀ᶠ q in atTop, (P.upperMat *ᵥ (w q).1) j ≤ 0 := by
      filter_upwards [hmem] with q hq
      have hup : (P.upperMat *ᵥ (xStar + h q • (w q).1)) j ≤ P.upperRhs j :=
        (P.mem_feasibleSet_iff.mp hq).mem_upperSet j
      have hlin : (P.upperMat *ᵥ (xStar + h q • (w q).1)) j =
          (P.upperMat *ᵥ xStar) j + h q * (P.upperMat *ᵥ (w q).1) j := by
        simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin, hj] at hup
      have hmul : h q * (P.upperMat *ᵥ (w q).1) j ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hmul (hhpos q)
    have htend : Tendsto (fun q ↦ (P.upperMat *ᵥ (w q).1) j) atTop
        (𝓝 ((P.upperMat *ᵥ d.1) j)) := by
      have hcont : Continuous (fun v : Fin n → ℝ ↦ (P.upperMat *ᵥ v) j) :=
        (continuous_apply j).comp P.upperMat.mulVecLin.toContinuousLinearMap.continuous
      exact hcont.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hw)
    exact le_of_tendsto htend hle
  · let DF := fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
    have hDF_tend : Tendsto (fun q ↦ DF (w q)) atTop (𝓝 (DF d)) :=
      DF.continuous.tendsto d |>.comp hw
    have hDF_zero : Tendsto (fun q ↦ DF (w q)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ho := hF.hasFDerivAt.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hnorm_w : ∀ᶠ q in atTop, ‖w q‖ ≤ ‖d‖ + 1 := by
        filter_upwards [hw.norm.eventually (Iio_mem_nhds (lt_add_one ‖d‖))] with q hq
        exact hq.le
      have hδ : 0 < ε / (2 * (‖d‖ + 1)) := div_pos hε (by positivity)
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho hδ)
      have hhw : Tendsto (fun q ↦ ‖h q • w q‖) atTop (𝓝 0) := by
        simpa [norm_smul, Real.norm_of_nonneg (hhpos _).le] using hh₀.mul hw.norm
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmem.and (hnorm_w.and
        (hhw.eventually (Iio_mem_nhds hr_pos))))
      refine ⟨N, fun q hq ↦ ?_⟩
      obtain ⟨hq_mem, hqw, hqr⟩ := hN q hq
      have heq0 : P.eqMap (uStar + h q • w q).1 (uStar + h q • w q).2.1
          (uStar + h q • w q).2.2.1 (uStar + h q • w q).2.2.2 = 0 :=
        (P.mem_feasibleSet_iff.mp hq_mem).eqMap_eq_zero
      have hdist : dist (uStar + h q • w q) (xStar, yStar, wStar, zStar) < r := by
        simpa [uStar, dist_eq_norm, add_sub_cancel_left] using hqr
      have hbound := hr hdist
      have hdiff : uStar + h q • w q - (xStar, yStar, wStar, zStar) = h q • w q :=
        add_sub_cancel_left (xStar, yStar, wStar, zStar) (h q • w q)
      rw [heq0, hfeas.eqMap_eq_zero, hdiff, sub_zero, zero_sub, norm_neg, map_smul, norm_smul,
        Real.norm_of_nonneg (hhpos q).le, norm_smul, Real.norm_of_nonneg (hhpos q).le] at hbound
      have hcancel : ‖DF (w q)‖ ≤ (ε / (2 * (‖d‖ + 1))) * ‖w q‖ :=
        le_of_mul_le_mul_left (by linarith [hbound]) (hhpos q)
      have hle : ‖w q‖ * (ε / (2 * (‖d‖ + 1))) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right hqw hδ.le).trans_eq (by field_simp)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), mul_comm] at *
      linarith
    exact tendsto_nhds_unique hDF_tend hDF_zero
  · ext i
    simp only [Pi.add_apply, mulVec_diagonal, Pi.zero_apply]
    have hprod_zero : ∀ᶠ q in atTop,
        wStar i * (w q).2.1 i + yStar i * (w q).2.2.1 i +
          h q * ((w q).2.1 i * (w q).2.2.1 i) = 0 := by
      filter_upwards [hmem] with q hq
      have hmul : (yStar i + h q * (w q).2.1 i) * (wStar i + h q * (w q).2.2.1 i) = 0 :=
        (P.mem_feasibleSet_iff.mp hq).mul_eq_zero i
      have hyw : yStar i * wStar i = 0 := hfeas.mul_eq_zero i
      have hfac : h q * (wStar i * (w q).2.1 i + yStar i * (w q).2.2.1 i +
          h q * ((w q).2.1 i * (w q).2.2.1 i)) = 0 := by
        linear_combination hmul - hyw
      exact (mul_eq_zero.mp hfac).resolve_left (hhpos q).ne'
    have htend : Tendsto (fun q ↦ wStar i * (w q).2.1 i + yStar i * (w q).2.2.1 i +
        h q * ((w q).2.1 i * (w q).2.2.1 i)) atTop
        (𝓝 (wStar i * d.2.1 i + yStar i * d.2.2.1 i + 0 * (d.2.1 i * d.2.2.1 i))) := by
      have hy_t : Tendsto (fun q ↦ (w q).2.1 i) atTop (𝓝 (d.2.1 i)) :=
        (continuous_apply i).tendsto d.2.1 |>.comp (continuous_fst.tendsto _ |>.comp
          (continuous_snd.tendsto _ |>.comp hw))
      have hw_t : Tendsto (fun q ↦ (w q).2.2.1 i) atTop (𝓝 (d.2.2.1 i)) :=
        (continuous_apply i).tendsto d.2.2.1 |>.comp (continuous_fst.tendsto _ |>.comp
          (continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hw)))
      exact ((tendsto_const_nhds.mul hy_t).add (tendsto_const_nhds.mul hw_t)).add
        (hh₀.mul (hy_t.mul hw_t))
    have htend0 : Tendsto (fun q ↦ wStar i * (w q).2.1 i + yStar i * (w q).2.2.1 i +
        h q * ((w q).2.1 i * (w q).2.2.1 i)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [hprod_zero] with q hq; exact hq.symm)
    simpa using tendsto_nhds_unique htend htend0

private lemma exists_feasible_curve_of_mpecLinearizedCone
    {xStar : Fin n → ℝ} {yStar wStar : Fin m → ℝ} {zStar : Fin l → ℝ}
    (hfeas : P.IsFeasible xStar yStar wStar zStar)
    (hsc : IsStrictlyComplementary yStar wStar)
    (hM : Function.Injective (P.mStarMat (xStar, yStar, wStar, zStar)).mulVec)
    (hF : HasStrictFDerivAt (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
      (fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (xStar, yStar, wStar, zStar))
      (xStar, yStar, wStar, zStar))
    {d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (hd : d ∈ P.mpecLinearizedCone xStar yStar wStar zStar) :
    d ∈ posTangentConeAt P.feasibleSet (xStar, yStar, wStar, zStar) := by
  classical
  let uStar := (xStar, yStar, wStar, zStar)
  let E := (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)
  let Fcod := (Fin n → ℝ) × (Fin (m + l) ⊕ Fin m → ℝ)
  let sel : E →L[ℝ] (Fin m → ℝ) :=
    { toFun := fun u i ↦ if 0 < yStar i then u.2.2.1 i else u.2.1 i
      map_add' := fun u v ↦ by ext i; by_cases h : 0 < yStar i <;> simp [h] <;> rfl
      map_smul' := fun c u ↦ by ext i; by_cases h : 0 < yStar i <;> simp [h] <;> rfl
      cont := continuous_pi fun i ↦ by split_ifs <;> fun_prop }
  let Φ : E → Fcod := fun u ↦
    (u.1, Sum.elim (P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (sel u))
  let DF := fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
  let sumElimCLM : (Fin (m + l) → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin (m + l) ⊕ Fin m → ℝ) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun p q ↦ by ext k; rcases k with r | i <;> rfl
      map_smul' := fun c p ↦ by ext k; rcases k with r | i <;> rfl
      cont := continuous_pi fun k ↦ by
        rcases k with r | i
        · exact (continuous_apply r).comp continuous_fst
        · exact (continuous_apply i).comp continuous_snd }
  let Lmap : E →L[ℝ] Fcod :=
    ContinuousLinearMap.fst ℝ (Fin n → ℝ) _ |>.prod
      (sumElimCLM.comp (DF.prod sel))
  have hL_apply : ∀ u : E, Lmap u = (u.1, Sum.elim (DF u) (sel u)) := fun _ ↦ rfl
  have hΦ_deriv : HasStrictFDerivAt Φ Lmap uStar :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ)).prodMk
      (sumElimCLM.hasStrictFDerivAt.comp uStar (hF.prodMk sel.hasStrictFDerivAt))
  have hsel_eq : ∀ u : E, ∀ i : Fin m, sel u i = if 0 < yStar i then u.2.2.1 i else u.2.1 i :=
    fun _ _ ↦ rfl
  have hL_inj : Function.Injective Lmap := by
    intro u₁ u₂ hu
    have hdiff : Lmap (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    let v := u₁ - u₂
    have hvx : v.1 = 0 := congrArg Prod.fst hdiff
    have hvF : DF v = 0 := by
      ext row
      exact congrFun (congrArg Prod.snd hdiff) (Sum.inl row)
    have hvsel : sel v = 0 := by
      ext i
      exact congrFun (congrArg Prod.snd hdiff) (Sum.inr i)
    have hM_ker : P.mStarMat uStar *ᵥ Sum.elim v.2.1 (Sum.elim v.2.2.1 v.2.2.2) = 0 := by
      rw [mStarMat_def, Complementarity.interiorBlock_mulVec]
      ext (row | i)
      · have hDFv := P.fderiv_eqMap_apply uStar v
        rw [hvF, hvx, mulVec_zero, zero_add] at hDFv
        simpa [Function.comp_def] using congrFun hDFv.symm row
      · simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl, Pi.zero_apply]
        have hsi : sel v i = 0 := congrFun hvsel i
        rw [hsel_eq] at hsi
        change wStar i * v.2.1 i + yStar i * v.2.2.1 i = 0
        by_cases hyi : 0 < yStar i
        · have hwi : wStar i = 0 :=
            (mul_eq_zero.mp (hfeas.mul_eq_zero i)).resolve_left hyi.ne'
          simp only [hyi, ↓reduceIte] at hsi
          simp [hwi, hsi]
        · have hy0 : yStar i = 0 := le_antisymm (not_lt.mp hyi) (hfeas.y_nonneg i)
          simp only [hyi, ↓reduceIte] at hsi
          simp [hy0, hsi]
    have hzero : Sum.elim v.2.1 (Sum.elim v.2.2.1 v.2.2.2) = 0 :=
      hM (by rw [mulVec_zero]; exact hM_ker)
    have hv0 : v = 0 := by
      ext j
      · exact congrFun hvx j
      · exact congrFun hzero (Sum.inl j)
      · exact congrFun hzero (Sum.inr (Sum.inl j))
      · exact congrFun hzero (Sum.inr (Sum.inr j))
    exact sub_eq_zero.mp hv0
  have hfin : Module.finrank ℝ E = Module.finrank ℝ Fcod := by
    simp only [E, Fcod, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_sum]
    omega
  have hL_bij : Function.Bijective Lmap.toLinearMap :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  let L : E ≃L[ℝ] Fcod := (LinearEquiv.ofBijective Lmap.toLinearMap hL_bij).toContinuousLinearEquiv
  have hΦ_deriv' : HasStrictFDerivAt Φ (L : E →L[ℝ] Fcod) uStar := hΦ_deriv
  let inv := hΦ_deriv'.localInverse Φ L uStar
  let line : ℝ → Fcod := fun t ↦ Φ uStar + t • (d.1, 0)
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hLd : (L : E →L[ℝ] Fcod) d = (d.1, 0) := by
    change Lmap d = (d.1, 0)
    rw [hL_apply]
    refine Prod.ext rfl ?_
    ext (row | i)
    · exact congrFun hd.2.1 row
    · simp only [Sum.elim_inr, Pi.zero_apply]
      rw [hsel_eq]
      have hcomp := congrFun hd.2.2 i
      simp only [Pi.add_apply, mulVec_diagonal, Pi.zero_apply] at hcomp
      by_cases hyi : 0 < yStar i
      · simp only [hyi, ↓reduceIte]
        have hwi : wStar i = 0 := (mul_eq_zero.mp (hfeas.mul_eq_zero i)).resolve_left hyi.ne'
        rw [hwi, zero_mul, zero_add] at hcomp
        exact (mul_eq_zero.mp hcomp).resolve_left hyi.ne'
      · simp only [hyi, ↓reduceIte]
        have hy0 : yStar i = 0 := le_antisymm (not_lt.mp hyi) (hfeas.y_nonneg i)
        have hwi : 0 < wStar i := by
          have hsc_i := hsc i
          linarith
        rw [hy0, zero_mul, add_zero] at hcomp
        exact (mul_eq_zero.mp hcomp).resolve_left hwi.ne'
  have hΦu : Φ uStar = (xStar, 0) := by
    refine Prod.ext rfl ?_
    ext (row | i)
    · exact congrFun hfeas.eqMap_eq_zero row
    · simp only [Pi.zero_apply]
      change sel uStar i = 0
      rw [hsel_eq]
      by_cases hyi : 0 < yStar i
      · split_ifs; exact (mul_eq_zero.mp (hfeas.mul_eq_zero i)).resolve_left hyi.ne'
      · split_ifs; exact le_antisymm (not_lt.mp hyi) (hfeas.y_nonneg i)
  have hline0 : line 0 = Φ uStar := by simp [line]
  have hγ0 : γ 0 = uStar := by
    change inv (line 0) = uStar; rw [hline0]; exact hΦ_deriv'.localInverse_apply_image
  have hline_deriv : HasDerivAt line (d.1, 0) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const ((d.1, 0) : Fcod)
    rw [one_smul] at h1; exact h1.const_add (Φ uStar)
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv : HasFDerivAt inv (L.symm : Fcod →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hΦ_deriv'.to_localInverse.hasFDerivAt
    have hLsymm : L.symm (d.1, 0) = d := by rw [← hLd]; exact L.symm_apply_apply d
    simpa [γ, Function.comp_def, hLsymm] using hinv.comp_hasDerivAt 0 hline_deriv
  have hΦγ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Φ (γ t) = (xStar + t • d.1, 0) := by
    have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 (Φ uStar)) := by
      simpa [hline0] using hline_deriv.continuousAt.tendsto
    filter_upwards [htend.eventually hΦ_deriv'.eventually_right_inverse] with t ht
    rw [ht]; simp only [line, hΦu]
    refine Prod.ext rfl ?_
    change (0 : Fin (m + l) ⊕ Fin m → ℝ) + t • 0 = 0
    simp
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 uStar) := by
    simpa [hγ0] using hγ_deriv.continuousAt.tendsto
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (γ t).1 ∈ P.upperSet := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin k,
        (P.upperMat *ᵥ (xStar + t • d.1)) j ≤ P.upperRhs j :=
      Filter.eventually_all.mpr fun j ↦ by
        rcases (hfeas.mem_upperSet j).eq_or_lt with heq | hlt
        · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
          have hlin : (P.upperMat *ᵥ (xStar + t • d.1)) j =
              (P.upperMat *ᵥ xStar) j + t * (P.upperMat *ᵥ d.1) j := by
            simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hlin, heq]; nlinarith [ht.le, hd.1 j heq]
        · have htend_j : Tendsto (fun t : ℝ ↦ (P.upperMat *ᵥ (xStar + t • d.1)) j) (𝓝 0)
              (𝓝 ((P.upperMat *ᵥ xStar) j)) := by
            have hcont : Continuous fun t : ℝ ↦ (P.upperMat *ᵥ (xStar + t • d.1)) j :=
              ((continuous_apply j).comp P.upperMat.mulVecLin.toContinuousLinearMap.continuous).comp
                (continuous_const.add (continuous_id.smul continuous_const))
            simpa using hcont.tendsto 0
          filter_upwards [nhdsWithin_le_nhds (htend_j.eventually (Iio_mem_nhds hlt))] with t ht
          exact ht.le
    filter_upwards [nhdsWithin_le_nhds hΦγ, hev] with t htΦ htj
    have hx : (γ t).1 = xStar + t • d.1 := congrArg Prod.fst htΦ
    intro j; rw [hx]; exact htj j
  have hpos_y : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i : Fin m, 0 < yStar i → 0 ≤ (γ t).2.1 i :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hyi : 0 < yStar i
      · have ht : Tendsto (fun t ↦ (γ t).2.1 i) (𝓝 0) (𝓝 (yStar i)) :=
          ((continuous_apply i).tendsto yStar).comp
            (continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
              hγ_tend))
        filter_upwards [ht.eventually (Ioi_mem_nhds hyi)] with t hpos _; exact hpos.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hyi
  have hpos_w : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i : Fin m, ¬ (0 < yStar i) → 0 ≤ (γ t).2.2.1 i :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hyi : 0 < yStar i
      · exact Eventually.of_forall fun _ h ↦ absurd hyi h
      · have hy0 : yStar i = 0 := le_antisymm (not_lt.mp hyi) (hfeas.y_nonneg i)
        have hwi : 0 < wStar i := by linarith [hsc i]
        have ht : Tendsto (fun t ↦ (γ t).2.2.1 i) (𝓝 0) (𝓝 (wStar i)) :=
          ((continuous_apply i).tendsto wStar).comp
            (continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
              (continuous_snd.continuousAt.tendsto.comp hγ_tend)))
        filter_upwards [ht.eventually (Ioi_mem_nhds hwi)] with t hpos _; exact hpos.le
  have hγ_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ P.feasibleSet := by
    filter_upwards [hupper, nhdsWithin_le_nhds hΦγ, nhdsWithin_le_nhds hpos_y,
      nhdsWithin_le_nhds hpos_w] with t htu htΦ hty htw
    rw [P.mem_feasibleSet_iff, P.isFeasible_iff_mul_eq_zero]
    refine ⟨htu, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext row; exact congrFun (congrArg Prod.snd htΦ) (Sum.inl row)
    · by_cases hyi : 0 < yStar i
      · exact hty i hyi
      · have hsi : sel (γ t) i = 0 := congrFun (congrArg Prod.snd htΦ) (Sum.inr i)
        rw [hsel_eq] at hsi; simp only [hyi, ↓reduceIte] at hsi; rw [hsi]
    · by_cases hyi : 0 < yStar i
      · have hsi : sel (γ t) i = 0 := congrFun (congrArg Prod.snd htΦ) (Sum.inr i)
        rw [hsel_eq] at hsi; simp only [hyi, ↓reduceIte] at hsi; rw [hsi]
      · exact htw i hyi
    · have hsi : sel (γ t) i = 0 := congrFun (congrArg Prod.snd htΦ) (Sum.inr i)
      rw [hsel_eq] at hsi
      by_cases hyi : 0 < yStar i
      · simp only [hyi, ↓reduceIte] at hsi; rw [hsi, mul_zero]
      · simp only [hyi, ↓reduceIte] at hsi; rw [hsi, zero_mul]
  have hsecant : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - uStar)) (𝓝[>] 0) (𝓝 d) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hγ_deriv
    refine (hslope.mono_left (nhdsWithin_mono (0 : ℝ)
      (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp [slope_def_module, hγ0]
  exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγ_feas hsecant

/-- **Theorem 2.2 (KKT form under strict complementarity)**: at a feasible, strictly complementary
point `uStar = (xStar, yStar, wStar, zStar)` where `M^*` is nonsingular (`Function.Injective
(P.mStarMat uStar).mulVec`), `P.obj` is differentiable, and `P.eqMap` is strictly differentiable,
Bouligand stationarity `P.IsStationary uStar` holds iff there exist multipliers `(ζ, π, ξ)`
satisfying the four KKT gradient equations and upper-level complementarity `ζ ≥ 0`,
`ζ ⬝ᵥ (a - G x^*) = 0`. -/
theorem isStationary_iff_exists_kktMultipliers
    {xStar : Fin n → ℝ} {yStar wStar : Fin m → ℝ} {zStar : Fin l → ℝ}
    (hfeas : P.IsFeasible xStar yStar wStar zStar)
    (hsc : IsStrictlyComplementary yStar wStar)
    (hM : Function.Injective (P.mStarMat (xStar, yStar, wStar, zStar)).mulVec)
    (hf : DifferentiableAt ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2)
      (xStar, yStar, wStar, zStar))
    (hF : HasStrictFDerivAt (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
      (fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (xStar, yStar, wStar, zStar))
      (xStar, yStar, wStar, zStar)) :
    P.IsStationary (xStar, yStar, wStar, zStar) ↔
      ∃ (zeta : Fin k → ℝ) (pi : Fin (m + l) → ℝ) (xi : Fin m → ℝ),
        P.objGradX (xStar, yStar, wStar, zStar) -
            (P.eqJacX (xStar, yStar, wStar, zStar))ᵀ *ᵥ pi +
            P.upperMatᵀ *ᵥ zeta = 0 ∧
          P.objGradY (xStar, yStar, wStar, zStar) -
            (P.eqJacY (xStar, yStar, wStar, zStar))ᵀ *ᵥ pi -
            Matrix.diagonal wStar *ᵥ xi = 0 ∧
          P.objGradW (xStar, yStar, wStar, zStar) -
            (P.eqJacW (xStar, yStar, wStar, zStar))ᵀ *ᵥ pi -
            Matrix.diagonal yStar *ᵥ xi = 0 ∧
          P.objGradZ (xStar, yStar, wStar, zStar) -
            (P.eqJacZ (xStar, yStar, wStar, zStar))ᵀ *ᵥ pi = 0 ∧
          (∀ j, 0 ≤ zeta j) ∧ zeta ⬝ᵥ (P.upperRhs - P.upperMat *ᵥ xStar) = 0 := by
  classical
  let uStar := (xStar, yStar, wStar, zStar)
  let E := (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)
  have hu_mem : uStar ∈ P.feasibleSet := hfeas
  constructor
  · intro hstat
    let A := {j : Fin k // (P.upperMat *ᵥ xStar) j = P.upperRhs j}
    let DF := fderiv ℝ (fun u ↦ P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
    let eqCLM (row : Fin (m + l)) : StrongDual ℝ E :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + l) ↦ ℝ) row).comp DF
    let compCLM (i : Fin m) : StrongDual ℝ E :=
      { toFun := fun d ↦ wStar i * d.2.1 i + yStar i * d.2.2.1 i
        map_add' := fun d₁ d₂ ↦ by
          change wStar i * (d₁.2.1 i + d₂.2.1 i) + yStar i * (d₁.2.2.1 i + d₂.2.2.1 i) = _; ring
        map_smul' := fun c d ↦ by
          change wStar i * (c * d.2.1 i) + yStar i * (c * d.2.2.1 i) = _
          simp only [RingHom.id_apply]; ring
        cont := by fun_prop }
    let upCLM (j : A) : StrongDual ℝ E :=
      { toFun := fun d ↦ -(P.upperMat *ᵥ d.1) j.1
        map_add' := fun d₁ d₂ ↦ by
          change -(P.upperMat *ᵥ (d₁.1 + d₂.1)) j.1 = _; simp [mulVec_add]; ring
        map_smul' := fun c d ↦ by
          change -(P.upperMat *ᵥ (c • d.1)) j.1 = _; simp [mulVec_smul]
        cont := ((continuous_apply j.1).comp
          P.upperMat.mulVecLin.toContinuousLinearMap.continuous).comp continuous_fst |>.neg }
    let fFam : (Fin (m + l) ⊕ Fin (m + l)) ⊕ (Fin m ⊕ Fin m) ⊕ A → StrongDual ℝ E :=
      Sum.elim (Sum.elim eqCLM (fun row ↦ -eqCLM row))
        (Sum.elim (Sum.elim compCLM (fun i ↦ -compCLM i)) upCLM)
    have hnonneg : ∀ d : E, (∀ q, 0 ≤ fFam q d) →
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d := fun d hd ↦
      (P.isStationary_iff.mp hstat).2 d
        (P.exists_feasible_curve_of_mpecLinearizedCone hfeas hsc hM hF ⟨fun j hj ↦ by
          have h0 : 0 ≤ -(P.upperMat *ᵥ d.1) j := hd (Sum.inr (Sum.inr ⟨j, hj⟩))
          linarith, by
          ext row; simp only [Pi.zero_apply]
          have hpos : 0 ≤ DF d row := by simpa [fFam, eqCLM] using hd (Sum.inl (Sum.inl row))
          have hneg : 0 ≤ -(DF d row) := by simpa [fFam, eqCLM] using hd (Sum.inl (Sum.inr row))
          change DF d row = 0; linarith, by
          ext i; simp only [Pi.add_apply, mulVec_diagonal, Pi.zero_apply]
          have hpos : 0 ≤ wStar i * d.2.1 i + yStar i * d.2.2.1 i :=
            hd (Sum.inr (Sum.inl (Sum.inl i)))
          have hneg : 0 ≤ -(wStar i * d.2.1 i + yStar i * d.2.2.1 i) :=
            hd (Sum.inr (Sum.inl (Sum.inr i)))
          linarith⟩)
    obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg fFam
      (fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar) hnonneg
    let pi : Fin (m + l) → ℝ := fun row ↦ c (Sum.inl (Sum.inl row)) - c (Sum.inl (Sum.inr row))
    let xi : Fin m → ℝ := fun i ↦
      c (Sum.inr (Sum.inl (Sum.inl i))) - c (Sum.inr (Sum.inl (Sum.inr i)))
    let zeta : Fin k → ℝ := fun j ↦
      if hj : (P.upperMat *ᵥ xStar) j = P.upperRhs j then c (Sum.inr (Sum.inr ⟨j, hj⟩)) else 0
    have hsum_eval : ∀ d : E,
        fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar d =
          pi ⬝ᵥ (DF d) + xi ⬝ᵥ (Matrix.diagonal wStar *ᵥ d.2.1 +
            Matrix.diagonal yStar *ᵥ d.2.2.1) - zeta ⬝ᵥ (P.upperMat *ᵥ d.1) := by
      intro d
      have hev := congr_arg (fun L : StrongDual ℝ E ↦ L d) hcsum
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, fFam, Sum.elim_inl, Sum.elim_inr, add_apply] at hev
      have h1 : (∑ row : Fin (m + l), c (Sum.inl (Sum.inl row)) * eqCLM row d) +
          ∑ row : Fin (m + l), c (Sum.inl (Sum.inr row)) * (-eqCLM row) d = pi ⬝ᵥ DF d := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun row _ ↦ ?_
        simp only [pi, eqCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          neg_apply]; ring
      have h2 : (∑ i : Fin m, c (Sum.inr (Sum.inl (Sum.inl i))) * compCLM i d) +
          ∑ i : Fin m, c (Sum.inr (Sum.inl (Sum.inr i))) * (-compCLM i) d =
          xi ⬝ᵥ (Matrix.diagonal wStar *ᵥ d.2.1 + Matrix.diagonal yStar *ᵥ d.2.2.1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [xi, neg_apply, Pi.add_apply, mulVec_diagonal]
        change c (Sum.inr (Sum.inl (Sum.inl i))) * (wStar i * d.2.1 i + yStar i * d.2.2.1 i) +
            c (Sum.inr (Sum.inl (Sum.inr i))) * -(wStar i * d.2.1 i + yStar i * d.2.2.1 i) =
            (c (Sum.inr (Sum.inl (Sum.inl i))) - c (Sum.inr (Sum.inl (Sum.inr i)))) *
              (wStar i * d.2.1 i + yStar i * d.2.2.1 i)
        ring
      have h3 : (∑ j : A, c (Sum.inr (Sum.inr j)) * upCLM j d) =
          -(zeta ⬝ᵥ (P.upperMat *ᵥ d.1)) := by
        calc
          (∑ j : A, c (Sum.inr (Sum.inr j)) * upCLM j d)
              = ∑ j : A, -(zeta j.1 * (P.upperMat *ᵥ d.1) j.1) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  change c (Sum.inr (Sum.inr j)) * -(P.upperMat *ᵥ d.1) j.1 = _
                  simp [zeta, j.2]
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (P.upperMat *ᵥ xStar) j = P.upperRhs j),
                -(zeta j * (P.upperMat *ᵥ d.1) j) :=
              (Finset.sum_subtype (Finset.univ.filter
                (fun j : Fin k ↦ (P.upperMat *ᵥ xStar) j = P.upperRhs j))
                (fun _ ↦ by simp) fun j ↦ -(zeta j * (P.upperMat *ᵥ d.1) j)).symm
          _ = ∑ j : Fin k, -(zeta j * (P.upperMat *ᵥ d.1) j) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
              have hnj : ¬ (P.upperMat *ᵥ xStar) j = P.upperRhs j := by simpa using hj
              simp [zeta, hnj]
          _ = -(zeta ⬝ᵥ (P.upperMat *ᵥ d.1)) := by rw [Finset.sum_neg_distrib, dotProduct]
      rw [← hev, h1, h2, h3]; ring
    refine ⟨zeta, pi, xi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext j
      have h := hsum_eval (Pi.single j 1, 0, 0, 0)
      have hF_j : DF (Pi.single j 1, 0, 0, 0) = fun row ↦ P.eqJacX uStar row j := by ext r; rfl
      have hG_j : P.upperMat *ᵥ Pi.single j 1 = fun r ↦ P.upperMat r j := by
        ext r; simp only [mulVec, dotProduct]
        rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Pi.single_eq_of_ne hj'])
          (fun h' ↦ absurd (Finset.mem_univ j) h'), Pi.single_eq_same, mul_one]
      have hobj : fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
          (Pi.single j 1, 0, 0, 0) = P.objGradX uStar j := rfl
      rw [hobj, hF_j, hG_j, dotProduct_comm pi, dotProduct_comm zeta] at h
      rw [mulVec_zero, mulVec_zero, add_zero, dotProduct_zero, add_zero] at h
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct,
        transpose_apply] at h ⊢
      linarith
    · ext i
      have h := hsum_eval (0, Pi.single i 1, 0, 0)
      have hF_i : DF (0, Pi.single i 1, 0, 0) = fun row ↦ P.eqJacY uStar row i := by ext r; rfl
      have hobj : fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
          (0, Pi.single i 1, 0, 0) = P.objGradY uStar i := rfl
      have hd_i : xi ⬝ᵥ (Matrix.diagonal wStar *ᵥ Pi.single i 1) = wStar i * xi i := by
        simp only [dotProduct, mulVec_diagonal]
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi'])
          (fun h' ↦ absurd (Finset.mem_univ i) h'), Pi.single_eq_same, mul_one, mul_comm]
      rw [hF_i, hobj, dotProduct_comm pi] at h
      simp only [mulVec_zero, dotProduct_zero, sub_zero, add_zero] at h
      rw [hd_i] at h
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [mulVec_diagonal]
      simp only [mulVec, transpose_apply]
      change P.objGradY uStar i - (fun row ↦ P.eqJacY uStar row i) ⬝ᵥ pi - wStar i * xi i = 0
      linarith
    · ext i
      have h := hsum_eval (0, 0, Pi.single i 1, 0)
      have hF_i : DF (0, 0, Pi.single i 1, 0) = fun row ↦ P.eqJacW uStar row i := by ext r; rfl
      have hobj : fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
          (0, 0, Pi.single i 1, 0) = P.objGradW uStar i := rfl
      have hd_i : xi ⬝ᵥ (Matrix.diagonal yStar *ᵥ Pi.single i 1) = yStar i * xi i := by
        simp only [dotProduct, mulVec_diagonal]
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi'])
          (fun h' ↦ absurd (Finset.mem_univ i) h'), Pi.single_eq_same, mul_one, mul_comm]
      rw [hF_i, hobj, dotProduct_comm pi] at h
      simp only [mulVec_zero, dotProduct_zero, sub_zero, zero_add] at h
      rw [hd_i] at h
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [mulVec_diagonal]
      simp only [mulVec, transpose_apply]
      change P.objGradW uStar i - (fun row ↦ P.eqJacW uStar row i) ⬝ᵥ pi - yStar i * xi i = 0
      linarith
    · ext r
      have h := hsum_eval (0, 0, 0, Pi.single r 1)
      have hF_r : DF (0, 0, 0, Pi.single r 1) = fun row ↦ P.eqJacZ uStar row r := by ext q; rfl
      have hobj : fderiv ℝ (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) uStar
          (0, 0, 0, Pi.single r 1) = P.objGradZ uStar r := rfl
      rw [hF_r, hobj, dotProduct_comm pi] at h
      simp only [mulVec_zero, add_zero, dotProduct_zero, sub_zero] at h
      simp only [Pi.sub_apply, Pi.zero_apply, mulVec, transpose_apply]
      change P.objGradZ uStar r - (fun row ↦ P.eqJacZ uStar row r) ⬝ᵥ pi = 0
      linarith
    · intro j; dsimp only [zeta]; split_ifs with hj
      · exact hc_nn (Sum.inr (Sum.inr ⟨j, hj⟩))
      · exact le_rfl
    · refine Finset.sum_eq_zero fun j _ ↦ ?_; dsimp only [zeta]; split_ifs with hj <;> simp [hj]
  · rintro ⟨zeta, pi, xi, hX, hY, hW, hZ, hzeta_nn, hzeta_comp⟩
    refine ⟨hu_mem, fun d hd ↦ ?_⟩
    have hd_lin := P.posTangentConeAt_subset_mpecLinearizedCone hfeas hF.differentiableAt hd
    rw [← hf.hasFDerivAt.fderiv, P.fderiv_obj_apply uStar d]
    have hx_dot : P.objGradX uStar ⬝ᵥ d.1 =
        (P.eqJacX uStar *ᵥ d.1) ⬝ᵥ pi - (P.upperMat *ᵥ d.1) ⬝ᵥ zeta := by
      have hX' : P.objGradX uStar = (P.eqJacX uStar)ᵀ *ᵥ pi - P.upperMatᵀ *ᵥ zeta := by
        ext j; have hXj := congrFun hX j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hXj ⊢; linarith
      rw [hX', sub_dotProduct, dotProduct_comm ((P.eqJacX uStar)ᵀ *ᵥ pi), dotProduct_mulVec,
        vecMul_transpose, dotProduct_comm (P.upperMatᵀ *ᵥ zeta), dotProduct_mulVec,
        vecMul_transpose]
    have hy_dot : P.objGradY uStar ⬝ᵥ d.2.1 =
        (P.eqJacY uStar *ᵥ d.2.1) ⬝ᵥ pi + (Matrix.diagonal wStar *ᵥ d.2.1) ⬝ᵥ xi := by
      have hY' : P.objGradY uStar = (P.eqJacY uStar)ᵀ *ᵥ pi + Matrix.diagonal wStar *ᵥ xi := by
        ext i; have hYi := congrFun hY i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hYi ⊢; linarith
      rw [hY', add_dotProduct, dotProduct_comm ((P.eqJacY uStar)ᵀ *ᵥ pi), dotProduct_mulVec,
        vecMul_transpose]
      congr 1; simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw_dot : P.objGradW uStar ⬝ᵥ d.2.2.1 =
        (P.eqJacW uStar *ᵥ d.2.2.1) ⬝ᵥ pi + (Matrix.diagonal yStar *ᵥ d.2.2.1) ⬝ᵥ xi := by
      have hW' : P.objGradW uStar = (P.eqJacW uStar)ᵀ *ᵥ pi + Matrix.diagonal yStar *ᵥ xi := by
        ext i; have hWi := congrFun hW i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hWi ⊢; linarith
      rw [hW', add_dotProduct, dotProduct_comm ((P.eqJacW uStar)ᵀ *ᵥ pi), dotProduct_mulVec,
        vecMul_transpose]
      congr 1; simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hz_dot : P.objGradZ uStar ⬝ᵥ d.2.2.2 = (P.eqJacZ uStar *ᵥ d.2.2.2) ⬝ᵥ pi := by
      have hZ' : P.objGradZ uStar = (P.eqJacZ uStar)ᵀ *ᵥ pi := by
        ext r; have hZr := congrFun hZ r
        simp only [Pi.sub_apply, Pi.zero_apply] at hZr ⊢; linarith
      rw [hZ', dotProduct_comm ((P.eqJacZ uStar)ᵀ *ᵥ pi), dotProduct_mulVec, vecMul_transpose]
    have hF_d : P.eqJacX uStar *ᵥ d.1 + P.eqJacY uStar *ᵥ d.2.1 +
        P.eqJacW uStar *ᵥ d.2.2.1 + P.eqJacZ uStar *ᵥ d.2.2.2 = 0 := by
      rw [← P.fderiv_eqMap_apply uStar d]
      exact hd_lin.2.1
    have hsum_pi : (P.eqJacX uStar *ᵥ d.1) ⬝ᵥ pi + (P.eqJacY uStar *ᵥ d.2.1) ⬝ᵥ pi +
        (P.eqJacW uStar *ᵥ d.2.2.1) ⬝ᵥ pi + (P.eqJacZ uStar *ᵥ d.2.2.2) ⬝ᵥ pi = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, hF_d, zero_dotProduct]
    have hsum_xi : (Matrix.diagonal wStar *ᵥ d.2.1) ⬝ᵥ xi +
        (Matrix.diagonal yStar *ᵥ d.2.2.1) ⬝ᵥ xi = 0 := by
      rw [← add_dotProduct, hd_lin.2.2, zero_dotProduct]
    have hzeta_d : (P.upperMat *ᵥ d.1) ⬝ᵥ zeta ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rcases (hfeas.mem_upperSet j).eq_or_lt with heq | hlt
      · exact mul_nonpos_of_nonpos_of_nonneg (hd_lin.1 j heq) (hzeta_nn j)
      · have hmul0 : zeta j * (P.upperRhs - P.upperMat *ᵥ xStar) j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
            mul_nonneg (hzeta_nn r) (sub_nonneg.mpr (hfeas.mem_upperSet r))).mp hzeta_comp j
            (Finset.mem_univ j)
        have hne : (P.upperRhs - P.upperMat *ᵥ xStar) j ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hzj : zeta j = 0 := (mul_eq_zero.mp hmul0).resolve_right hne
        rw [hzj, mul_zero]
    linarith

end KKTTheorem

end MPECProgram

/-! ### 4. MPEC $LH^*$ Specialization and Computational Problem 1 -/

section LHStarSpecialization

/-- Canonical index partition equivalence `(alphaSet y w ⊕ betaSet y w ⊕ gammaSet y w) ≃ Fin m`
whenever `y ≥ 0`, `w ≥ 0`, and `y ⬝ᵥ w = 0`. -/
noncomputable def alphaBetaGammaEquiv {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) :
    (alphaSet y w ⊕ betaSet y w ⊕ gammaSet y w) ≃ Fin m where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun i := by
    classical
    exact if hiα : i ∈ alphaSet y w then Sum.inl ⟨i, hiα⟩
      else if hiβ : i ∈ betaSet y w then Sum.inr (Sum.inl ⟨i, hiβ⟩)
      else Sum.inr (Sum.inr ⟨i, by
        have hmem : i ∈ alphaSet y w ∪ betaSet y w ∪ gammaSet y w := by
          rw [alphaSet_union_betaSet_union_gammaSet_eq_univ hy hw hdot]; exact Finset.mem_univ i
        rcases Finset.mem_union.mp hmem with hαβ | hγ
        · rcases Finset.mem_union.mp hαβ with hα | hβ <;>
            [exact absurd hα hiα; exact absurd hβ hiβ]
        · exact hγ⟩)
  left_inv x := by
    classical
    rcases x with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)
    · simp [hi]
    · have hna : i ∉ alphaSet y w :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_alphaSet_betaSet y w) h hi
      simp [hna, hi]
    · have hna : i ∉ alphaSet y w :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_alphaSet_gammaSet y w) h hi
      have hnb : i ∉ betaSet y w :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_betaSet_gammaSet y w) h hi
      simp [hna, hnb]
  right_inv i := by classical dsimp only; split_ifs <;> rfl

@[simp] theorem alphaBetaGammaEquiv_apply_inl {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) (a : alphaSet y w) :
    alphaBetaGammaEquiv hy hw hdot (Sum.inl a) = a.1 := rfl
@[simp] theorem alphaBetaGammaEquiv_apply_inr_inl {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) (b : betaSet y w) :
    alphaBetaGammaEquiv hy hw hdot (Sum.inr (Sum.inl b)) = b.1 := rfl
@[simp] theorem alphaBetaGammaEquiv_apply_inr_inr {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) (g : gammaSet y w) :
    alphaBetaGammaEquiv hy hw hdot (Sum.inr (Sum.inr g)) = g.1 := rfl

namespace MPECProgram

variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- Row equivalence `((α ⊕ β ⊕ γ) ⊕ Fin l) ≃ Fin (m + l)` aligning the `LH*` partition with
`MPECProgram.eqMap`. -/
noncomputable def lhStarRowEquiv {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) :
    ((alphaSet y w ⊕ betaSet y w ⊕ gammaSet y w) ⊕ Fin l) ≃ Fin (m + l) :=
  ((alphaBetaGammaEquiv hy hw hdot).sumCongr (Equiv.refl (Fin l))).trans finSumFinEquiv

/-- Partitioned `y`-Jacobian block `∇_y F` indexed by `α ⊕ β ⊕ γ`. -/
noncomputable def lhStarAy (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0) :
    Matrix ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕ Fin l)
      (alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ℝ :=
  (P.eqJacY u).submatrix (lhStarRowEquiv hy hw hdot) (alphaBetaGammaEquiv hy hw hdot)

/-- Partitioned `w`-Jacobian block `∇_w F` indexed by `α ⊕ β ⊕ γ`. -/
noncomputable def lhStarAw (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0) :
    Matrix ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕ Fin l)
      (alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ℝ :=
  (P.eqJacW u).submatrix (lhStarRowEquiv hy hw hdot) (alphaBetaGammaEquiv hy hw hdot)

/-- Partitioned `z`-Jacobian block `∇_z F` aligned with `lhStarRowEquiv`. -/
noncomputable def lhStarC (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0) :
    Matrix ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕ Fin l)
      (Fin l) ℝ :=
  (P.eqJacZ u).submatrix (lhStarRowEquiv hy hw hdot) (Equiv.refl (Fin l))

/-- Three-way `List.TFAE` specialization of the Kuhn–Löwen / `LH*` equivalence to `MPECProgram`:
`HasWProperty` of `(lhStarW0, lhStarW1)` is equivalent to global bi-Lipschitz homeomorphism and to
injectivity of `Complementarity.lhStarMap` on `(P.lhStarAy, P.lhStarAw, P.lhStarC)`. -/
theorem lhStar_tfae (u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0) :
    let Ay := P.lhStarAy u hy hw hdot
    let Aw := P.lhStarAw u hy hw hdot
    let C := P.lhStarC u hy hw hdot
    List.TFAE
      [ Matrix.HasWProperty (Complementarity.lhStarW0 Ay Aw C) (Complementarity.lhStarW1 Ay Aw C),
        ∃ e : ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1 → ℝ) ×
              (alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1 → ℝ) ×
              (Fin l → ℝ)) ≃ₜ
            (((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕ Fin l →
                ℝ) ×
              (alphaSet u.2.1 u.2.2.1 → ℝ) × (betaSet u.2.1 u.2.2.1 → ℝ) ×
              (gammaSet u.2.1 u.2.2.1 → ℝ)),
          ⇑e = Complementarity.lhStarMap Ay Aw C ∧
            (∃ L₂ : NNReal, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
            (∃ L₁ : NNReal, 0 < L₁ ∧ LipschitzWith L₁ e.symm),
        Function.Injective (Complementarity.lhStarMap Ay Aw C) ] := by
  classical
  exact Complementarity.lhStarMap_tfae_hasWProperty
    (P.lhStarAy u hy hw hdot) (P.lhStarAw u hy hw hdot) (P.lhStarC u hy hw hdot)

/-- Under strict complementarity, nonsingularity of `Complementarity.lhStarW0` on
`(P.lhStarAy, P.lhStarAw, P.lhStarC)` is equivalent to injectivity of `(P.mStarMat u).mulVec`. -/
theorem isUnit_det_lhStarW0_iff_mStarMat_injective
    {u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0)
    (hsc : IsStrictlyComplementary u.2.1 u.2.2.1) :
    IsUnit (Complementarity.lhStarW0 (P.lhStarAy u hy hw hdot) (P.lhStarAw u hy hw hdot)
        (P.lhStarC u hy hw hdot)).det ↔
      Function.Injective (P.mStarMat u).mulVec := by
  classical
  let Ay := P.lhStarAy u hy hw hdot
  let Aw := P.lhStarAw u hy hw hdot
  let C := P.lhStarC u hy hw hdot
  let W₀ := Complementarity.lhStarW0 Ay Aw C
  let eIdx := alphaBetaGammaEquiv hy hw hdot
  let eRow := lhStarRowEquiv (l := l) hy hw hdot
  have hbeta_empty : betaSet u.2.1 u.2.2.1 = ∅ :=
    (isStrictlyComplementary_iff_betaSet_eq_empty hy hw).mp hsc
  have hbeta_isEmpty : IsEmpty (betaSet u.2.1 u.2.2.1) :=
    ⟨fun b ↦ by rw [hbeta_empty] at b; exact Finset.notMem_empty b.1 b.2⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hinj_iff : ∀ {M : Matrix (Fin (m + l) ⊕ Fin m) (Fin m ⊕ Fin m ⊕ Fin l) ℝ},
      Function.Injective M.mulVec ↔ ∀ v, M *ᵥ v = 0 → v = 0 := fun {M} ↦
    ⟨fun h v hv ↦ h (by rw [hv, mulVec_zero]),
      fun h v₁ v₂ hv ↦ sub_eq_zero.mp (h (v₁ - v₂) (by rw [mulVec_sub, hv, sub_self]))⟩
  have hinj_sq : Function.Injective W₀.mulVec ↔ ∀ p, W₀ *ᵥ p = 0 → p = 0 :=
    ⟨fun h p hp ↦ h (by rw [hp, mulVec_zero]),
      fun h p₁ p₂ hp ↦ sub_eq_zero.mp (h (p₁ - p₂) (by rw [mulVec_sub, hp, sub_self]))⟩
  rw [hinj_sq, hinj_iff]
  constructor
  · intro hW0 v hv
    have hcomp : ∀ i : Fin m, u.2.2.1 i * v (Sum.inl i) + u.2.1 i * v (Sum.inr (Sum.inl i)) = 0 :=
      fun i ↦ by
      simpa [mStarMat_def, Complementarity.interiorBlock_mulVec, Function.comp_def] using
        congrFun hv (Sum.inr i)
    have halpha : ∀ a : alphaSet u.2.1 u.2.2.1, v (Sum.inr (Sum.inl a.1)) = 0 := fun a ↦ by
      have ha := mem_alphaSet_iff.mp a.2; have hc := hcomp a.1; rw [ha.2, zero_mul, zero_add] at hc
      exact (mul_eq_zero.mp hc).resolve_left ha.1.ne'
    have hgamma : ∀ g : gammaSet u.2.1 u.2.2.1, v (Sum.inl g.1) = 0 := fun g ↦ by
      have hg := mem_gammaSet_iff.mp g.2; have hc := hcomp g.1; rw [hg.1, zero_mul, add_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hg.2.ne'
    let p : ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕
        Fin l) → ℝ :=
      Sum.elim (Sum.elim (fun a ↦ v (Sum.inl a.1))
        (Sum.elim (fun b ↦ IsEmpty.elim hbeta_isEmpty b)
          (fun g ↦ v (Sum.inr (Sum.inl g.1))))) (fun r ↦ v (Sum.inr (Sum.inr r)))
    have hWp : W₀ *ᵥ p = 0 := by
      ext row'; simp only [Pi.zero_apply]
      have htop : (P.eqJacY u *ᵥ (fun i ↦ v (Sum.inl i)) +
          P.eqJacW u *ᵥ (fun i ↦ v (Sum.inr (Sum.inl i))) +
          P.eqJacZ u *ᵥ (fun r ↦ v (Sum.inr (Sum.inr r)))) (eRow row') = 0 := by
        simpa [mStarMat_def, Complementarity.interiorBlock_mulVec, Function.comp_def] using
          congrFun hv (Sum.inl (eRow row'))
      rw [← htop]
      simp only [W₀, mulVec, dotProduct, Fintype.sum_sum_type, Complementarity.lhStarW0_apply,
        Sum.elim_inl, Sum.elim_inr, Ay, Aw, C, lhStarAy, lhStarAw, lhStarC, submatrix_apply,
        Equiv.refl_apply, Pi.add_apply, alphaBetaGammaEquiv_apply_inl,
        alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr]
      have hY : (∑ i : Fin m, P.eqJacY u (eRow row') i * v (Sum.inl i)) =
          ∑ a : alphaSet u.2.1 u.2.2.1, P.eqJacY u (eRow row') a.1 * v (Sum.inl a.1) := by
        rw [← Equiv.sum_comp eIdx (fun i ↦ P.eqJacY u (eRow row') i * v (Sum.inl i))]
        simp only [Fintype.sum_sum_type, eIdx, alphaBetaGammaEquiv_apply_inl,
          alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr]
        have hβ0 : (∑ b : betaSet u.2.1 u.2.2.1,
            P.eqJacY u (eRow row') b.1 * v (Sum.inl b.1)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
        have hγ0 : (∑ g : gammaSet u.2.1 u.2.2.1,
            P.eqJacY u (eRow row') g.1 * v (Sum.inl g.1)) = 0 :=
          Finset.sum_eq_zero fun g _ ↦ by rw [hgamma g, mul_zero]
        rw [hβ0, hγ0, add_zero, add_zero]
      have hW : (∑ i : Fin m, P.eqJacW u (eRow row') i * v (Sum.inr (Sum.inl i))) =
          ∑ g : gammaSet u.2.1 u.2.2.1,
            P.eqJacW u (eRow row') g.1 * v (Sum.inr (Sum.inl g.1)) := by
        rw [← Equiv.sum_comp eIdx (fun i ↦ P.eqJacW u (eRow row') i * v (Sum.inr (Sum.inl i)))]
        simp only [Fintype.sum_sum_type, eIdx, alphaBetaGammaEquiv_apply_inl,
          alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr]
        have hα0 : (∑ a : alphaSet u.2.1 u.2.2.1,
            P.eqJacW u (eRow row') a.1 * v (Sum.inr (Sum.inl a.1))) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by rw [halpha a, mul_zero]
        have hβ0 : (∑ b : betaSet u.2.1 u.2.2.1,
            P.eqJacW u (eRow row') b.1 * v (Sum.inr (Sum.inl b.1))) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
        rw [hα0, hβ0, zero_add, zero_add]
      have hβp : (∑ b : betaSet u.2.1 u.2.2.1,
          P.eqJacY u (eRow row') b.1 * p (Sum.inl (Sum.inr (Sum.inl b)))) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
      dsimp only [eRow, p] at htop hY hW hβp ⊢
      simp only [Sum.elim_inl, Sum.elim_inr] at hβp ⊢
      linarith [hY, hW, hβp]
    have hp0 := hW0 p hWp
    ext k; rcases k with i | (i | r)
    · cases hq : eIdx.symm i with
      | inl a =>
        have hi : i = a.1 := by
          simpa only [eIdx, hq, alphaBetaGammaEquiv_apply_inl] using (eIdx.apply_symm_apply i).symm
        rw [hi]; exact congrFun hp0 (Sum.inl (Sum.inl a))
      | inr bg =>
        rcases bg with b | g
        · exact IsEmpty.elim hbeta_isEmpty b
        · have hi : i = g.1 := by
            simpa only [eIdx, hq, alphaBetaGammaEquiv_apply_inr_inr] using
              (eIdx.apply_symm_apply i).symm
          rw [hi]; exact hgamma g
    · cases hq : eIdx.symm i with
      | inl a =>
        have hi : i = a.1 := by
          simpa only [eIdx, hq, alphaBetaGammaEquiv_apply_inl] using (eIdx.apply_symm_apply i).symm
        rw [hi]; exact halpha a
      | inr bg =>
        rcases bg with b | g
        · exact IsEmpty.elim hbeta_isEmpty b
        · have hi : i = g.1 := by
            simpa only [eIdx, hq, alphaBetaGammaEquiv_apply_inr_inr] using
              (eIdx.apply_symm_apply i).symm
          rw [hi]; exact congrFun hp0 (Sum.inl (Sum.inr (Sum.inr g)))
    · exact congrFun hp0 (Sum.inr r)
  · intro hM p hp
    let dy : Fin m → ℝ := fun i ↦
      if hiα : i ∈ alphaSet u.2.1 u.2.2.1 then p (Sum.inl (Sum.inl ⟨i, hiα⟩)) else 0
    let dw : Fin m → ℝ := fun i ↦
      if hiγ : i ∈ gammaSet u.2.1 u.2.2.1 then p (Sum.inl (Sum.inr (Sum.inr ⟨i, hiγ⟩))) else 0
    let dz : Fin l → ℝ := fun r ↦ p (Sum.inr r)
    have hMv : P.mStarMat u *ᵥ Sum.elim dy (Sum.elim dw dz) = 0 := by
      rw [mStarMat_def, Complementarity.interiorBlock_mulVec]
      ext (row | i)
      · have hW0_row := congrFun hp (eRow.symm row)
        simp only [W₀, mulVec, dotProduct, Fintype.sum_sum_type, Complementarity.lhStarW0_apply,
          Sum.elim_inl, Sum.elim_inr, Ay, Aw, C, lhStarAy, lhStarAw, lhStarC, submatrix_apply,
          Equiv.refl_apply, Pi.zero_apply, alphaBetaGammaEquiv_apply_inl,
          alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr] at hW0_row
        have hY : (∑ i : Fin m, P.eqJacY u row i * dy i) =
            ∑ a : alphaSet u.2.1 u.2.2.1, P.eqJacY u row a.1 * p (Sum.inl (Sum.inl a)) := by
          rw [← Equiv.sum_comp eIdx (fun i ↦ P.eqJacY u row i * dy i)]
          simp only [Fintype.sum_sum_type, eIdx, alphaBetaGammaEquiv_apply_inl,
            alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr]
          have hα : (∑ a : alphaSet u.2.1 u.2.2.1, P.eqJacY u row a.1 * dy a.1) =
              ∑ a : alphaSet u.2.1 u.2.2.1, P.eqJacY u row a.1 * p (Sum.inl (Sum.inl a)) :=
            Finset.sum_congr rfl fun a _ ↦ by
              have ha := a.2; dsimp only [dy]; split_ifs; rfl
          have hβ : (∑ b : betaSet u.2.1 u.2.2.1, P.eqJacY u row b.1 * dy b.1) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
          have hγ : (∑ g : gammaSet u.2.1 u.2.2.1, P.eqJacY u row g.1 * dy g.1) = 0 :=
            Finset.sum_eq_zero fun g _ ↦ by
              have hng := Finset.disjoint_left.mp (disjoint_alphaSet_gammaSet u.2.1 u.2.2.1)
              dsimp only [dy]; rw [dite_eq_right_iff.mpr fun h ↦ absurd g.2 (hng h), mul_zero]
          rw [hα, hβ, hγ, add_zero, add_zero]
        have hW : (∑ i : Fin m, P.eqJacW u row i * dw i) =
            ∑ g : gammaSet u.2.1 u.2.2.1,
              P.eqJacW u row g.1 * p (Sum.inl (Sum.inr (Sum.inr g))) := by
          rw [← Equiv.sum_comp eIdx (fun i ↦ P.eqJacW u row i * dw i)]
          simp only [Fintype.sum_sum_type, eIdx, alphaBetaGammaEquiv_apply_inl,
            alphaBetaGammaEquiv_apply_inr_inl, alphaBetaGammaEquiv_apply_inr_inr]
          have hα : (∑ a : alphaSet u.2.1 u.2.2.1, P.eqJacW u row a.1 * dw a.1) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              have hna := Finset.disjoint_left.mp (disjoint_alphaSet_gammaSet u.2.1 u.2.2.1)
              dsimp only [dw]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h (hna a.2), mul_zero]
          have hβ : (∑ b : betaSet u.2.1 u.2.2.1, P.eqJacW u row b.1 * dw b.1) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
          have hγ : (∑ g : gammaSet u.2.1 u.2.2.1, P.eqJacW u row g.1 * dw g.1) =
              ∑ g : gammaSet u.2.1 u.2.2.1,
                P.eqJacW u row g.1 * p (Sum.inl (Sum.inr (Sum.inr g))) :=
            Finset.sum_congr rfl fun g _ ↦ by
              have hg := g.2; dsimp only [dw]; split_ifs; rfl
          rw [hα, hβ, hγ, zero_add, zero_add]
        have hβp : (∑ b : betaSet u.2.1 u.2.2.1,
            P.eqJacY u row b.1 * p (Sum.inl (Sum.inr (Sum.inl b)))) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ IsEmpty.elim hbeta_isEmpty b
        simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Pi.add_apply, Pi.zero_apply,
          mulVec, dotProduct]
        dsimp only [eRow, dz] at hW0_row ⊢
        rw [Equiv.apply_symm_apply] at hW0_row
        linarith [hW0_row, hY, hW, hβp]
      · simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl, Pi.zero_apply]
        have hmem : i ∈ alphaSet u.2.1 u.2.2.1 ∪ gammaSet u.2.1 u.2.2.1 := by
          rw [(isStrictlyComplementary_iff_alphaSet_union_gammaSet_eq_univ hy hw hdot).mp hsc]
          exact Finset.mem_univ i
        rcases Finset.mem_union.mp hmem with hiα | hiγ
        · have hng : i ∉ gammaSet u.2.1 u.2.2.1 := fun h ↦
            Finset.disjoint_left.mp (disjoint_alphaSet_gammaSet u.2.1 u.2.2.1) hiα h
          dsimp only [dw]
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h hng]; simp [(mem_alphaSet_iff.mp hiα).2]
        · have hna : i ∉ alphaSet u.2.1 u.2.2.1 := fun h ↦
            Finset.disjoint_left.mp (disjoint_alphaSet_gammaSet u.2.1 u.2.2.1) h hiγ
          dsimp only [dy]
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h hna]; simp [(mem_gammaSet_iff.mp hiγ).1]
    have hv0 := hM (Sum.elim dy (Sum.elim dw dz)) hMv
    ext j; rcases j with (a | (b | g)) | r
    · have h0 := congrFun hv0 (Sum.inl a.1)
      have ha := a.2; dsimp only [Sum.elim_inl, Pi.zero_apply, dy] at h0; split_ifs at h0; exact h0
    · exact IsEmpty.elim hbeta_isEmpty b
    · have h0 := congrFun hv0 (Sum.inr (Sum.inl g.1))
      have hg := g.2; dsimp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, dw] at h0
      split_ifs at h0; exact h0
    · exact congrFun hv0 (Sum.inr (Sum.inr r))

/-- Under strict complementarity and nonsingularity of `P.mStarMat u`, the `LH*` operator is a
global bi-Lipschitz homeomorphism. -/
theorem lhStar_bijective_homeomorph_of_strictComp
    {u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (hy : ∀ i, 0 ≤ u.2.1 i) (hw : ∀ i, 0 ≤ u.2.2.1 i) (hdot : u.2.1 ⬝ᵥ u.2.2.1 = 0)
    (hsc : IsStrictlyComplementary u.2.1 u.2.2.1)
    (hM : Function.Injective (P.mStarMat u).mulVec) :
    let Ay := P.lhStarAy u hy hw hdot
    let Aw := P.lhStarAw u hy hw hdot
    let C := P.lhStarC u hy hw hdot
    ∃ e : ((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1 → ℝ) ×
            (alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1 → ℝ) ×
            (Fin l → ℝ)) ≃ₜ
          (((alphaSet u.2.1 u.2.2.1 ⊕ betaSet u.2.1 u.2.2.1 ⊕ gammaSet u.2.1 u.2.2.1) ⊕ Fin l →
              ℝ) ×
            (alphaSet u.2.1 u.2.2.1 → ℝ) × (betaSet u.2.1 u.2.2.1 → ℝ) ×
            (gammaSet u.2.1 u.2.2.1 → ℝ)),
        ⇑e = Complementarity.lhStarMap Ay Aw C ∧
          (∃ L₂ : NNReal, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
          (∃ L₁ : NNReal, 0 < L₁ ∧ LipschitzWith L₁ e.symm) := by
  classical
  have hbeta_empty : betaSet u.2.1 u.2.2.1 = ∅ :=
    (isStrictlyComplementary_iff_betaSet_eq_empty hy hw).mp hsc
  have hbeta_isEmpty : IsEmpty (betaSet u.2.1 u.2.2.1) :=
    ⟨fun b ↦ by rw [hbeta_empty] at b; exact Finset.notMem_empty b.1 b.2⟩
  have hunit := (P.isUnit_det_lhStarW0_iff_mStarMat_injective hy hw hdot hsc).mpr hM
  have hW := (Complementarity.lhStarMap_strictComp_hasWProperty_iff
    (P.lhStarAy u hy hw hdot) (P.lhStarAw u hy hw hdot) (P.lhStarC u hy hw hdot)).mpr hunit
  exact (P.lhStar_tfae u hy hw hdot).out 1 2 |>.mp hW

end MPECProgram

end LHStarSpecialization

/-! ### 5. Computational Problem 1 and Theorem 2.2 Witnesses -/

section Witnesses

/-- Computational Problem 1 (`compProblem1Program`) application:
1. At the degenerate point `u₀ = (![1], ![0], ![0], Fin.elim0)`, `HasWProperty` holds for
   `(lhStarW0, lhStarW1)` and `lhStarMap` is a global bi-Lipschitz homeomorphism.
2. At the feasible strictly complementary point `u₂ = (![1], ![0], ![1], Fin.elim0)`, `mStarMat` is
   injective, `HasWProperty` holds, and `¬ compProblem1Program.IsStationary u₂`. -/
theorem compProblem1_lhStar_and_nonstationary_witness :
    let u₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) :=
      (![1], ![0], ![0], Fin.elim0)
    let hy₀ : ∀ i, 0 ≤ u₀.2.1 i := fun i ↦ by fin_cases i; norm_num [u₀]
    let hw₀ : ∀ i, 0 ≤ u₀.2.2.1 i := fun i ↦ by fin_cases i; norm_num [u₀]
    let hdot₀ : u₀.2.1 ⬝ᵥ u₀.2.2.1 = 0 := by simp [u₀, dotProduct]
    let u₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) :=
      (![1], ![0], ![1], Fin.elim0)
    let hy₂ : ∀ i, 0 ≤ u₂.2.1 i := fun i ↦ by fin_cases i; norm_num [u₂]
    let hw₂ : ∀ i, 0 ≤ u₂.2.2.1 i := fun i ↦ by fin_cases i; norm_num [u₂]
    let hdot₂ : u₂.2.1 ⬝ᵥ u₂.2.2.1 = 0 := by simp [u₂, dotProduct]
    Matrix.HasWProperty
        (Complementarity.lhStarW0 (compProblem1Program.lhStarAy u₀ hy₀ hw₀ hdot₀)
          (compProblem1Program.lhStarAw u₀ hy₀ hw₀ hdot₀)
          (compProblem1Program.lhStarC u₀ hy₀ hw₀ hdot₀))
        (Complementarity.lhStarW1 (compProblem1Program.lhStarAy u₀ hy₀ hw₀ hdot₀)
          (compProblem1Program.lhStarAw u₀ hy₀ hw₀ hdot₀)
          (compProblem1Program.lhStarC u₀ hy₀ hw₀ hdot₀)) ∧
      Function.Injective (compProblem1Program.mStarMat u₂).mulVec ∧
      Matrix.HasWProperty
        (Complementarity.lhStarW0 (compProblem1Program.lhStarAy u₂ hy₂ hw₂ hdot₂)
          (compProblem1Program.lhStarAw u₂ hy₂ hw₂ hdot₂)
          (compProblem1Program.lhStarC u₂ hy₂ hw₂ hdot₂))
        (Complementarity.lhStarW1 (compProblem1Program.lhStarAy u₂ hy₂ hw₂ hdot₂)
          (compProblem1Program.lhStarAw u₂ hy₂ hw₂ hdot₂)
          (compProblem1Program.lhStarC u₂ hy₂ hw₂ hdot₂)) ∧
      ¬ compProblem1Program.IsStationary u₂ := by
  intro u₀ hy₀ hw₀ hdot₀ u₂ hy₂ hw₂ hdot₂
  let E₁ := (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)
  let px : E₁ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _)
  let py : E₁ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _))
  let pw : E₁ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _)))
  let FCLM : E₁ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ : Fin 1 ↦ px + py - pw
  have hF_all : ∀ u : E₁,
      HasStrictFDerivAt (fun v : E₁ ↦ compProblem1Program.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2)
        FCLM u := fun u ↦ by
    have hfun : (fun v : E₁ ↦ compProblem1Program.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) = FCLM := by
      ext v i; fin_cases i; rfl
    rw [hfun]; exact FCLM.hasStrictFDerivAt
  have hJacY : ∀ u : E₁, compProblem1Program.eqJacY u = Matrix.of ![![(1 : ℝ)]] := fun u ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [MPECProgram.eqJacY_apply, (hF_all u).hasFDerivAt.fderiv]; simp [FCLM, px, py, pw]
  have hJacW : ∀ u : E₁, compProblem1Program.eqJacW u = Matrix.of ![![(-1 : ℝ)]] := fun u ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [MPECProgram.eqJacW_apply, (hF_all u).hasFDerivAt.fderiv]; simp [FCLM, px, py, pw]
  have hW₀ : Matrix.HasWProperty
      (Complementarity.lhStarW0 (compProblem1Program.lhStarAy u₀ hy₀ hw₀ hdot₀)
        (compProblem1Program.lhStarAw u₀ hy₀ hw₀ hdot₀)
        (compProblem1Program.lhStarC u₀ hy₀ hw₀ hdot₀))
      (Complementarity.lhStarW1 (compProblem1Program.lhStarAy u₀ hy₀ hw₀ hdot₀)
        (compProblem1Program.lhStarAw u₀ hy₀ hw₀ hdot₀)
        (compProblem1Program.lhStarC u₀ hy₀ hw₀ hdot₀)) := by
    have hα : IsEmpty (alphaSet u₀.2.1 u₀.2.2.1) := ⟨fun a ↦ by
      have ha := (mem_alphaSet_iff.mp a.2).1
      rw [Subsingleton.elim a.1 0] at ha; norm_num [u₀] at ha⟩
    have hγ : IsEmpty (gammaSet u₀.2.1 u₀.2.2.1) := ⟨fun g ↦ by
      have hg := (mem_gammaSet_iff.mp g.2).2
      rw [Subsingleton.elim g.1 0] at hg; norm_num [u₀] at hg⟩
    rw [Complementarity.lhStarMap_pureDegenerate_hasWProperty_iff, Matrix.hasWProperty_iff]
    left; intro s
    let b0 : betaSet u₀.2.1 u₀.2.2.1 := ⟨0, by simp [u₀]⟩
    let eβ : Fin 1 ≃ betaSet u₀.2.1 u₀.2.2.1 :=
      { toFun := fun _ ↦ b0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [← Matrix.det_submatrix_equiv_self eβ, Matrix.det_fin_one]
    have hsub0 : ∀ r c, (compProblem1Program.lhStarAy u₀ hy₀ hw₀ hdot₀)
        (Sum.inl (Sum.inr (Sum.inl r))) (Sum.inr (Sum.inl c)) = 1 :=
      fun r c ↦ by simp [MPECProgram.lhStarAy, hJacY]
    have hsub1 : ∀ r c, -(compProblem1Program.lhStarAw u₀ hy₀ hw₀ hdot₀)
        (Sum.inl (Sum.inr (Sum.inl r))) (Sum.inr (Sum.inl c)) = 1 :=
      fun r c ↦ by simp [MPECProgram.lhStarAw, hJacW]
    change 0 < _
    by_cases hmem : b0 ∈ s
    · simp only [Matrix.submatrix_apply, Matrix.columnRep_apply, eβ, Equiv.coe_fn_mk, hmem,
        ↓reduceIte, hsub0]; norm_num
    · simp only [Matrix.submatrix_apply, Matrix.columnRep_apply, eβ, Equiv.coe_fn_mk, hmem,
        ↓reduceIte, Matrix.neg_apply, hsub1]; norm_num
  have hM₂ : Function.Injective (compProblem1Program.mStarMat u₂).mulVec := by
    intro v₁ v₂ hv
    have hker : compProblem1Program.mStarMat u₂ *ᵥ (v₁ - v₂) = 0 := by
      rw [mulVec_sub, hv, sub_self]
    have hbot := congrFun hker (Sum.inr 0); have htop := congrFun hker (Sum.inl 0)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, MPECProgram.mStarMat_apply_inl,
      MPECProgram.mStarMat_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, hJacY, hJacW, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.diagonal_apply_eq, Pi.sub_apply] at htop hbot
    norm_num [u₂] at htop hbot
    have hdy : v₁ (Sum.inl 0) - v₂ (Sum.inl 0) = 0 := by linarith
    have hdw : v₁ (Sum.inr (Sum.inl 0)) - v₂ (Sum.inr (Sum.inl 0)) = 0 := by linarith
    refine sub_eq_zero.mp (by
      ext k; rcases k with i | (i | r)
      · fin_cases i; exact hdy
      · fin_cases i; exact hdw
      · exact Fin.elim0 r)
  have hfeas₂ := compProblem1Program_witness.2.2.2.2.2.2.2.1
  have hsc₂ := compProblem1Program_witness.2.2.2.2.2.2.2.2
  have hW₂ : Matrix.HasWProperty
      (Complementarity.lhStarW0 (compProblem1Program.lhStarAy u₂ hy₂ hw₂ hdot₂)
        (compProblem1Program.lhStarAw u₂ hy₂ hw₂ hdot₂)
        (compProblem1Program.lhStarC u₂ hy₂ hw₂ hdot₂))
      (Complementarity.lhStarW1 (compProblem1Program.lhStarAy u₂ hy₂ hw₂ hdot₂)
        (compProblem1Program.lhStarAw u₂ hy₂ hw₂ hdot₂)
        (compProblem1Program.lhStarC u₂ hy₂ hw₂ hdot₂)) := by
    have hβ : IsEmpty (betaSet u₂.2.1 u₂.2.2.1) := ⟨fun b ↦ by
      have hb := (mem_betaSet_iff.mp b.2).2
      rw [Subsingleton.elim b.1 0] at hb; norm_num [u₂] at hb⟩
    rw [Complementarity.lhStarMap_strictComp_hasWProperty_iff]
    exact (compProblem1Program.isUnit_det_lhStarW0_iff_mStarMat_injective hy₂ hw₂ hdot₂ hsc₂).mpr
      hM₂
  have hfd_obj : HasFDerivAt
      (fun u : E₁ ↦ compProblem1Program.obj u.1 u.2.1 u.2.2.1 u.2.2.2)
      ((2 * px u₂) • px + (2 * py u₂) • py + (2 * pw u₂) • pw) u₂ := by
    change HasFDerivAt (fun u : E₁ ↦ (px u) ^ 2 + (py u) ^ 2 + (pw u) ^ 2) _ u₂
    simpa [pow_one, mul_comm] using
      ((px.hasFDerivAt.pow 2).fun_add (py.hasFDerivAt.pow 2)).fun_add (pw.hasFDerivAt.pow 2)
  have hF1_eval : ∀ v : E₁, FCLM v = ![v.1 0 + v.2.1 0 - v.2.2.1 0] := fun v ↦ by
    ext i; fin_cases i; rfl
  have hfd_eval : ∀ v : E₁,
      ((2 * px u₂) • px + (2 * py u₂) • py + (2 * pw u₂) • pw) v =
        2 * v.1 0 + 2 * v.2.2.1 0 := fun v ↦ by
    change (2 * u₂.1 0) * v.1 0 + (2 * u₂.2.1 0) * v.2.1 0 + (2 * u₂.2.2.1 0) * v.2.2.1 0 = _
    simp only [u₂, Matrix.cons_val_zero]; ring
  have hnotstat : ¬ compProblem1Program.IsStationary u₂ := by
    intro hstat
    have hF₂ : HasStrictFDerivAt
        (fun u : E₁ ↦ compProblem1Program.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
        (fderiv ℝ (fun u : E₁ ↦ compProblem1Program.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) u₂)
        u₂ := by
      rw [(hF_all u₂).hasFDerivAt.fderiv]; exact hF_all u₂
    obtain ⟨zeta, pi, xi, hX, _, hW, _, _, _⟩ :=
      (compProblem1Program.isStationary_iff_exists_kktMultipliers hfeas₂ hsc₂ hM₂
        hfd_obj.differentiableAt hF₂).mp hstat
    have hX0 := congrFun hX 0; have hW0' := congrFun hW 0
    rw [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, MPECProgram.objGradX_apply, hfd_obj.fderiv]
      at hX0
    rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, MPECProgram.objGradW_apply, hfd_obj.fderiv]
      at hW0'
    simp only [mulVec, dotProduct, transpose_apply, MPECProgram.eqJacX_apply,
      MPECProgram.eqJacW_apply, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
      Matrix.diagonal_apply_eq] at hX0 hW0'
    rw [(hF_all u₂).hasFDerivAt.fderiv] at hX0 hW0'
    simp only [hF1_eval, hfd_eval, u₂, Pi.single_apply, Matrix.cons_val_zero] at hX0 hW0'
    norm_num at hX0 hW0'; linarith
  exact ⟨hW₀, hM₂, hW₂, hnotstat⟩

/-- Stationary KKT witness of Theorem 2.2 (`n = 1`, `m = 2`, `l = 0`, `k = 1`) with an active
upper-level constraint `-x₀ ≤ -1`, `0 ∈ alphaSet`, `1 ∈ gammaSet`, nonsingular `M^*`, and
nonzero multipliers `ζ = ![4]`, `π = ![1, 1]`, `ξ = ![-2, 3]`. -/
def mpecStationaryWitnessProgram : MPECProgram 1 2 0 1 where
  obj x y w _ := 2 * x 0 + y 0 + 3 * y 1 - 2 * w 0 + w 1
  eqMap x y w _ := ![y 0 - x 0, w 1 - x 0]
  upperMat := Matrix.of ![![(-1 : ℝ)]]
  upperRhs := ![-1]

/-- Feasible nonstationary witness of Theorem 2.2 on the same constraints with
`obj = -3 x₀ + y₀ + w₁`. -/
def mpecNonstationaryWitnessProgram : MPECProgram 1 2 0 1 where
  obj x y w _ := -3 * x 0 + y 0 + w 1
  eqMap x y w _ := ![y 0 - x 0, w 1 - x 0]
  upperMat := Matrix.of ![![(-1 : ℝ)]]
  upperRhs := ![-1]

/-- Verification of both the positive stationary KKT witness and the negative feasible nonstationary
witness for Theorem 2.2 (`isStationary_iff_exists_kktMultipliers`) with active `upperSet`
constraint and both `alphaSet` and `gammaSet` indices nonempty. -/
theorem mpecStationary_and_nonstationary_witnesses :
    let uStar : (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 0 → ℝ) :=
      (![1], ![1, 0], ![0, 1], Fin.elim0)
    (mpecStationaryWitnessProgram.upperMat *ᵥ uStar.1) 0 =
        mpecStationaryWitnessProgram.upperRhs 0 ∧
      (0 : Fin 2) ∈ alphaSet uStar.2.1 uStar.2.2.1 ∧
      (1 : Fin 2) ∈ gammaSet uStar.2.1 uStar.2.2.1 ∧
      IsStrictlyComplementary uStar.2.1 uStar.2.2.1 ∧
      Function.Injective (mpecStationaryWitnessProgram.mStarMat uStar).mulVec ∧
      mpecStationaryWitnessProgram.IsStationary uStar ∧
      mpecNonstationaryWitnessProgram.IsFeasible uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 ∧
      ¬ mpecNonstationaryWitnessProgram.IsStationary uStar := by
  intro uStar
  let E₂ := (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 0 → ℝ)
  let px : E₂ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _)
  let py (i : Fin 2) : E₂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _))
  let pw (i : Fin 2) : E₂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _)))
  let FCLM : E₂ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then py 0 - px else pw 1 - px
  have hF_eval : ∀ v : E₂, FCLM v = ![v.2.1 0 - v.1 0, v.2.2.1 1 - v.1 0] := fun v ↦ by
    ext i; fin_cases i <;> rfl
  have hF_stat : HasStrictFDerivAt
      (fun u : E₂ ↦ mpecStationaryWitnessProgram.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
      FCLM uStar := by
    rw [show (fun u : E₂ ↦ mpecStationaryWitnessProgram.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) = FCLM
      from funext fun u ↦ by ext i; fin_cases i <;> rfl]; exact FCLM.hasStrictFDerivAt
  have hF_nonstat : HasStrictFDerivAt
      (fun u : E₂ ↦ mpecNonstationaryWitnessProgram.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2)
      FCLM uStar := by
    rw [show (fun u : E₂ ↦ mpecNonstationaryWitnessProgram.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) = FCLM
      from funext fun u ↦ by ext i; fin_cases i <;> rfl]; exact FCLM.hasStrictFDerivAt
  let f1CLM : E₂ →L[ℝ] ℝ := (2 : ℝ) • px + py 0 + (3 : ℝ) • py 1 - (2 : ℝ) • pw 0 + pw 1
  let f2CLM : E₂ →L[ℝ] ℝ := (-3 : ℝ) • px + py 0 + pw 1
  have hf1_eval : ∀ v : E₂,
      f1CLM v = 2 * v.1 0 + v.2.1 0 + 3 * v.2.1 1 - 2 * v.2.2.1 0 + v.2.2.1 1 := fun _ ↦ rfl
  have hf2_eval : ∀ v : E₂, f2CLM v = -3 * v.1 0 + v.2.1 0 + v.2.2.1 1 := fun _ ↦ rfl
  have hf1 : HasFDerivAt (fun u : E₂ ↦ mpecStationaryWitnessProgram.obj u.1 u.2.1 u.2.2.1 u.2.2.2)
      f1CLM uStar := by
    rw [show (fun u : E₂ ↦ mpecStationaryWitnessProgram.obj u.1 u.2.1 u.2.2.1 u.2.2.2) = f1CLM
      from rfl]; exact f1CLM.hasFDerivAt
  have hf2 : HasFDerivAt
      (fun u : E₂ ↦ mpecNonstationaryWitnessProgram.obj u.1 u.2.1 u.2.2.1 u.2.2.2)
      f2CLM uStar := by
    rw [show (fun u : E₂ ↦ mpecNonstationaryWitnessProgram.obj u.1 u.2.1 u.2.2.1 u.2.2.2) = f2CLM
      from rfl]; exact f2CLM.hasFDerivAt
  have hfeas1 : mpecStationaryWitnessProgram.IsFeasible
      uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 := by
    rw [MPECProgram.isFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j; simp [mpecStationaryWitnessProgram, uStar, mulVec, dotProduct],
      ?_, fun i ↦ by fin_cases i <;> norm_num [uStar],
      fun i ↦ by fin_cases i <;> norm_num [uStar], by simp [uStar, dotProduct, Fin.sum_univ_two]⟩
    ext i; fin_cases i <;> norm_num [mpecStationaryWitnessProgram, uStar]
  have hfeas2 : mpecNonstationaryWitnessProgram.IsFeasible
      uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 := by
    rw [MPECProgram.isFeasible_iff]
    exact ⟨hfeas1.1, hfeas1.2.1, hfeas1.2.2.1, hfeas1.2.2.2.1, hfeas1.2.2.2.2⟩
  have hsc : IsStrictlyComplementary uStar.2.1 uStar.2.2.1 := fun i ↦ by
    fin_cases i <;> norm_num [uStar]
  have hM : Function.Injective (mpecStationaryWitnessProgram.mStarMat uStar).mulVec := by
    intro v₁ v₂ hv
    have hker : mpecStationaryWitnessProgram.mStarMat uStar *ᵥ (v₁ - v₂) = 0 := by
      rw [mulVec_sub, hv, sub_self]
    have ht0 := congrFun hker (Sum.inl 0); have ht1 := congrFun hker (Sum.inl 1)
    have hb0 := congrFun hker (Sum.inr 0); have hb1 := congrFun hker (Sum.inr 1)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, MPECProgram.mStarMat_apply_inl,
      MPECProgram.mStarMat_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, MPECProgram.eqJacY_apply,
      MPECProgram.eqJacW_apply] at ht0 ht1 hb0 hb1
    rw [hF_stat.hasFDerivAt.fderiv] at ht0 ht1
    simp only [hF_eval, uStar, Pi.zero_apply, Matrix.diagonal_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at ht0 ht1 hb0 hb1
    norm_num at ht0 ht1 hb0 hb1
    exact sub_eq_zero.mp (by
      ext k; rcases k with i | (i | r)
      · fin_cases i
        · exact ht0
        · exact hb1
      · fin_cases i
        · exact hb0
        · exact ht1
      · exact Fin.elim0 r)
  have hM2 : Function.Injective (mpecNonstationaryWitnessProgram.mStarMat uStar).mulVec := hM
  have hstat : mpecStationaryWitnessProgram.IsStationary uStar := by
    refine (mpecStationaryWitnessProgram.isStationary_iff_exists_kktMultipliers hfeas1 hsc hM
      hf1.differentiableAt (by rw [hF_stat.hasFDerivAt.fderiv]; exact hF_stat)).mpr ?_
    refine ⟨![4], ![1, 1], ![-2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j
      rw [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, MPECProgram.objGradX_apply, hf1.fderiv]
      simp only [mulVec, dotProduct, transpose_apply, MPECProgram.eqJacX_apply, Fin.sum_univ_one]
      rw [hF_stat.hasFDerivAt.fderiv]
      simp only [hf1_eval, hF_eval, mpecStationaryWitnessProgram, Matrix.of_apply,
        Matrix.cons_val_zero, Pi.single_apply]
      rw [Fin.sum_univ_two]; norm_num
    · ext i; fin_cases i <;>
      · rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, MPECProgram.objGradY_apply, hf1.fderiv]
        simp only [mulVec, dotProduct, transpose_apply, MPECProgram.eqJacY_apply]
        rw [hF_stat.hasFDerivAt.fderiv]
        simp only [hf1_eval, hF_eval, uStar, Pi.single_apply]; rw [Fin.sum_univ_two]; norm_num
    · ext i; fin_cases i <;>
      · rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, MPECProgram.objGradW_apply, hf1.fderiv]
        simp only [mulVec, dotProduct, transpose_apply, MPECProgram.eqJacW_apply]
        rw [hF_stat.hasFDerivAt.fderiv]
        simp only [hf1_eval, hF_eval, uStar, Pi.single_apply]; rw [Fin.sum_univ_two]; norm_num
    · ext r; exact Fin.elim0 r
    · intro j; fin_cases j; norm_num
    · simp [mpecStationaryWitnessProgram, uStar, dotProduct]
  have hnonstat : ¬ mpecNonstationaryWitnessProgram.IsStationary uStar := by
    intro hbad
    obtain ⟨zeta, pi, _, hX, hY, hW, _, hzeta_nn, _⟩ :=
      (mpecNonstationaryWitnessProgram.isStationary_iff_exists_kktMultipliers hfeas2 hsc hM2
        hf2.differentiableAt (by rw [hF_nonstat.hasFDerivAt.fderiv]; exact hF_nonstat)).mp hbad
    have hX0 := congrFun hX 0; have hY0 := congrFun hY 0; have hW1 := congrFun hW 1
    rw [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, MPECProgram.objGradX_apply, hf2.fderiv] at hX0
    rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, MPECProgram.objGradY_apply, hf2.fderiv] at hY0
    rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, MPECProgram.objGradW_apply, hf2.fderiv] at hW1
    simp only [mulVec, dotProduct, transpose_apply, MPECProgram.eqJacX_apply,
      MPECProgram.eqJacY_apply, MPECProgram.eqJacW_apply] at hX0 hY0 hW1
    rw [hF_nonstat.hasFDerivAt.fderiv] at hX0 hY0 hW1
    simp only [mpecNonstationaryWitnessProgram, Matrix.of_apply, uStar, hf2_eval, hF_eval,
      Pi.single_apply] at hX0 hY0 hW1
    rw [Fin.sum_univ_two, Fin.sum_univ_one] at hX0; rw [Fin.sum_univ_two] at hY0 hW1
    norm_num at hX0 hY0 hW1; linarith [hzeta_nn 0]
  refine ⟨by simp [mpecStationaryWitnessProgram, uStar, mulVec, dotProduct],
    by simp [uStar], by simp [uStar], hsc, hM, hstat, hfeas2, hnonstat⟩
end Witnesses
end Papers.arxiv_2604_15690
