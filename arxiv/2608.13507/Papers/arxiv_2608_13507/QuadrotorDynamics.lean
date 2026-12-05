module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Alexandre Anahory
   Simoes, Leonardo Colombo, "Safety-Critical Control for Quadrotor UAVs via Decentralized
   Navigation Functions", arXiv:2608.13507 (v1), https://arxiv.org/abs/2608.13507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13507.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Agent Quadrotor Dynamics, Pairwise Safety Functions, and High-Order CBFs

Formalizes Section II of Omayra Yago Nieto, Alexandre Anahory Simoes,
and Leonardo Colombo, *Safety-Critical Control for Quadrotor UAVs via Decentralized Navigation
Functions* (`arXiv:2608.13507v1`, `12ago26.tex`):

1. **Spatial and $\mathrm{SO}(3)$ attitude primitives**: norm and orthogonality properties of
   `e3Vec` and `rotAct`, and surjective attitude realization `exists_so3_rotAct_e3_eq` onto unit
   thrust directions.
2. **Quadrotor kinematics and Newton–Euler dynamics**: body-frame thrust-direction transport
   `HasQuadrotorKinematics.hasDerivAt_thrustDir` and translational/rotational equations
   `HasQuadrotorDynamics.trans_eq` and `HasQuadrotorDynamics.rot_eq`.
3. **Pairwise safety functions and second-order relative dynamics**: symmetry and separation
   bounds (`pairwiseSafety_comm`, `norm_sub_ge_of_mem_teamSafeSet`, `pairwiseSafetyDot_comm`),
   and exact first- and second-derivative trajectory identities `hasDerivAt_pairwiseSafety` and
   `hasDerivAt_pairwiseSafetyDot` (including gravitational cancellation).
4. **High-order zeroing control barrier functions (HOCBFs) and forward invariance**:
   class-$\mathcal{K}$ bridge `IsExtendedClassK.to_isClassK`, linear gain specialization
   `hocbfPhi2_linear`, barrier derivative identity `hasDerivAt_hocbfPhi1`, scalar comparison
   lemma `nonneg_of_hasDerivAt_ge_neg_extendedClassK`, and forward invariance theorems
   `hocbf_forward_invariance` and `teamHighOrderSafeSet_forward_invariance`.

## Main declarations

- `norm_e3Vec`, `rotAct_one`, `rotAct_mul`, `inner_rotAct_of_mem_orthogonal`,
  `norm_rotAct_of_mem_orthogonal`, `norm_rotAct_e3`, `exists_so3_rotAct_e3_eq`.
- `HasQuadrotorKinematics.hasDerivAt_thrustDir`, `HasQuadrotorDynamics.trans_eq`,
  `HasQuadrotorDynamics.rot_eq`.
- `pairwiseSafety_comm`, `norm_sub_ge_of_mem_teamSafeSet`, `pairwiseSafetyDot_comm`,
  `hasDerivAt_pairwiseSafety`, `hasDerivAt_pairwiseSafetyDot`.
- `IsExtendedClassK.to_isClassK`, `IsExtendedClassK.neg_of_neg`, `isExtendedClassK_mul_left`,
  `hocbfPhi2_linear`, `hasDerivAt_hocbfPhi1`, `teamHighOrderSafeSet_subset_teamSafeSet`,
  `nonneg_of_hasDerivAt_ge_neg_extendedClassK`, `hocbf_forward_invariance`,
  `teamHighOrderSafeSet_forward_invariance`.

## Source correspondence

`12ago26.tex`, Section II:
- Equations `\eqref{eq:kinematics}`–`\eqref{eq:rot_dyn}`:
  `HasQuadrotorKinematics.hasDerivAt_thrustDir`, `HasQuadrotorDynamics.trans_eq`,
  `HasQuadrotorDynamics.rot_eq`.
- Equations `\eqref{eq:pairwise_safety_function}`–`\eqref{eq:h_ddot}`:
  `hasDerivAt_pairwiseSafety`, `hasDerivAt_pairwiseSafetyDot`, `norm_sub_ge_of_mem_teamSafeSet`.
- Equations `\eqref{eq:hocbf_phi01}`–`\eqref{eq:hocbf_explicit}` and high-order safe set
  $\mathcal{C}_{ij}^H$: `hocbfPhi2_linear`, `hasDerivAt_hocbfPhi1`, `hocbf_forward_invariance`,
  `teamHighOrderSafeSet_forward_invariance`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2608_13507

/-! ### 1. Spatial and $\mathrm{SO}(3)$ attitude primitives -/

section SpatialAndAttitude

/-- The body-fixed vertical vector `e₃` has unit Euclidean norm. -/
@[simp]
theorem norm_e3Vec : ‖e3Vec‖ = 1 := by
  simp [e3Vec_def]

@[simp]
theorem rotAct_one (v : EuclideanSpace ℝ (Fin 3)) : rotAct 1 v = v := by
  ext i
  simp

theorem rotAct_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotAct (R₁ * R₂) v = rotAct R₁ (rotAct R₂ v) := by
  ext i
  rw [rotAct_apply, rotAct_apply, rotAct_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

/-- Orthogonal matrices preserve the Euclidean inner product under `rotAct`. -/
theorem inner_rotAct_of_mem_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (rotAct R u) (rotAct R v) = inner ℝ u v := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, rotAct_def,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
    Matrix.one_mulVec]

/-- Orthogonal matrices preserve the Euclidean norm under `rotAct`. -/
theorem norm_rotAct_of_mem_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotAct R v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rotAct_of_mem_orthogonal hR]

/-- For `R ∈ SO(3)`, the body thrust direction `R e₃` has unit norm. -/
theorem norm_rotAct_e3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖rotAct R e3Vec‖ = 1 := by
  rw [norm_rotAct_of_mem_orthogonal hR.1, norm_e3Vec]

private lemma e3Vec_ofLp_eq_single :
    e3Vec.ofLp = Pi.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Every unit vector `b ∈ ℝ³` is realized as `R e₃` for some attitude matrix `R ∈ SO(3)`. -/
theorem exists_so3_rotAct_e3_eq {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ rotAct R e3Vec = b := by
  have hb_dot : b.ofLp ⬝ᵥ b.ofLp = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by rw [hb, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hb_sum : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hb_dot
  by_cases hs : b 2 = -1
  · have hb0 : b 0 = 0 := by nlinarith
    have hb1 : b 1 = 0 := by nlinarith
    let u : Fin 3 → ℝ := ![1, 0, 0]
    let v : Fin 3 → ℝ := ![0, -1, 0]
    refine ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [u, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp only [v, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp only [u, v, dotProduct, Fin.sum_univ_three]
      norm_num
    · ext i
      rw [rotAct_apply, e3Vec_ofLp_eq_single, Matrix.mulVec_single_one,
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two]
      fin_cases i <;> simp [u, v, hb0, hb1, hs]
  · have h1b2 : 1 + b 2 ≠ 0 := fun h ↦ hs (by linarith)
    let u : Fin 3 → ℝ := ![1 - b 0 ^ 2 / (1 + b 2), -(b 0 * b 1) / (1 + b 2), -b 0]
    let v : Fin 3 → ℝ := ![-(b 0 * b 1) / (1 + b 2), 1 - b 1 ^ 2 / (1 + b 2), -b 1]
    refine ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [u, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp
      linear_combination (b 0 ^ 2) * hb_sum
    · simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp
      linear_combination (b 1 ^ 2) * hb_sum
    · simp only [u, v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp
      linear_combination (b 0 * b 1) * hb_sum
    · ext i
      rw [rotAct_apply, e3Vec_ofLp_eq_single, Matrix.mulVec_single_one,
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two]
      fin_cases i
      · simp only [u, v, cross_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp
        ring
      · simp only [u, v, cross_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp
        ring
      · simp only [u, v, cross_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp
        linear_combination -(1 + b 2) * hb_sum

end SpatialAndAttitude

/-! ### 2. Quadrotor kinematics and Newton–Euler equations -/

section QuadrotorEquations

/-- Along quadrotor kinematics, the inertial thrust direction `Rᵢ(s) e₃` has derivative
`Rᵢ(t) (Ωᵢ(t) × e₃)` at `t`. -/
theorem HasQuadrotorKinematics.hasDerivAt_thrustDir {x : ℝ → QuadrotorState} {t : ℝ}
    (hk : HasQuadrotorKinematics x t) :
    HasDerivAt (fun s ↦ rotAct (x s).attitude e3Vec)
      (rotAct (x t).attitude (WithLp.toLp 2 ((x t).angVel.ofLp ⨯₃ e3Vec.ofLp))) t := by
  have hk' := hasQuadrotorKinematics_iff.mp hk
  have hO : (x t).attitude * (x t).attitudeᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hk'.1.1
  have hSkew : (x t).attitudeᵀ *
      ((x t).attitude * TauCeti.crossProductMatrix ℝ (x t).angVel.ofLp) =
      TauCeti.crossProductMatrix ℝ (x t).angVel.ofLp := by
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hk'.1.1, Matrix.one_mul]
  have hmv := Dynamics.hasDerivAt_mulVec_of_bodySkewMat_eq hO hSkew hk'.2.2
    (hasDerivAt_const t e3Vec.ofLp)
  simp only [zero_add] at hmv
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hmv)

/-- Newton's translational equation `mᵢ v̇ᵢ = fᵢ Rᵢ e₃ + mᵢ g + Δ_{f,i}(xᵢ)` along a trajectory
with `mᵢ ≠ 0`. -/
theorem HasQuadrotorDynamics.trans_eq {params : QuadrotorParams} (hm : params.mass ≠ 0)
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → QuadrotorState} {u : ℝ → QuadrotorInput} {t : ℝ}
    (hd : HasQuadrotorDynamics params forceDist torqueDist x u t) :
    params.mass • deriv (fun s ↦ (x s).vel) t =
      (u t).thrust • rotAct (x t).attitude e3Vec + params.mass • params.gravity +
        forceDist (x t) := by
  have hd' := hasQuadrotorDynamics_iff.mp hd
  rw [hd'.2.1.deriv, smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hm,
    mul_one_div_cancel hm, one_smul]

/-- Euler's rotational equation `Jᵢ Ω̇ᵢ + Ωᵢ × Jᵢ Ωᵢ = τᵢ + Δ_{τ,i}(xᵢ)` along a trajectory
when `Jᵢ` is invertible. -/
theorem HasQuadrotorDynamics.rot_eq {params : QuadrotorParams} (hJ : IsUnit params.inertia.det)
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → QuadrotorState} {u : ℝ → QuadrotorInput} {t : ℝ}
    (hd : HasQuadrotorDynamics params forceDist torqueDist x u t) :
    params.inertia *ᵥ (deriv (fun s ↦ (x s).angVel) t).ofLp +
        (x t).angVel.ofLp ⨯₃ (params.inertia *ᵥ (x t).angVel.ofLp) =
      (u t).torque.ofLp + (torqueDist (x t)).ofLp := by
  have hd' := hasQuadrotorDynamics_iff.mp hd
  rw [hd'.2.2.deriv, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ,
    Matrix.one_mulVec, sub_add_cancel]

end QuadrotorEquations

/-! ### 3. Pairwise safety derivatives and gravitational cancellation -/

section PairwiseSafety

theorem pairwiseSafety_comm (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafety dMin p₁ p₂ = pairwiseSafety dMin p₂ p₁ := by
  simp [norm_sub_rev]

/-- Membership in `TeamSafeSet` implies `‖pᵢ - pⱼ‖ ≥ d_min` for every edge `(i, j) ∈ E`. -/
theorem norm_sub_ge_of_mem_teamSafeSet {V : Type*} {G : SimpleGraph V} {dMin : ℝ}
    {x : V → QuadrotorState} (hx : x ∈ TeamSafeSet G dMin) {i j : V} (hadj : G.Adj i j) :
    dMin ≤ ‖(x i).pos - (x j).pos‖ := by
  have h0 : 0 ≤ ‖(x i).pos - (x j).pos‖ ^ 2 - dMin ^ 2 := hx i j hadj
  nlinarith [norm_nonneg ((x i).pos - (x j).pos)]

theorem pairwiseSafetyDot_comm (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafetyDot p₁ v₁ p₂ v₂ = pairwiseSafetyDot p₂ v₂ p₁ v₁ := by
  simp only [pairwiseSafetyDot_def, ← neg_sub p₁ p₂, ← neg_sub v₁ v₂, inner_neg_neg]

/-- Time derivative of `hᵢⱼ(p₁(s), p₂(s))` along quadrotor kinematics equals
`pairwiseSafetyDot`. -/
theorem hasDerivAt_pairwiseSafety {dMin : ℝ} {x₁ x₂ : ℝ → QuadrotorState} {t : ℝ}
    (hk₁ : HasQuadrotorKinematics x₁ t) (hk₂ : HasQuadrotorKinematics x₂ t) :
    HasDerivAt (fun s ↦ pairwiseSafety dMin (x₁ s).pos (x₂ s).pos)
      (pairwiseSafetyDot (x₁ t).pos (x₁ t).vel (x₂ t).pos (x₂ t).vel) t := by
  have hk₁' := hasQuadrotorKinematics_iff.mp hk₁
  have hk₂' := hasQuadrotorKinematics_iff.mp hk₂
  have hrel : HasDerivAt (fun s ↦ (x₁ s).pos - (x₂ s).pos) ((x₁ t).vel - (x₂ t).vel) t :=
    hk₁'.2.1.sub hk₂'.2.1
  have hnormSq : HasDerivAt (fun s ↦ ‖(x₁ s).pos - (x₂ s).pos‖ ^ 2)
      (2 * inner ℝ ((x₁ t).pos - (x₂ t).pos) ((x₁ t).vel - (x₂ t).vel)) t := by
    have hin : HasDerivAt (fun s ↦ inner ℝ ((x₁ s).pos - (x₂ s).pos) ((x₁ s).pos - (x₂ s).pos))
        (inner ℝ ((x₁ t).pos - (x₂ t).pos) ((x₁ t).vel - (x₂ t).vel) +
          inner ℝ ((x₁ t).vel - (x₂ t).vel) ((x₁ t).pos - (x₂ t).pos)) t :=
      HasDerivAt.inner ℝ hrel hrel
    simp_rw [real_inner_self_eq_norm_sq] at hin
    refine hin.congr_deriv ?_
    rw [real_inner_comm ((x₁ t).vel - (x₂ t).vel)]
    ring
  simpa only [pairwiseSafety_def, pairwiseSafetyDot_def] using hnormSq.sub_const (dMin ^ 2)

/-- Second time derivative of `hᵢⱼ` along quadrotor dynamics with common gravity equals
`pairwiseSafetyDDot`, with gravitational terms canceling identically. -/
theorem hasDerivAt_pairwiseSafetyDot {m₁ m₂ : ℝ} {J₁ J₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)}
    {Δf₁ Δτ₁ Δf₂ Δτ₂ : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x₁ x₂ : ℝ → QuadrotorState} {u₁ u₂ : ℝ → QuadrotorInput} {t : ℝ}
    (hd₁ : HasQuadrotorDynamics ⟨m₁, J₁, g⟩ Δf₁ Δτ₁ x₁ u₁ t)
    (hd₂ : HasQuadrotorDynamics ⟨m₂, J₂, g⟩ Δf₂ Δτ₂ x₂ u₂ t) :
    HasDerivAt (fun s ↦ pairwiseSafetyDot (x₁ s).pos (x₁ s).vel (x₂ s).pos (x₂ s).vel)
      (pairwiseSafetyDDot m₁ m₂ (x₁ t) (x₂ t) (u₁ t).thrust (u₂ t).thrust
        (Δf₁ (x₁ t)) (Δf₂ (x₂ t))) t := by
  have hd₁' := hasQuadrotorDynamics_iff.mp hd₁
  have hd₂' := hasQuadrotorDynamics_iff.mp hd₂
  have hk₁ := hasQuadrotorKinematics_iff.mp hd₁'.1
  have hk₂ := hasQuadrotorKinematics_iff.mp hd₂'.1
  have hp : HasDerivAt (fun s ↦ (x₁ s).pos - (x₂ s).pos) ((x₁ t).vel - (x₂ t).vel) t :=
    hk₁.2.1.sub hk₂.2.1
  have hv : HasDerivAt (fun s ↦ (x₁ s).vel - (x₂ s).vel)
      (relAcceleration m₁ m₂ (x₁ t) (x₂ t) (u₁ t).thrust (u₂ t).thrust
        (Δf₁ (x₁ t)) (Δf₂ (x₂ t))) t := by
    refine (hd₁'.2.1.sub hd₂'.2.1).congr_deriv ?_
    simp only [relAcceleration_def]
    abel
  have hin := (HasDerivAt.inner ℝ hp hv).const_mul 2
  refine hin.congr_deriv ?_
  simp only [pairwiseSafetyDDot_def, real_inner_self_eq_norm_sq]
  ring

end PairwiseSafety

/-! ### 4. High-order ZCBF hierarchy and forward invariance -/

section HighOrderCBF

/-- Every extended class-$\mathcal{K}$ function restricts to a class-$\mathcal{K}$ function on
`[0, ∞)`. -/
theorem IsExtendedClassK.to_isClassK {α : ℝ → ℝ} (hα : IsExtendedClassK α) :
    ODE.IsClassK α :=
  ⟨hα.1.continuousOn, hα.2.1, hα.2.2.strictMonoOn _⟩

/-- For an extended class-$\mathcal{K}$ function `α`, negative inputs yield strictly negative
values (`r < 0 → α r < 0`). -/
theorem IsExtendedClassK.neg_of_neg {α : ℝ → ℝ} (hα : IsExtendedClassK α) {r : ℝ} (hr : r < 0) :
    α r < 0 :=
  hα.2.1 ▸ hα.2.2 hr

/-- Linear positive gains `s ↦ ℓ * s` (`0 < ℓ`) are extended class-$\mathcal{K}$ functions. -/
theorem isExtendedClassK_mul_left {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsExtendedClassK (fun s : ℝ ↦ ℓ * s) :=
  ⟨continuous_const.mul continuous_id, mul_zero ℓ, fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hℓ⟩

/-- Linear specialization `α₁(s) = ℓ₁ s`, `α₂(s) = ℓ₂ s`:
`φ₂,ᵢⱼ = ḧᵢⱼ + (ℓ₁ + ℓ₂) ḣᵢⱼ + ℓ₁ ℓ₂ hᵢⱼ`. -/
theorem hocbfPhi2_linear (m₁ m₂ ℓ₁ ℓ₂ dMin : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi2 m₁ m₂ (fun s ↦ ℓ₁ * s) (fun _ ↦ ℓ₁) (fun s ↦ ℓ₂ * s) dMin x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ +
        (ℓ₁ + ℓ₂) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
        ℓ₁ * ℓ₂ * pairwiseSafety dMin x₁.pos x₂.pos := by
  simp only [hocbfPhi2_def, hocbfPhi1_def]
  ring

/-- Along quadrotor dynamics, `φ₁,ᵢⱼ(t)` satisfies `φ̇₁,ᵢⱼ(t) + α₂(φ₁,ᵢⱼ(t)) = φ₂,ᵢⱼ(t)`. -/
theorem hasDerivAt_hocbfPhi1 {m₁ m₂ dMin : ℝ} {J₁ J₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} {α₁ α₁' α₂ : ℝ → ℝ}
    {Δf₁ Δτ₁ Δf₂ Δτ₂ : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x₁ x₂ : ℝ → QuadrotorState} {u₁ u₂ : ℝ → QuadrotorInput} {t : ℝ}
    (hα₁ : HasDerivAt α₁ (α₁' (pairwiseSafety dMin (x₁ t).pos (x₂ t).pos))
      (pairwiseSafety dMin (x₁ t).pos (x₂ t).pos))
    (hd₁ : HasQuadrotorDynamics ⟨m₁, J₁, g⟩ Δf₁ Δτ₁ x₁ u₁ t)
    (hd₂ : HasQuadrotorDynamics ⟨m₂, J₂, g⟩ Δf₂ Δτ₂ x₂ u₂ t) :
    HasDerivAt (fun s ↦ hocbfPhi1 α₁ dMin (x₁ s) (x₂ s))
      (hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin (x₁ t) (x₂ t) (u₁ t).thrust (u₂ t).thrust
        (Δf₁ (x₁ t)) (Δf₂ (x₂ t)) -
        α₂ (hocbfPhi1 α₁ dMin (x₁ t) (x₂ t))) t := by
  have hh := hasDerivAt_pairwiseSafety (dMin := dMin) (hasQuadrotorDynamics_iff.mp hd₁).1
    (hasQuadrotorDynamics_iff.mp hd₂).1
  have hh' := hasDerivAt_pairwiseSafetyDot hd₁ hd₂
  have hcomp := hα₁.comp t hh
  refine (hh'.add hcomp).congr_deriv ?_
  simp only [hocbfPhi2_def, hocbfPhi1_def]
  ring

/-- Every state in the high-order safe set `Cᴴ` lies in the safe set `C`. -/
theorem teamHighOrderSafeSet_subset_teamSafeSet {V : Type*} (G : SimpleGraph V)
    (α₁ : ℝ → ℝ) (dMin : ℝ) :
    TeamHighOrderSafeSet G α₁ dMin ⊆ TeamSafeSet G dMin :=
  fun _ hx i j hadj ↦ (hx i j hadj).1

/-- Scalar Nagumo / comparison lemma for extended class-$\mathcal{K}$ functions:
if `y : ℝ → ℝ` is continuous on `[0, ∞)` and differentiable on `(0, ∞)` with `y(0) ≥ 0` and
`y'(t) ≥ -α(y(t))` for all `t > 0`, where `α` is extended class-$\mathcal{K}$, then `y(t) ≥ 0`
for all `t ≥ 0`. -/
theorem nonneg_of_hasDerivAt_ge_neg_extendedClassK {α y y' : ℝ → ℝ}
    (hα : IsExtendedClassK α)
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (y' t) t)
    (h_ineq : ∀ t ∈ Ioi (0 : ℝ), -α (y t) ≤ y' t)
    (hy0 : 0 ≤ y 0) :
    ∀ t ∈ Ici (0 : ℝ), 0 ≤ y t := by
  intro T hT
  by_contra hneg
  rw [not_le] at hneg
  have hT_pos : 0 < T := lt_of_le_of_ne hT (fun h ↦ by subst h; linarith)
  let S : Set ℝ := Icc 0 T ∩ (Ici 0 ∩ y ⁻¹' Ici 0)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT_pos.le⟩, le_rfl, hy0⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd ⟨⟨le_rfl, hT_pos.le⟩, le_rfl, hy0⟩
  have ht₀_le : t₀ ≤ T := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le fun h ↦ by
    have : 0 ≤ y T := h ▸ ht₀_mem.2.2
    linarith
  have h_neg_on : ∀ t ∈ Ioc t₀ T, y t < 0 := by
    intro t ht
    by_contra hge
    rw [not_lt] at hge
    have ht_mem : t ∈ S := ⟨⟨ht₀_ge.trans ht.1.le, ht.2⟩, ht₀_ge.trans ht.1.le, hge⟩
    have : t ≤ t₀ := le_csSup hS_bdd ht_mem
    linarith [ht.1]
  have hy_t₀ : y t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2.2
    have htend : Tendsto y (𝓝[>] t₀) (𝓝 (y t₀)) :=
      (hy_cont t₀ ht₀_ge).mono_left (nhdsWithin_mono _ fun _ ht ↦ ht₀_ge.trans ht.le)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
    exact (h_neg_on t ⟨ht.1, ht.2.le⟩).le
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope y y' ht₀_lt
    (hy_cont.mono fun _ ht ↦ ht₀_ge.trans ht.1)
    (fun t ht ↦ hy_deriv t (ht₀_ge.trans_lt ht.1))
  have hξ_pos_time : ξ ∈ Ioi (0 : ℝ) := ht₀_ge.trans_lt hξ_mem.1
  have hξ_neg_val : y ξ < 0 := h_neg_on ξ ⟨hξ_mem.1, hξ_mem.2.le⟩
  have hξ_deriv_pos : 0 < y' ξ :=
    lt_of_lt_of_le (neg_pos.mpr (hα.neg_of_neg hξ_neg_val)) (h_ineq ξ hξ_pos_time)
  have hsub_pos : 0 < T - t₀ := sub_pos.mpr ht₀_lt
  have h_div_pos : 0 < (y T - y t₀) / (T - t₀) := hξ_eq ▸ hξ_deriv_pos
  have hyT_pos : 0 < y T := by
    have := (div_pos_iff_of_pos_right hsub_pos).mp h_div_pos
    linarith [hy_t₀]
  linarith

/-- Forward invariance of the pairwise high-order safe set `Cᵢⱼᴴ` and separation
`‖pᵢ(t) - pⱼ(t)‖ ≥ d_min` whenever `φ₀,ᵢⱼ(0) ≥ 0`, `φ₁,ᵢⱼ(0) ≥ 0`, and `φ₂,ᵢⱼ(t) ≥ 0` for all
`t ≥ 0`. -/
theorem hocbf_forward_invariance {m₁ m₂ dMin : ℝ} {J₁ J₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} {α₁ α₁' α₂ : ℝ → ℝ}
    {Δf₁ Δτ₁ Δf₂ Δτ₂ : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x₁ x₂ : ℝ → QuadrotorState} {u₁ u₂ : ℝ → QuadrotorInput}
    (hα₁_ext : IsExtendedClassK α₁) (hα₂_ext : IsExtendedClassK α₂)
    (hα₁_deriv : ∀ r, HasDerivAt α₁ (α₁' r) r)
    (hd₁ : ∀ t ∈ Ici (0 : ℝ), HasQuadrotorDynamics ⟨m₁, J₁, g⟩ Δf₁ Δτ₁ x₁ u₁ t)
    (hd₂ : ∀ t ∈ Ici (0 : ℝ), HasQuadrotorDynamics ⟨m₂, J₂, g⟩ Δf₂ Δτ₂ x₂ u₂ t)
    (hinit : (x₁ 0, x₂ 0) ∈ PairwiseHighOrderSafeSet α₁ dMin)
    (hphi2 : ∀ t ∈ Ici (0 : ℝ),
      0 ≤ hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin (x₁ t) (x₂ t) (u₁ t).thrust (u₂ t).thrust
        (Δf₁ (x₁ t)) (Δf₂ (x₂ t))) :
    ∀ t ∈ Ici (0 : ℝ),
      (x₁ t, x₂ t) ∈ PairwiseHighOrderSafeSet α₁ dMin ∧
        dMin ≤ ‖(x₁ t).pos - (x₂ t).pos‖ := by
  have hphi0_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ hocbfPhi0 dMin (x₁ s).pos (x₂ s).pos)
        (pairwiseSafetyDot (x₁ t).pos (x₁ t).vel (x₂ t).pos (x₂ t).vel) t := fun t ht ↦
    hasDerivAt_pairwiseSafety (hasQuadrotorDynamics_iff.mp (hd₁ t ht)).1
      (hasQuadrotorDynamics_iff.mp (hd₂ t ht)).1
  have hphi1_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ hocbfPhi1 α₁ dMin (x₁ s) (x₂ s))
        (hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin (x₁ t) (x₂ t) (u₁ t).thrust (u₂ t).thrust
          (Δf₁ (x₁ t)) (Δf₂ (x₂ t)) -
          α₂ (hocbfPhi1 α₁ dMin (x₁ t) (x₂ t))) t := fun t ht ↦
    hasDerivAt_hocbfPhi1 (hα₁_deriv _) (hd₁ t ht) (hd₂ t ht)
  have hphi1_cont : ContinuousOn (fun s ↦ hocbfPhi1 α₁ dMin (x₁ s) (x₂ s)) (Ici 0) :=
    fun t ht ↦ (hphi1_deriv t ht).continuousAt.continuousWithinAt
  have hphi1_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ hocbfPhi1 α₁ dMin (x₁ t) (x₂ t) := by
    refine nonneg_of_hasDerivAt_ge_neg_extendedClassK hα₂_ext hphi1_cont
      (fun t ht ↦ hphi1_deriv t ht.le) (fun t ht ↦ ?_) hinit.2
    linarith [hphi2 t ht.le]
  have hphi0_cont : ContinuousOn (fun s ↦ hocbfPhi0 dMin (x₁ s).pos (x₂ s).pos) (Ici 0) :=
    fun t ht ↦ (hphi0_deriv t ht).continuousAt.continuousWithinAt
  have hphi0_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ hocbfPhi0 dMin (x₁ t).pos (x₂ t).pos := by
    refine nonneg_of_hasDerivAt_ge_neg_extendedClassK hα₁_ext hphi0_cont
      (fun t ht ↦ hphi0_deriv t ht.le) (fun t ht ↦ ?_) hinit.1
    have h1 := hphi1_nonneg t ht.le
    rw [hocbfPhi1_def] at h1
    rw [hocbfPhi0_def]
    linarith
  intro t ht
  refine ⟨⟨hphi0_nonneg t ht, hphi1_nonneg t ht⟩, ?_⟩
  have h0 := hphi0_nonneg t ht
  rw [hocbfPhi0_apply] at h0
  nlinarith [norm_nonneg ((x₁ t).pos - (x₂ t).pos)]

/-- Forward invariance of the aggregated high-order safe set `Cᴴ` across a graph `G = (V, E)`
and global pairwise separation `‖pᵢ(t) - pⱼ(t)‖ ≥ d_min` for all `(i, j) ∈ E` and `t ≥ 0`. -/
theorem teamHighOrderSafeSet_forward_invariance {V : Type*} (G : SimpleGraph V)
    {m : V → ℝ} {J : V → Matrix (Fin 3) (Fin 3) ℝ} {g : EuclideanSpace ℝ (Fin 3)}
    {dMin : ℝ} {α₁ α₁' α₂ : ℝ → ℝ}
    {Δf Δτ : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → V → QuadrotorState} {u : ℝ → V → QuadrotorInput}
    (hα₁_ext : IsExtendedClassK α₁) (hα₂_ext : IsExtendedClassK α₂)
    (hα₁_deriv : ∀ r, HasDerivAt α₁ (α₁' r) r)
    (hd : ∀ i, ∀ t ∈ Ici (0 : ℝ), HasQuadrotorDynamics ⟨m i, J i, g⟩ (Δf i) (Δτ i)
      (fun s ↦ x s i) (fun s ↦ u s i) t)
    (hinit : x 0 ∈ TeamHighOrderSafeSet G α₁ dMin)
    (hphi2 : ∀ i j, G.Adj i j → ∀ t ∈ Ici (0 : ℝ),
      0 ≤ hocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x t i) (x t j) (u t i).thrust (u t j).thrust
        (Δf i (x t i)) (Δf j (x t j))) :
    ∀ t ∈ Ici (0 : ℝ),
      x t ∈ TeamHighOrderSafeSet G α₁ dMin ∧
        ∀ i j, G.Adj i j → dMin ≤ ‖(x t i).pos - (x t j).pos‖ := by
  intro t ht
  have hpair : ∀ i j, G.Adj i j →
      (x t i, x t j) ∈ PairwiseHighOrderSafeSet α₁ dMin ∧
        dMin ≤ ‖(x t i).pos - (x t j).pos‖ := fun i j hadj ↦
    hocbf_forward_invariance hα₁_ext hα₂_ext hα₁_deriv (hd i) (hd j) (hinit i j hadj)
      (hphi2 i j hadj) t ht
  exact ⟨fun i j hadj ↦ (hpair i j hadj).1, fun i j hadj ↦ (hpair i j hadj).2⟩

end HighOrderCBF

end Papers.arxiv_2608_13507
