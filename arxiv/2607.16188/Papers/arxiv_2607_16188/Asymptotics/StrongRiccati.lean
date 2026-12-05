module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Asymptotics.StrongRegime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Strong Control Regime: Matrix Riccati Equation (Eq. 39) and Mode Coupling

Formalization of the matrix Riccati synthesis and critical-to-stable mode coupling analysis from
Section 3.1 (`\subsection{Strong control regime}`) of Pearson W. Miller, *"Optimal control of
symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), verified under standard Lean
axioms:

- **Matrix Riccati equation (Eq. 39) and symmetry**: control Gramian matrix
  (`controlGramianMatrix`, `toLp_controlGramianMatrix_mulVec`), Riccati generator
  (`strongRiccatiRHS`), backward matrix Riccati predicate (`IsStrongRiccatiSol`), transpose
  invariance (`IsStrongRiccatiSol.transpose`), compact-interval Gronwall uniqueness
  (`IsStrongRiccatiSol.unique`), and symmetry (`IsStrongRiccatiSol.transpose_eq`,
  `IsStrongRiccatiSol.isSymm`).
- **Affine costate synthesis and closed-loop optimality**: backward feedforward equation
  (`IsStrongFeedforwardSol`, `isStrongFeedforwardSol_zero`), affine tracking costate and
  state-feedback law (`strongAffineCostate`, `strongFeedbackControl`), synthesis to
  `IsStrongLinearizedPMP` (`isStrongLinearizedPMP_of_riccati_synthesis`), and global Bolza
  optimality (`bolzaObjective_le_of_riccati_synthesis`).
- **Loss of center-manifold decoupling**: critical-to-stable mode coupling induced by the quadratic
  Riccati term `-K(T) G K(T)` at `K(T) = χ I` (`strongRiccati_terminal_quad_mode_coupling`,
  `strongRiccatiRHS_terminal_eigenvector_coupling`), instantiated on a concrete `2 × 2`
  pitchfork-plus-stable control system (`strongModeCouplingVecField`,
  `strongModeCouplingVecField_couples_modes`).

## Main declarations

- `controlGramianMatrix`, `toLp_controlGramianMatrix_mulVec`, `strongRiccatiRHS`
- `IsStrongRiccatiSol`, `IsStrongRiccatiSol.transpose`, `IsStrongRiccatiSol.unique`,
  `IsStrongRiccatiSol.transpose_eq`, `IsStrongRiccatiSol.isSymm`
- `IsStrongFeedforwardSol`, `IsStrongFeedforwardSol_zero`, `strongAffineCostate`,
  `strongFeedbackControl`, `isStrongLinearizedPMP_of_riccati_synthesis`,
  `bolzaObjective_le_of_riccati_synthesis`
- `strongRiccati_terminal_quad_mode_coupling`, `strongRiccatiRHS_terminal_eigenvector_coupling`,
  `strongModeCouplingVecField`, `strongModeCouplingVecField_couples_modes`

## Source correspondence

- `sec3_asymptotics.tex`, Section 3.1 (lines 42–58): `\label{eq:riccati_strong}` Eq. (39)
  (`strongRiccatiRHS`, `IsStrongRiccatiSol`), affine tracking costate (`IsStrongFeedforwardSol`,
  `strongAffineCostate`), and critical-stable mode coupling
  (`strongRiccati_terminal_quad_mode_coupling`, `strongModeCouplingVecField_couples_modes`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Part 4: Matrix Riccati ODE (Eq. 39), Symmetry, Feedforward, and Affine Synthesis -/

section RiccatiSynthesis

variable {n m : ℕ}

/-- Control Gramian matrix `G_{i j} = ∑_α r^i_α r^j_α` appearing in the strong-regime matrix
Riccati equation (Eq. 39). -/
noncomputable def controlGramianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ α : Fin m,
      controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) i *
        controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) j

lemma controlGramianMatrix_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    controlGramianMatrix r = Matrix.of fun i j ↦
      ∑ α : Fin m,
        controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) i *
          controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) j := by rfl

@[simp, grind =]
lemma controlGramianMatrix_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    controlGramianMatrix r i j =
      ∑ α : Fin m,
        controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) i *
          controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) j := by rfl

@[simp]
lemma controlGramianMatrix_transpose
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    (controlGramianMatrix r)ᵀ = controlGramianMatrix r := by
  ext i j
  simp only [Matrix.transpose_apply, controlGramianMatrix_apply, mul_comm]

/-- Bridge between `controlGramianMatrix r *ᵥ p` and `B₀ (B₀† p)`. -/
theorem toLp_controlGramianMatrix_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (controlGramianMatrix r *ᵥ WithLp.ofLp p) =
      controlJacobianAtOrigin r ((controlJacobianAtOrigin r).adjoint p) := by
  apply ext_inner_left ℝ
  intro q
  rw [← ContinuousLinearMap.adjoint_inner_left (controlJacobianAtOrigin r), PiLp.inner_apply,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin n)) (α : Fin m),
      (controlJacobianAtOrigin r).adjoint z α =
        ∑ i : Fin n, controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α) i * z i := by
    intro z α
    have h1 : (controlJacobianAtOrigin r).adjoint z α =
        inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ α) ((controlJacobianAtOrigin r).adjoint z) := by
      simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  simp only [hcoord, Matrix.mulVec, dotProduct, controlGramianMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix Riccati generator `(A₀)ᵀ K + K A₀ - K G K + ζ I` matching Eq. (39). -/
noncomputable def strongRiccatiRHS
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (zeta : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobianAtOrigin r)ᵀ * K + K * jacobianAtOrigin r -
    K * controlGramianMatrix r * K + zeta • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma strongRiccatiRHS_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (zeta : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    strongRiccatiRHS r zeta K =
      (jacobianAtOrigin r)ᵀ * K + K * jacobianAtOrigin r -
        K * controlGramianMatrix r * K + zeta • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp]
lemma strongRiccatiRHS_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (zeta : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    strongRiccatiRHS r zeta K i j =
      ((jacobianAtOrigin r)ᵀ * K) i j + (K * jacobianAtOrigin r) i j -
        (K * controlGramianMatrix r * K) i j +
        zeta * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [strongRiccatiRHS_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

lemma strongRiccatiRHS_transpose
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (zeta : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    (strongRiccatiRHS r zeta K)ᵀ = strongRiccatiRHS r zeta Kᵀ := by
  simp only [strongRiccatiRHS, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, controlGramianMatrix_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_assoc]
  rw [add_comm (Kᵀ * jacobianAtOrigin r) ((jacobianAtOrigin r)ᵀ * Kᵀ)]

/-- `K` solves the strong-regime backward matrix Riccati equation (Eq. 39) on `[0, T]` with
terminal condition `K T = χ • 1` and `-dK/dt = strongRiccatiRHS r ζ (K t)`. -/
def IsStrongRiccatiSol
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (chi zeta T : ℝ) (K : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  K T = chi • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    ContinuousOn K (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt K (-strongRiccatiRHS r zeta (K t)) (Icc 0 T) t

lemma isStrongRiccatiSol_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (chi zeta T : ℝ) (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStrongRiccatiSol r chi zeta T K =
      (K T = chi • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        ContinuousOn K (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt K (-strongRiccatiRHS r zeta (K t)) (Icc 0 T) t) := by rfl

@[simp, grind =]
lemma isStrongRiccatiSol_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsStrongRiccatiSol r chi zeta T K ↔
      K T = chi • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        ContinuousOn K (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt K (-strongRiccatiRHS r zeta (K t)) (Icc 0 T) t := by rfl

/-- Transpose invariance of `IsStrongRiccatiSol`: if `K` solves Eq. (39), so does `t ↦ (K t)ᵀ`. -/
theorem IsStrongRiccatiSol.transpose
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStrongRiccatiSol r chi zeta T K) :
    IsStrongRiccatiSol r chi zeta T (fun t ↦ (K t)ᵀ) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [hK.1, Matrix.transpose_smul, Matrix.transpose_one]
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hK.2.1)
  · rw [← strongRiccatiRHS_transpose]
    refine hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_
    exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hK.2.2 t ht) j) i

private lemma continuousOn_matrix_mul_fin {p q s : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} {N : ℝ → Matrix (Fin q) (Fin s) ℝ} {S : Set ℝ}
    (hM : ContinuousOn M S) (hN : ContinuousOn N S) :
    ContinuousOn (fun t ↦ M t * N t) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)).mul
      ((continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn hN))

private lemma exists_entry_bound_on_Icc {p : ℕ} {M : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {T : ℝ} (hM : ContinuousOn M (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ i j : Fin p, |M t i j| ≤ B := by
  have hflat : ContinuousOn (fun t (ij : Fin p × Fin p) ↦ M t ij.1 ij.2) (Icc 0 T) :=
    continuousOn_pi.mpr fun ij ↦
      (continuous_apply ij.2).comp_continuousOn ((continuous_apply ij.1).comp_continuousOn hM)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hflat
  refine ⟨max 0 C, le_max_left 0 C, fun t ht i j ↦ ?_⟩
  have hij : |M t i j| ≤ ‖(fun ij : Fin p × Fin p ↦ M t ij.1 ij.2)‖ :=
    Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun ij : Fin p × Fin p ↦ M t ij.1 ij.2) (i, j)
  exact hij.trans ((hC t ht).trans (le_max_right 0 C))

/-- **Compact-interval uniqueness for `IsStrongRiccatiSol`** via Gronwall's inequality on `[0, T]`.
-/
theorem IsStrongRiccatiSol.unique
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K₁ K₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK₁ : IsStrongRiccatiSol r chi zeta T K₁) (hK₂ : IsStrongRiccatiSol r chi zeta T K₂) :
    ∀ t ∈ Icc 0 T, K₁ t = K₂ t := by
  let L₁ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ -((jacobianAtOrigin r)ᵀ - K₁ t * controlGramianMatrix r)
  let L₂ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ -(jacobianAtOrigin r - controlGramianMatrix r * K₂ t)
  have hL₁_cont : ContinuousOn L₁ (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_matrix_mul_fin hK₁.2.1 continuousOn_const)).neg
  have hL₂_cont : ContinuousOn L₂ (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_matrix_mul_fin continuousOn_const hK₂.2.1)).neg
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_entry_bound_on_Icc hL₁_cont
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_entry_bound_on_Icc hL₂_cont
  set B : ℝ := max B₁ B₂
  have hB_nn : 0 ≤ B := hB₁_nn.trans (le_max_left B₁ B₂)
  set C_lip : ℝ := 2 * (n : ℝ) * B
  let δ : ℝ → Fin n × Fin n → ℝ := fun s p ↦ (K₁ (T - s) - K₂ (T - s)) p.1 p.2
  let dδ : ℝ → Fin n × Fin n → ℝ := fun s p ↦
    -(L₁ (T - s) * (K₁ (T - s) - K₂ (T - s)) +
      (K₁ (T - s) - K₂ (T - s)) * L₂ (T - s)) p.1 p.2
  have hδ_cont : ContinuousOn δ (Icc 0 T) := by
    refine continuousOn_pi.mpr fun p ↦ ?_
    have hrev : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    exact ((continuous_apply p.2).comp_continuousOn
      ((continuous_apply p.1).comp_continuousOn (hK₁.2.1.sub hK₂.2.1))).comp
      (continuous_const.sub continuous_id).continuousOn hrev
  have hdδ_cont : ContinuousOn dδ (Icc 0 T) := by
    refine continuousOn_pi.mpr fun p ↦ ?_
    have hrev : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    have hm := (continuousOn_matrix_mul_fin hL₁_cont (hK₁.2.1.sub hK₂.2.1)).add
      (continuousOn_matrix_mul_fin (hK₁.2.1.sub hK₂.2.1) hL₂_cont)
    exact (((continuous_apply p.2).comp_continuousOn
      ((continuous_apply p.1).comp_continuousOn hm)).neg).comp
      (continuous_const.sub continuous_id).continuousOn hrev
  have hδ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt δ (dδ s) s := by
    intro s hs
    have hTs_Ioo : T - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, sub_lt_self T hs.1⟩
    have hTs_Icc : T - s ∈ Icc 0 T := Ioo_subset_Icc_self hTs_Ioo
    have hmat_eq : -strongRiccatiRHS r zeta (K₁ (T - s)) -
        (-strongRiccatiRHS r zeta (K₂ (T - s))) =
        L₁ (T - s) * (K₁ (T - s) - K₂ (T - s)) +
          (K₁ (T - s) - K₂ (T - s)) * L₂ (T - s) := by
      simp only [strongRiccatiRHS, L₁, L₂, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hsub_s : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) s :=
      ((hasDerivAt_const s T).sub (hasDerivAt_id s)).congr_deriv (by ring)
    refine hasDerivAt_pi.mpr fun p ↦ ?_
    have hp₁ :=
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hK₁.2.2 (T - s) hTs_Icc) p.1)
        p.2).hasDerivAt (Icc_mem_nhds hTs_Ioo.1 hTs_Ioo.2)
    have hp₂ :=
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hK₂.2.2 (T - s) hTs_Icc) p.1)
        p.2).hasDerivAt (Icc_mem_nhds hTs_Ioo.1 hTs_Ioo.2)
    have hcomp := (hp₁.sub hp₂).scomp s hsub_s
    refine hcomp.congr_deriv ?_
    rw [neg_one_smul]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ -M p.1 p.2) hmat_eq
  have hbound : ∀ s ∈ Icc 0 T, ‖dδ s‖ ≤ C_lip * ‖δ s‖ := fun s hs ↦ by
    have hTs : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs]
    change |-(L₁ (T - s) * (K₁ (T - s) - K₂ (T - s)) +
      (K₁ (T - s) - K₂ (T - s)) * L₂ (T - s)) p.1 p.2| ≤ C_lip * ‖δ s‖
    rw [abs_neg, Matrix.add_apply]
    have h1 : |(L₁ (T - s) * (K₁ (T - s) - K₂ (T - s))) p.1 p.2| ≤ (n : ℝ) * B * ‖δ s‖ := by
      rw [Matrix.mul_apply]
      calc |∑ k : Fin n, L₁ (T - s) p.1 k * (K₁ (T - s) - K₂ (T - s)) k p.2|
          ≤ ∑ k : Fin n, |L₁ (T - s) p.1 k * (K₁ (T - s) - K₂ (T - s)) k p.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, B * ‖δ s‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul ((hB₁ (T - s) hTs p.1 k).trans (le_max_left B₁ B₂))
              (Real.norm_eq_abs _ ▸ norm_le_pi_norm (δ s) (k, p.2)) (abs_nonneg _) hB_nn
        _ = (n : ℝ) * B * ‖δ s‖ := by simp [mul_assoc]
    have h2 : |((K₁ (T - s) - K₂ (T - s)) * L₂ (T - s)) p.1 p.2| ≤ (n : ℝ) * B * ‖δ s‖ := by
      rw [Matrix.mul_apply]
      calc |∑ k : Fin n, (K₁ (T - s) - K₂ (T - s)) p.1 k * L₂ (T - s) k p.2|
          ≤ ∑ k : Fin n, |(K₁ (T - s) - K₂ (T - s)) p.1 k * L₂ (T - s) k p.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, ‖δ s‖ * B := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (Real.norm_eq_abs _ ▸ norm_le_pi_norm (δ s) (p.1, k))
              ((hB₂ (T - s) hTs k p.2).trans (le_max_right B₁ B₂)) (abs_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) * B * ‖δ s‖ := by simp [mul_comm (‖δ s‖) B, mul_assoc]
    calc |(L₁ (T - s) * (K₁ (T - s) - K₂ (T - s))) p.1 p.2 +
          ((K₁ (T - s) - K₂ (T - s)) * L₂ (T - s)) p.1 p.2|
        ≤ |(L₁ (T - s) * (K₁ (T - s) - K₂ (T - s))) p.1 p.2| +
            |((K₁ (T - s) - K₂ (T - s)) * L₂ (T - s)) p.1 p.2| := abs_add_le _ _
      _ ≤ (n : ℝ) * B * ‖δ s‖ + (n : ℝ) * B * ‖δ s‖ := add_le_add h1 h2
      _ = C_lip * ‖δ s‖ := by simp only [C_lip]; ring
  have hδ0 : δ 0 = 0 := by ext p; simp [δ, hK₁.1, hK₂.1]
  have hint_ineq : ∀ s ∈ Icc 0 T, ‖δ s‖ ≤ 0 + C_lip * ∫ τ in (0 : ℝ)..s, ‖δ τ‖ := by
    intro s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hδ_cont.mono (Icc_subset_Icc_right hs.2))
      (fun τ hτ ↦ hδ_deriv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
      ((hdδ_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    rw [hδ0, sub_zero] at hftc
    rw [zero_add, ← hftc, ← intervalIntegral.integral_const_mul]
    calc ‖∫ τ in (0 : ℝ)..s, dδ τ‖
        ≤ ∫ τ in (0 : ℝ)..s, ‖dδ τ‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ τ in (0 : ℝ)..s, C_lip * ‖δ τ‖ :=
          intervalIntegral.integral_mono_on hs.1
            ((hdδ_cont.norm.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
            (((continuousOn_const.mul hδ_cont.norm).mono
              (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
            fun τ hτ ↦ hbound τ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hδ_cont.norm (by positivity) hint_ineq
  intro t ht
  have hTt : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hle := hgr (T - t) hTt
  rw [zero_mul] at hle
  have hzero : δ (T - t) = 0 := norm_le_zero_iff.mp hle
  ext i j
  have hij := congrFun hzero (i, j)
  simpa only [δ, sub_sub_cancel, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] using hij

/-- **Symmetry of the strong-regime Riccati gain** `K t = (K t)ᵀ` on `[0, T]`. -/
theorem IsStrongRiccatiSol.transpose_eq
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStrongRiccatiSol r chi zeta T K) :
    ∀ t ∈ Icc 0 T, (K t)ᵀ = K t :=
  hK.transpose.unique hK

/-- Matrix `IsSymm` form of strong-regime Riccati symmetry on `[0, T]`. -/
theorem IsStrongRiccatiSol.isSymm
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStrongRiccatiSol r chi zeta T K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (K t).IsSymm :=
  hK.transpose_eq t ht

/-- `h` solves the strong-regime backward feedforward equation on `[0, T]` associated with
Riccati gain `K` and target trajectory `c₁_star`, with terminal condition `h T = 0`. -/
def IsStrongFeedforwardSol
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  h T = 0 ∧ ContinuousOn h (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt h
        (-WithLp.toLp 2
          (((jacobianAtOrigin r)ᵀ - K t * controlGramianMatrix r) *ᵥ WithLp.ofLp (h t) +
            K t *ᵥ (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁_star t) -
              WithLp.ofLp (deriv c₁_star t))))
        (Icc 0 T) t

lemma isStrongFeedforwardSol_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsStrongFeedforwardSol r c₁_star T K h =
      (h T = 0 ∧ ContinuousOn h (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt h
            (-WithLp.toLp 2
              (((jacobianAtOrigin r)ᵀ - K t * controlGramianMatrix r) *ᵥ WithLp.ofLp (h t) +
                K t *ᵥ (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁_star t) -
                  WithLp.ofLp (deriv c₁_star t))))
            (Icc 0 T) t) := by rfl

@[simp, grind =]
lemma isStrongFeedforwardSol_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {h : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsStrongFeedforwardSol r c₁_star T K h ↔
      h T = 0 ∧ ContinuousOn h (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt h
            (-WithLp.toLp 2
              (((jacobianAtOrigin r)ᵀ - K t * controlGramianMatrix r) *ᵥ WithLp.ofLp (h t) +
                K t *ᵥ (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁_star t) -
                  WithLp.ofLp (deriv c₁_star t))))
            (Icc 0 T) t := by rfl

/-- For zero target `c₁_star = 0`, `h = 0` solves `IsStrongFeedforwardSol`. -/
theorem isStrongFeedforwardSol_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStrongFeedforwardSol r (fun _ ↦ 0) T K (fun _ ↦ 0) := by
  refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
  refine (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))).hasDerivWithinAt.congr_deriv ?_
  have hd0 : deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) t = 0 := deriv_const t 0
  simp [hd0]

/-- Affine strong-regime costate `p₁(t) = K(t) (c - c₁*(t)) + h(t)`. -/
noncomputable def strongAffineCostate
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (K t *ᵥ WithLp.ofLp (c - c₁_star t)) + h t

lemma strongAffineCostate_def
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n)) :
    strongAffineCostate c₁_star K h =
      fun t c ↦ WithLp.toLp 2 (K t *ᵥ WithLp.ofLp (c - c₁_star t)) + h t := by rfl

@[simp, grind =]
lemma strongAffineCostate_apply
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    strongAffineCostate c₁_star K h t c =
      WithLp.toLp 2 (K t *ᵥ WithLp.ofLp (c - c₁_star t)) + h t := by rfl

/-- Strong-regime state-feedback control law `u₁(t) = -B₀† (K(t) (c - c₁*(t)) + h(t))`. -/
noncomputable def strongFeedbackControl
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  -((controlJacobianAtOrigin r).adjoint (strongAffineCostate c₁_star K h t c))

lemma strongFeedbackControl_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n)) :
    strongFeedbackControl r c₁_star K h =
      fun t c ↦ -((controlJacobianAtOrigin r).adjoint (strongAffineCostate c₁_star K h t c)) := by
  rfl

@[simp, grind =]
lemma strongFeedbackControl_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n))
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    strongFeedbackControl r c₁_star K h t c =
      -((controlJacobianAtOrigin r).adjoint (strongAffineCostate c₁_star K h t c)) := by rfl

private lemma hasDerivWithinAt_toLp_mulVec {p : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin p) ℝ} {M' : Matrix (Fin p) (Fin p) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin p)} {x' : EuclideanSpace ℝ (Fin p)}
    {S : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' S t) (hx : HasDerivWithinAt x x' S t) :
    HasDerivWithinAt (fun s ↦ WithLp.toLp 2 (M s *ᵥ WithLp.ofLp (x s)))
      (WithLp.toLp 2 (M' *ᵥ WithLp.ofLp (x t) + M t *ᵥ WithLp.ofLp x')) S t := by
  let e := EuclideanSpace.equiv (Fin p) ℝ
  have hx_pi : HasDerivWithinAt (fun s ↦ WithLp.ofLp (x s)) (WithLp.ofLp x') S t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hx
  have hcoord : ∀ i : Fin p,
      HasDerivWithinAt (fun s ↦ (M s *ᵥ WithLp.ofLp (x s)) i)
        ((M' *ᵥ WithLp.ofLp (x t) + M t *ᵥ WithLp.ofLp x') i) S t := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ j : Fin p, M s i j * WithLp.ofLp (x s) j)
        (∑ j : Fin p, (M' i j * WithLp.ofLp (x t) j + M t i j * WithLp.ofLp x' j)) S t :=
      HasDerivWithinAt.fun_sum fun j _ ↦
        (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hM i) j).mul
          (hasDerivWithinAt_pi.mp hx_pi j)
    exact hsum.congr_deriv Finset.sum_add_distrib
  have hpi : HasDerivWithinAt (fun s ↦ M s *ᵥ WithLp.ofLp (x s))
      (M' *ᵥ WithLp.ofLp (x t) + M t *ᵥ WithLp.ofLp x') S t :=
    hasDerivWithinAt_pi.mpr hcoord
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpi

/-- **Affine costate synthesis theorem**: if `K` solves `IsStrongRiccatiSol`, `h` solves
`IsStrongFeedforwardSol`, and `c₁` solves the closed-loop linearized state equation under
`u₁(t) = strongFeedbackControl r c₁_star K h t (c₁ t)`, then `(c₁, p₁, u₁)` with
`p₁(t) = strongAffineCostate c₁_star K h t (c₁ t)` satisfies `IsStrongLinearizedPMP`. -/
theorem isStrongLinearizedPMP_of_riccati_synthesis
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {h c₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc₁_star_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ c₁_star t)
    (hK : IsStrongRiccatiSol r chi zeta T K)
    (hh : IsStrongFeedforwardSol r c₁_star T K h)
    (hc₁ : IsLinearizedStateTrajectory r T c₁₀ c₁
      (fun t ↦ strongFeedbackControl r c₁_star K h t (c₁ t))) :
    IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁
      (fun t ↦ strongAffineCostate c₁_star K h t (c₁ t))
      (fun t ↦ strongFeedbackControl r c₁_star K h t (c₁ t)) := by
  obtain ⟨hc₁_0, hc₁_cont, hc₁_deriv⟩ := isLinearizedStateTrajectory_iff.mp hc₁
  let p₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ strongAffineCostate c₁_star K h t (c₁ t)
  have hc₁_star_cont : ContinuousOn c₁_star (Icc 0 T) :=
    fun t ht ↦ (hc₁_star_diff t ht).continuousAt.continuousWithinAt
  have hp₁_T : p₁ T = chi • (c₁ T - c₁_star T) := by
    simp only [p₁, strongAffineCostate_apply, hK.1, hh.1, add_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp]
  have hp₁_cont : ContinuousOn p₁ (Icc 0 T) := by
    have hmul_cont : ContinuousOn
        (fun t ↦ WithLp.toLp 2 (K t *ᵥ WithLp.ofLp (c₁ t - c₁_star t))) (Icc 0 T) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun j _ ↦
        ((continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp_continuousOn
          ((continuous_apply (A := fun _ : Fin n ↦ Fin n → ℝ) i).comp_continuousOn hK.2.1)).mul
          ((PiLp.continuous_apply 2 _ j).comp_continuousOn (hc₁_cont.sub hc₁_star_cont))
    exact hmul_cont.add hh.2.1
  rw [isStrongLinearizedPMP_iff]
  refine ⟨isLinearizedStateTrajectory_iff.mpr ⟨hc₁_0, hc₁_cont, hc₁_deriv⟩,
    hp₁_T, hp₁_cont, fun t ht ↦ ?_, fun _ _ ↦ rfl⟩
  have he_deriv : HasDerivWithinAt (fun s ↦ c₁ s - c₁_star s)
      (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t)) +
        controlJacobianAtOrigin r (strongFeedbackControl r c₁_star K h t (c₁ t)) -
        deriv c₁_star t) (Icc 0 T) t :=
    (hc₁_deriv t ht).sub (hc₁_star_diff t ht).hasDerivAt.hasDerivWithinAt
  have hKe := hasDerivWithinAt_toLp_mulVec (hK.2.2 t ht) he_deriv
  have hsum := hKe.add (hh.2.2 t ht)
  refine hsum.congr_deriv ?_
  have hBu : controlJacobianAtOrigin r (strongFeedbackControl r c₁_star K h t (c₁ t)) =
      -WithLp.toLp 2 (controlGramianMatrix r *ᵥ WithLp.ofLp (p₁ t)) := by
    rw [strongFeedbackControl_apply, map_neg, toLp_controlGramianMatrix_mulVec]
  rw [hBu]
  let A := jacobianAtOrigin r
  let G := controlGramianMatrix r
  let e : Fin n → ℝ := WithLp.ofLp (c₁ t - c₁_star t)
  have hc₁_split : WithLp.ofLp (c₁ t) = e + WithLp.ofLp (c₁_star t) := by
    ext i; simp [e]
  have hp₁_split : WithLp.ofLp (p₁ t) = K t *ᵥ e + WithLp.ofLp (h t) := by
    simp [p₁, strongAffineCostate_apply, e]
  apply WithLp.ofLp_injective
  change ((-strongRiccatiRHS r zeta (K t)) *ᵥ e +
      K t *ᵥ (A *ᵥ WithLp.ofLp (c₁ t) - G *ᵥ WithLp.ofLp (p₁ t) -
        WithLp.ofLp (deriv c₁_star t))) +
    (-((Aᵀ - K t * G) *ᵥ WithLp.ofLp (h t) +
      K t *ᵥ (A *ᵥ WithLp.ofLp (c₁_star t) - WithLp.ofLp (deriv c₁_star t)))) =
    -(zeta • e + Aᵀ *ᵥ WithLp.ofLp (p₁ t))
  rw [hc₁_split, hp₁_split, strongRiccatiRHS_def]
  simp only [A, G, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- **Global optimality of Riccati-synthesized feedback**: for `χ, ζ, T ≥ 0`, the closed-loop
trajectory generated by `(K, h)` globally minimizes `bolzaObjective c₁_star chi zeta T`. -/
theorem bolzaObjective_le_of_riccati_synthesis
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 ≤ T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {h c₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc₁_star_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ c₁_star t)
    (hK : IsStrongRiccatiSol r chi zeta T K)
    (hh : IsStrongFeedforwardSol r c₁_star T K h)
    (hc₁ : IsLinearizedStateTrajectory r T c₁₀ c₁
      (fun t ↦ strongFeedbackControl r c₁_star K h t (c₁ t)))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsLinearizedStateTrajectory r T c₁₀ c u) (hu : ContinuousOn u (Icc 0 T)) :
    bolzaObjective c₁_star chi zeta T c₁
        (fun t ↦ strongFeedbackControl r c₁_star K h t (c₁ t)) ≤
      bolzaObjective c₁_star chi zeta T c u :=
  (isStrongLinearizedPMP_of_riccati_synthesis hc₁_star_diff hK hh hc₁).bolzaObjective_le
    hchi hzeta hT (fun t ht ↦ (hc₁_star_diff t ht).continuousAt.continuousWithinAt) htraj hu

end RiccatiSynthesis

/-! ### Part 5: Critical-to-Stable Mode Coupling in Eq. (39) and Concrete `2 × 2` Witness -/

section ModeCoupling

variable {n m : ℕ}

/-- **Mode-coupling identity at terminal time `t = T` (`K T = χ I`)**: the quadratic Riccati term
`-K(T) G K(T)` pairs left eigenmodes `w_s, w_c` as `-χ² ⟪B₀† w_s, B₀† w_c⟫`, which is nonzero iff
`χ ≠ 0` and `⟪B₀† w_s, B₀† w_c⟫ ≠ 0`. -/
theorem strongRiccati_terminal_quad_mode_coupling
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStrongRiccatiSol r chi zeta T K)
    (w_s w_c : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp w_s ⬝ᵥ ((-(K T * controlGramianMatrix r * K T)) *ᵥ WithLp.ofLp w_c) =
        -chi ^ 2 * inner ℝ ((controlJacobianAtOrigin r).adjoint w_s)
          ((controlJacobianAtOrigin r).adjoint w_c) ∧
      (WithLp.ofLp w_s ⬝ᵥ ((-(K T * controlGramianMatrix r * K T)) *ᵥ WithLp.ofLp w_c) ≠ 0 ↔
        chi ≠ 0 ∧
          inner ℝ ((controlJacobianAtOrigin r).adjoint w_s)
            ((controlJacobianAtOrigin r).adjoint w_c) ≠ 0) := by
  have hid : WithLp.ofLp w_s ⬝ᵥ ((-(K T * controlGramianMatrix r * K T)) *ᵥ WithLp.ofLp w_c) =
      -chi ^ 2 * inner ℝ ((controlJacobianAtOrigin r).adjoint w_s)
        ((controlJacobianAtOrigin r).adjoint w_c) := by
    rw [hK.1]
    have hmat : -((chi • (1 : Matrix (Fin n) (Fin n) ℝ)) * controlGramianMatrix r *
        (chi • (1 : Matrix (Fin n) (Fin n) ℝ))) = -(chi ^ 2) • controlGramianMatrix r := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq,
        neg_smul]
    rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hdot : WithLp.ofLp w_s ⬝ᵥ (controlGramianMatrix r *ᵥ WithLp.ofLp w_c) =
        inner ℝ w_s (WithLp.toLp 2 (controlGramianMatrix r *ᵥ WithLp.ofLp w_c)) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, toLp_controlGramianMatrix_mulVec,
      ← ContinuousLinearMap.adjoint_inner_left (controlJacobianAtOrigin r)]
  refine ⟨hid, ?_⟩
  rw [hid, neg_mul, neg_ne_zero, mul_ne_zero_iff, ne_eq, sq_eq_zero_iff]

/-- Full off-diagonal Riccati generator coupling at `t = T` between orthogonal critical and stable
right modes `v_c, v_s` (`A₀ v_c = 0`, `A₀ v_s = λ_s v_s`, `⟪v_s, v_c⟫ = 0`). -/
theorem strongRiccatiRHS_terminal_eigenvector_coupling
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T lam_s : ℝ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStrongRiccatiSol r chi zeta T K)
    {v_s v_c : EuclideanSpace ℝ (Fin n)}
    (hvc : jacobianAtOrigin r *ᵥ WithLp.ofLp v_c = 0)
    (hvs : jacobianAtOrigin r *ᵥ WithLp.ofLp v_s = lam_s • WithLp.ofLp v_s)
    (horth : inner ℝ v_s v_c = 0) :
    WithLp.ofLp v_s ⬝ᵥ (strongRiccatiRHS r zeta (K T) *ᵥ WithLp.ofLp v_c) =
      -chi ^ 2 * inner ℝ ((controlJacobianAtOrigin r).adjoint v_s)
        ((controlJacobianAtOrigin r).adjoint v_c) := by
  have hdot_orth : WithLp.ofLp v_s ⬝ᵥ WithLp.ofLp v_c = 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      horth
  have hquad := (strongRiccati_terminal_quad_mode_coupling hK v_s v_c).1
  rw [strongRiccatiRHS_def]
  have hsplit : ((jacobianAtOrigin r)ᵀ * K T + K T * jacobianAtOrigin r -
      K T * controlGramianMatrix r * K T + zeta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      WithLp.ofLp v_c =
      ((jacobianAtOrigin r)ᵀ * K T) *ᵥ WithLp.ofLp v_c +
        (K T * jacobianAtOrigin r) *ᵥ WithLp.ofLp v_c +
        (-(K T * controlGramianMatrix r * K T)) *ᵥ WithLp.ofLp v_c +
        (zeta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp v_c := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec]
    abel
  rw [hsplit, dotProduct_add, dotProduct_add, dotProduct_add, hquad]
  have h1 : WithLp.ofLp v_s ⬝ᵥ (((jacobianAtOrigin r)ᵀ * K T) *ᵥ WithLp.ofLp v_c) = 0 := by
    rw [hK.1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hvs, smul_dotProduct, hdot_orth,
      smul_zero, smul_zero]
  have h2 : WithLp.ofLp v_s ⬝ᵥ ((K T * jacobianAtOrigin r) *ᵥ WithLp.ofLp v_c) = 0 := by
    rw [← Matrix.mulVec_mulVec, hvc, Matrix.mulVec_zero, dotProduct_zero]
  have h3 :
      WithLp.ofLp v_s ⬝ᵥ ((zeta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp v_c) = 0 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hdot_orth, smul_zero]
  rw [h1, h2, h3]
  ring

/-- Concrete `2 × 2` critical-stable pitchfork control system `dc₀/dt = ε c₀ - c₀³ + u₀`,
`dc₁/dt = -c₁ + u₀` witnessing non-decoupling of critical and stable modes in Eq. (39). -/
noncomputable def strongModeCouplingVecField
    (c : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (eps : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[eps * c 0 - (c 0) ^ 3 + u 0, -c 1 + u 0]

lemma strongModeCouplingVecField_apply
    (c : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (eps : ℝ) :
    strongModeCouplingVecField c u eps = !₂[eps * c 0 - (c 0) ^ 3 + u 0, -c 1 + u 0] := by rfl

private lemma hasFDerivAt_strongModeCouplingVecField_state
    (c₀ : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 1)) (eps₀ : ℝ) :
    HasFDerivAt (fun c ↦ strongModeCouplingVecField c u₀ eps₀)
      (Matrix.toEuclideanLin !![eps₀ - 3 * (c₀ 0) ^ 2, 0; 0, -1]).toContinuousLinearMap c₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[u₀ 0, u₀ 0]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin !![eps₀, 0; 0, -1]).toContinuousLinearMap
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hcoord0 : ∀ c : EuclideanSpace ℝ (Fin 2), coord0 c = c 0 := fun c ↦ by
    simp [coord0, e₀, PiLp.inner_apply]
  have heq : (fun c ↦ strongModeCouplingVecField c u₀ eps₀) =
      fun c ↦ A c + b - (coord0 c) ^ 3 • e₀ := by
    ext c i; rw [hcoord0]
    fin_cases i
    · simp [strongModeCouplingVecField, A, b, e₀, Matrix.toLpLin_apply, dotProduct]; ring
    · simp [strongModeCouplingVecField, A, b, e₀, Matrix.toLpLin_apply, dotProduct]
  rw [heq]
  have hc3 : HasFDerivAt (fun c ↦ (coord0 c) ^ 3 • e₀)
      (((3 * (c₀ 0) ^ 2) • coord0).smulRight e₀) c₀ := by
    have hpow : HasFDerivAt (fun c ↦ (coord0 c) ^ 3) ((3 * (c₀ 0) ^ 2) • coord0) c₀ :=
      (coord0.hasFDerivAt.pow 3).congr_fderiv (by
        ext x
        rw [smul_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
          hcoord0])
    exact hpow.smul_const e₀
  refine ((A.hasFDerivAt.add_const b).sub hc3).congr_fderiv ?_
  ext x i
  fin_cases i
  · simp [A, coord0, hcoord0, e₀, Matrix.toLpLin_apply, dotProduct]; ring
  · simp [A, coord0, hcoord0, e₀, Matrix.toLpLin_apply, dotProduct]

/-- Non-vacuity and mode-coupling witness on `strongModeCouplingVecField`: the system satisfies
`IsCriticalJacobian` and `IsCriticalControllable` with critical mode `w_c = !₂[1, 0]` and stable
mode `w_s = !₂[0, 1]` (`λ_s = -1 < 0`), while `controlGramianMatrix = !![1, 1; 1, 1]` produces a
strictly nonzero critical-stable coupling `-χ²` in Eq. (39) for every `χ ≠ 0`. -/
theorem strongModeCouplingVecField_couples_modes :
    let v_c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let w_s : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    IsCriticalJacobian strongModeCouplingVecField (fun _ ↦ 0) v_c v_c ∧
      IsCriticalControllable strongModeCouplingVecField v_c ∧
      WithLp.ofLp w_s ᵥ* jacobianAtOrigin strongModeCouplingVecField = -WithLp.ofLp w_s ∧
      inner ℝ w_s v_c = 0 ∧
      controlGramianMatrix strongModeCouplingVecField = !![1, 1; 1, 1] ∧
      ∀ chi zeta : ℝ, chi ≠ 0 →
        WithLp.ofLp w_s ⬝ᵥ
          (strongRiccatiRHS strongModeCouplingVecField zeta (chi • 1) *ᵥ WithLp.ofLp v_c) =
            -chi ^ 2 ∧
        WithLp.ofLp w_s ⬝ᵥ
          (strongRiccatiRHS strongModeCouplingVecField zeta (chi • 1) *ᵥ WithLp.ofLp v_c) ≠ 0 := by
  intro v_c w_s
  have hJ : jacobianAtOrigin strongModeCouplingVecField = !![0, 0; 0, -1] := by
    have hf := (hasFDerivAt_strongModeCouplingVecField_state 0 0 0).fderiv
    ext i j
    rw [jacobianAtOrigin_def, jacobianAt_def]
    simp only [hf, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    have hlin : ((Matrix.toEuclideanLin !![(0 : ℝ), 0; 0, -1]).toContinuousLinearMap :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        Matrix.toEuclideanLin !![0, 0; 0, -1] := rfl
    rw [hlin, Matrix.toEuclideanLin.symm_apply_apply]
  have hB : controlJacobianAtOrigin strongModeCouplingVecField =
      (EuclideanSpace.proj (0 : Fin 1) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).smulRight !₂[(1 : ℝ), 1] := by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 1) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).smulRight !₂[(1 : ℝ), 1]
    have heq : (fun u ↦ strongModeCouplingVecField 0 u 0) = L := by
      ext u i; fin_cases i <;> simp [strongModeCouplingVecField, L]
    rw [controlJacobianAtOrigin_def, heq, L.fderiv]
  have hcross : HasDerivAt
      (fun eps ↦ fderiv ℝ (fun c ↦ strongModeCouplingVecField c 0 eps) 0)
      (Matrix.toEuclideanLin !![(1 : ℝ), 0; 0, 0]).toContinuousLinearMap 0 := by
    have hfn : (fun eps ↦ fderiv ℝ (fun c ↦ strongModeCouplingVecField c 0 eps) 0) =
        fun eps ↦ eps • (Matrix.toEuclideanLin !![(1 : ℝ), 0; 0, 0]).toContinuousLinearMap +
          (Matrix.toEuclideanLin !![(0 : ℝ), 0; 0, -1]).toContinuousLinearMap := by
      ext eps x i
      rw [(hasFDerivAt_strongModeCouplingVecField_state 0 0 eps).fderiv]
      fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct]
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const _).add_const _).congr_deriv (by rw [one_smul])
  have hcrit : IsCriticalJacobian strongModeCouplingVecField (fun _ ↦ 0) v_c v_c := by
    refine ⟨rfl, Eventually.of_forall fun eps ↦ by ext i; fin_cases i <;>
        simp [strongModeCouplingVecField],
      differentiableAt_const 0,
      (hasFDerivAt_strongModeCouplingVecField_state 0 0 0).differentiableAt,
      hcross.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [v_c]
    · rw [PiLp.inner_apply]; simp [v_c]
    · rw [hJ]; ext i; fin_cases i <;> simp [v_c, Matrix.mulVec, dotProduct]
    · rw [hJ]; ext i; fin_cases i <;> simp [v_c, Matrix.vecMul, dotProduct]
    · rw [crossingJacobianDeriv_mulVec, hcross.deriv]
      simp [v_c, Matrix.toLpLin_apply, dotProduct]
    · refine ⟨![0, -1], ![![1, 0], ![0, 1]], ![![1, 0], ![0, 1]], rfl,
        by ext i; fin_cases i <;> simp [v_c], by ext i; fin_cases i <;> simp [v_c],
        ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro k; rw [EuclideanSpace.norm_eq]; fin_cases k <;> simp
      · intro j k; fin_cases j <;> fin_cases k <;> simp [dotProduct]
      · intro k; rw [hJ]; fin_cases k <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · intro k; rw [hJ]; fin_cases k <;> ext i <;> fin_cases i <;> simp [Matrix.vecMul, dotProduct]
      · intro k hk; fin_cases k
        · exact absurd rfl hk
        · norm_num
  have hG : controlGramianMatrix strongModeCouplingVecField = !![1, 1; 1, 1] := by
    ext i j
    rw [controlGramianMatrix_apply, hB]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  have hctrl : IsCriticalControllable strongModeCouplingVecField v_c := by
    rw [isCriticalControllable_iff_criticalControlCoupling_pos, criticalControlCoupling_eq_sum, hB]
    simp [v_c, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hws : WithLp.ofLp w_s ᵥ* jacobianAtOrigin strongModeCouplingVecField = -WithLp.ofLp w_s := by
    rw [hJ]; ext i; fin_cases i <;> simp [w_s, Matrix.vecMul, dotProduct]
  have horth : inner ℝ w_s v_c = 0 := by simp [w_s, v_c, PiLp.inner_apply]
  refine ⟨hcrit, hctrl, hws, horth, hG, fun chi zeta hchi ↦ ?_⟩
  have hval : WithLp.ofLp w_s ⬝ᵥ
      (strongRiccatiRHS strongModeCouplingVecField zeta (chi • 1) *ᵥ WithLp.ofLp v_c) =
      -chi ^ 2 := by
    rw [strongRiccatiRHS_def, hJ, hG]
    have hT : (!![(0 : ℝ), 0; 0, -1])ᵀ = !![0, 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp [w_s, v_c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  exact ⟨hval, hval ▸ neg_ne_zero.mpr (pow_ne_zero 2 hchi)⟩

end ModeCoupling

end Papers.arxiv_2607_16188
