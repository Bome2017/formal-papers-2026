module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03061.Defs
public import TauCeti.Analysis.Matrix.Polar.Symplectic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Gelfand–Lidskii Polar Decomposition and Smooth Coordinates (Section 8)

This module formalizes the Gelfand–Lidskii right polar decomposition of invertible and symplectic
matrices (`Theorem \ref{thmGL1}`, Section 8) from Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms:

* Right polar decomposition `glPolarPos` ($Q(N) = \sqrt{N^t N}$) and `glPolarOrth`
  ($P(N) = N Q(N)^{-1}$), uniqueness (`existsUnique_glPolar_decomposition`), and smoothness
  (`contDiffOn_glPolarPos`, `contDiffOn_glPolarOrth`, `contDiffOn_glPolarLog`).
* Symplectic closure (`glPolarPos_mem_symplecticGroup`, `glPolarOrth_mem_symplecticGroup`),
  unitary polar retraction `glPolarRetract` ($\Pi : \mathrm{Sp}(2n, \mathbb{R}) \to U(n)$),
  symmetric anticommuting logarithm `glPolarLog` ($A(M) = \log Q(M)$) with blocks
  `glPolarLogBlock₁`, `glPolarLogBlock₂`, and coordinate homeomorphism `glPolarHomeomorph` onto
  $U(n) \times \mathbb{R}^{n(n+1)/2} \times \mathbb{R}^{n(n+1)/2}$.
* Ambient `C^k` (`k : ℕ∞ω`, including `C^∞`) smoothness in both directions
  (`contDiffOn_glPolarCoords`, `contDiff_glPolarInvCoords`, `contDiff_glPolarHomeomorph_iff`,
  `contDiff_glPolarRetract_of_contDiff`, `contDiff_glPolarLog_of_contDiff`) and entrywise
  coordinate transfer lemmas, together with the symmetric-dimension erratum witness
  `not_injective_symplectic_to_wrong_symm_dim_fin_one`.

For the manifold diffeomorphism formulation (`glPolarDiffeomorph`) see
`Papers.arxiv_2609_03061.GelfandLidskiiManifold`, and for Section 9 Hamiltonian ODEs and trace
formulas see `Papers.arxiv_2609_03061.GelfandLidskiiTrace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Matrix NormedSpace Set
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator Topology

/-- Local `L²`-operator `NormedAlgebra ℝ` instance for real matrices. -/
local instance instL2OpNormedAlgebraRealGL {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

/-- Local `L²`-operator `NormedAlgebra ℝ` instance for complex matrices. -/
local instance instL2OpNormedAlgebraComplexGL {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal

private def mkCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    E →L[ℝ] F := LinearMap.toContinuousLinearMap f

private theorem contDiffAt_inv_l2Op {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ∞ω} {A : Matrix m m ℝ} (hA : IsUnit A) :
    ContDiffAt ℝ k (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) A := by
  obtain ⟨u, rfl⟩ := hA
  exact (funext nonsing_inv_eq_ringInverse : (Inv.inv : Matrix m m ℝ → _) = Ring.inverse) ▸
    contDiffAt_ringInverse (n := k) ℝ u

private theorem isOpen_isUnit_det {m : Type*} [Fintype m] [DecidableEq m] :
    IsOpen {N : Matrix m m ℝ | IsUnit N.det} := by
  have heq : {N : Matrix m m ℝ | IsUnit N.det} = Matrix.det ⁻¹' {(0 : ℝ)}ᶜ := by
    ext N; simp [isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage
    (continuous_id : Continuous (id : Matrix m m ℝ → Matrix m m ℝ)).matrix_det

/-! ### Right polar decomposition of invertible matrices -/

section RightPolar

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The positive semidefinite right polar factor $Q(N) = \sqrt{N^t N}$ of a real square matrix. -/
def glPolarPos (N : Matrix m m ℝ) : Matrix m m ℝ := CFC.sqrt (Nᵀ * N)

/-- The orthogonal right polar factor $P(N) = N Q(N)^{-1}$ of a real square matrix. -/
def glPolarOrth (N : Matrix m m ℝ) : Matrix m m ℝ := N * (glPolarPos N)⁻¹

theorem glPolarPos_def (N : Matrix m m ℝ) : glPolarPos N = CFC.sqrt (Nᵀ * N) := by rfl
theorem glPolarOrth_def (N : Matrix m m ℝ) : glPolarOrth N = N * (glPolarPos N)⁻¹ := by rfl

omit [Fintype m] [DecidableEq m] in
private theorem transpose_mul_self_eq_mul_star_transpose [Fintype m] (N : Matrix m m ℝ) :
    Nᵀ * N = Nᵀ * star Nᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]

/-- For an invertible real matrix `N`, `glPolarPos N` is positive definite. -/
theorem posDef_glPolarPos {N : Matrix m m ℝ} (hN : N.det ≠ 0) : (glPolarPos N).PosDef := by
  obtain ⟨A, hA⟩ : IsUnit Nᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
  rw [glPolarPos_def, transpose_mul_self_eq_mul_star_transpose, ← hA]
  exact Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A

/-- For any real square matrix `N`, `glPolarPos N` is symmetric. -/
theorem isSymm_glPolarPos (N : Matrix m m ℝ) : (glPolarPos N).IsSymm := by
  rw [glPolarPos_def]
  simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Nᵀ * N))).isHermitian

/-- For an invertible real matrix `N`, `glPolarOrth N` is orthogonal. -/
theorem glPolarOrth_mem_orthogonalGroup {N : Matrix m m ℝ} (hN : N.det ≠ 0) :
    glPolarOrth N ∈ Matrix.orthogonalGroup m ℝ := by
  have hQunit : IsUnit (glPolarPos N).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_glPolarPos hN).isUnit
  have hQinvT : ((glPolarPos N)⁻¹)ᵀ = (glPolarPos N)⁻¹ := by
    rw [transpose_nonsing_inv, isSymm_glPolarPos N]
  have hQsq : glPolarPos N * glPolarPos N = Nᵀ * N := by
    rw [glPolarPos_def, transpose_mul_self_eq_mul_star_transpose]
    exact CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg Nᵀ)
  rw [mem_orthogonalGroup_iff']
  simp only [glPolarOrth_def, transpose_mul, hQinvT, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Nᵀ, ← hQsq, Matrix.mul_assoc (glPolarPos N), mul_nonsing_inv _ hQunit,
    mul_one, nonsing_inv_mul _ hQunit]

/-- The right polar factors multiply to `N` whenever `det N ≠ 0`. -/
theorem glPolarOrth_mul_glPolarPos {N : Matrix m m ℝ} (hN : N.det ≠ 0) :
    glPolarOrth N * glPolarPos N = N := by
  rw [glPolarOrth_def, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (posDef_glPolarPos hN).isUnit), mul_one]

/-- Existence and uniqueness of the right polar decomposition `N = P * Q` of a nonsingular real
matrix `N` into an orthogonal matrix `P` and a positive definite matrix `Q`. -/
theorem existsUnique_glPolar_decomposition {N : Matrix m m ℝ} (hN : N.det ≠ 0) :
    ∃! PQ : Matrix m m ℝ × Matrix m m ℝ,
      PQ.1 ∈ Matrix.orthogonalGroup m ℝ ∧ PQ.2.PosDef ∧ PQ.1 * PQ.2 = N := by
  refine ⟨(glPolarOrth N, glPolarPos N),
    ⟨glPolarOrth_mem_orthogonalGroup hN, posDef_glPolarPos hN, glPolarOrth_mul_glPolarPos hN⟩, ?_⟩
  rintro ⟨P', Q'⟩ ⟨hP', hQ', hmul⟩; dsimp only at hP' hQ' hmul
  have hQT : Q'ᵀ = Q' := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ'.1
  have hQsq : Q' * Q' = Nᵀ * N := by
    rw [← hmul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P'ᵀ,
      (mem_orthogonalGroup_iff' m ℝ).1 hP', one_mul, hQT]
  have hQeq : Q' = glPolarPos N :=
    (CFC.sqrt_unique hQsq (nonneg_iff_posSemidef.2 hQ'.posSemidef)).symm
  have hQunit : IsUnit (glPolarPos N).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_glPolarPos hN).isUnit
  have hPeq : P' = glPolarOrth N := by
    calc P' = P' * (glPolarPos N * (glPolarPos N)⁻¹) := by rw [mul_nonsing_inv _ hQunit, mul_one]
      _ = (P' * Q') * (glPolarPos N)⁻¹ := by rw [← hQeq, Matrix.mul_assoc]
      _ = glPolarOrth N := by rw [hmul, glPolarOrth_def]
  exact Prod.ext hPeq hQeq

/-- Smoothness of `glPolarPos` on `{N | IsUnit N.det}`. -/
theorem contDiffOn_glPolarPos {k : ℕ∞ω} :
    ContDiffOn ℝ k (glPolarPos (m := m)) {N : Matrix m m ℝ | IsUnit N.det} := by
  have ht := (mkCLM (E := Matrix m m ℝ) (F := Matrix m m ℝ)
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }).contDiff (n := k)
  refine (Matrix.contDiffOn_sqrt (n := m) (𝕜 := ℝ) (k := k)).comp
    (ht.mul contDiff_id).contDiffOn fun N hN ↦ ?_
  obtain ⟨A, hA⟩ : IsUnit Nᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose]
  change (Nᵀ * N).PosDef
  rw [transpose_mul_self_eq_mul_star_transpose, ← hA]
  exact isStrictlyPositive_iff_posDef.1 (Units.isStrictlyPositive_mul_star A)

/-- Smoothness of `glPolarOrth` on `{N | IsUnit N.det}`. -/
theorem contDiffOn_glPolarOrth {k : ℕ∞ω} :
    ContDiffOn ℝ k (glPolarOrth (m := m)) {N : Matrix m m ℝ | IsUnit N.det} := by
  have hinv_on : ContDiffOn ℝ k (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) {A | IsUnit A} :=
    fun _ hA ↦ (contDiffAt_inv_l2Op hA).contDiffWithinAt
  have hinv : ContDiffOn ℝ k (fun N : Matrix m m ℝ ↦ (glPolarPos N)⁻¹)
      {N : Matrix m m ℝ | IsUnit N.det} :=
    hinv_on.comp contDiffOn_glPolarPos
      fun _ hN ↦ (posDef_glPolarPos (isUnit_iff_ne_zero.1 hN)).isUnit
  exact contDiff_id.contDiffOn.mul hinv

end RightPolar

/-! ### Symplectic polar retraction, anticommuting logarithm, and smooth coordinates -/

section SymplecticPolar

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `M ∈ Sp(2n, ℝ)`, the positive right polar factor `glPolarPos M.1` is symplectic. -/
theorem glPolarPos_mem_symplecticGroup (M : Matrix.symplecticGroup n ℝ) :
    glPolarPos M.1 ∈ Matrix.symplecticGroup n ℝ := by
  rw [glPolarPos_def, transpose_mul_self_eq_mul_star_transpose]
  exact SymplecticGroup.sqrt_mul_star_mem (SymplecticGroup.transpose_mem M.2)

/-- For `M ∈ Sp(2n, ℝ)`, the orthogonal right polar factor `glPolarOrth M.1` is symplectic. -/
theorem glPolarOrth_mem_symplecticGroup (M : Matrix.symplecticGroup n ℝ) :
    glPolarOrth M.1 ∈ Matrix.symplecticGroup n ℝ := by
  let Qs : Matrix.symplecticGroup n ℝ := ⟨glPolarPos M.1, glPolarPos_mem_symplecticGroup M⟩
  have hQinv : (Qs⁻¹ : Matrix.symplecticGroup n ℝ).1 = (glPolarPos M.1)⁻¹ :=
    (Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel Qs))).symm
  rw [glPolarOrth_def, ← hQinv]; exact (M * Qs⁻¹).2

/-- The Gelfand–Lidskii unitary polar retraction $\Pi : \mathrm{Sp}(2n, \mathbb{R}) \to U(n)$. -/
def glPolarRetract (M : Matrix.symplecticGroup n ℝ) : Matrix.unitaryGroup n ℂ :=
  (mem_range_unitaryInclusion_iff (M := ⟨glPolarOrth M.1, glPolarOrth_mem_symplecticGroup M⟩)).2
    (glPolarOrth_mem_orthogonalGroup (SymplecticGroup.symplectic_det M.2).ne_zero) |>.choose

/-- Image of `glPolarRetract M` under `unitaryInclusion` equals `glPolarOrth M.1`. -/
theorem unitaryInclusion_glPolarRetract (M : Matrix.symplecticGroup n ℝ) :
    (unitaryInclusion (glPolarRetract M)).1 = glPolarOrth M.1 :=
  congrArg Subtype.val <|
    (mem_range_unitaryInclusion_iff (M := ⟨glPolarOrth M.1, glPolarOrth_mem_symplecticGroup M⟩)).2
      (glPolarOrth_mem_orthogonalGroup (SymplecticGroup.symplectic_det M.2).ne_zero) |>.choose_spec

@[simp]
theorem realify_glPolarRetract (M : Matrix.symplecticGroup n ℝ) :
    (glPolarRetract M : Matrix n n ℂ).realify = glPolarOrth M.1 :=
  (coe_unitaryInclusion (glPolarRetract M)).symm.trans (unitaryInclusion_glPolarRetract M)

/-- Existence and uniqueness of $\Pi(M) \in U(n)$ with $K(\Pi(M)) = P(M)$. -/
theorem existsUnique_unitaryInclusion_eq_glPolarOrth (M : Matrix.symplecticGroup n ℝ) :
    ∃! U : Matrix.unitaryGroup n ℂ, (unitaryInclusion U).1 = glPolarOrth M.1 :=
  ⟨glPolarRetract M, unitaryInclusion_glPolarRetract M, fun _ hU ↦
    unitaryInclusion_injective (Subtype.ext (hU.trans (unitaryInclusion_glPolarRetract M).symm))⟩

@[simp]
theorem glPolarRetract_unitaryInclusion (U : Matrix.unitaryGroup n ℂ) :
    glPolarRetract (unitaryInclusion U) = U := by
  apply unitaryInclusion_injective; refine Subtype.ext ?_
  have hO := (mem_range_unitaryInclusion_iff (M := unitaryInclusion U)).1 ⟨U, rfl⟩
  rw [unitaryInclusion_glPolarRetract, glPolarOrth_def, glPolarPos_def,
    (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1 hO, CFC.sqrt_one, inv_one, mul_one]

/-- The symmetric logarithm $A(M) = \log Q(M)$ of `glPolarPos M.1`. -/
def glPolarLog (M : Matrix.symplecticGroup n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  cfc Real.log (glPolarPos M.1)

/-- The upper-left $n \times n$ block $a_1(M)$ of `glPolarLog M`. -/
def glPolarLogBlock₁ (M : Matrix.symplecticGroup n ℝ) : Matrix n n ℝ := (glPolarLog M).toBlocks₁₁

/-- The upper-right $n \times n$ block $a_2(M)$ of `glPolarLog M`. -/
def glPolarLogBlock₂ (M : Matrix.symplecticGroup n ℝ) : Matrix n n ℝ := (glPolarLog M).toBlocks₁₂

theorem glPolarLog_def (M : Matrix.symplecticGroup n ℝ) :
    glPolarLog M = cfc Real.log (glPolarPos M.1) := by rfl
theorem glPolarLogBlock₁_def (M : Matrix.symplecticGroup n ℝ) :
    glPolarLogBlock₁ M = (glPolarLog M).toBlocks₁₁ := by rfl
theorem glPolarLogBlock₂_def (M : Matrix.symplecticGroup n ℝ) :
    glPolarLogBlock₂ M = (glPolarLog M).toBlocks₁₂ := by rfl

/-- Smoothness of `N ↦ cfc Real.log (glPolarPos N)` on `{N | IsUnit N.det}`. -/
theorem contDiffOn_glPolarLog {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun N : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ cfc Real.log (glPolarPos N))
      {N | IsUnit N.det} :=
  (Matrix.contDiffOn_cfc_log (n := n ⊕ n) (𝕜 := ℝ) (k := k)).comp
    (contDiffOn_glPolarPos (m := n ⊕ n) (k := k))
    fun _ hN ↦ posDef_glPolarPos (isUnit_iff_ne_zero.1 hN)

@[simp]
theorem exp_glPolarLog (M : Matrix.symplecticGroup n ℝ) :
    NormedSpace.exp (glPolarLog M) = glPolarPos M.1 :=
  (posDef_glPolarPos (SymplecticGroup.symplectic_det M.2).ne_zero).exp_cfc_log

theorem isSymm_glPolarLog (M : Matrix.symplecticGroup n ℝ) : (glPolarLog M).IsSymm := by
  rw [glPolarLog_def]
  simpa [IsSymm, IsHermitian, isSelfAdjoint_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using
    (cfc_predicate Real.log (glPolarPos M.1) : IsSelfAdjoint _)

/-- Uniqueness of `glPolarLog M` among real symmetric matrices exponentiating to `glPolarPos`. -/
theorem existsUnique_symm_exp_eq_glPolarPos (M : Matrix.symplecticGroup n ℝ) :
    ∃! A : Matrix (n ⊕ n) (n ⊕ n) ℝ, A.IsSymm ∧ NormedSpace.exp A = glPolarPos M.1 := by
  refine ⟨glPolarLog M, ⟨isSymm_glPolarLog M, exp_glPolarLog M⟩, fun A ⟨hAsymm, hAexp⟩ ↦ ?_⟩
  have hAherm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hAsymm.eq
  rw [glPolarLog_def, ← hAexp, hAherm.cfc_log_exp]

/-- Right polar decomposition $M = K(\Pi(M)) e^{A(M)}$ for $M \in \mathrm{Sp}(2n, \mathbb{R})$. -/
theorem mul_exp_glPolarLog (M : Matrix.symplecticGroup n ℝ) :
    (unitaryInclusion (glPolarRetract M)).1 * NormedSpace.exp (glPolarLog M) = M.1 := by
  rw [unitaryInclusion_glPolarRetract, exp_glPolarLog]
  exact glPolarOrth_mul_glPolarPos (SymplecticGroup.symplectic_det M.2).ne_zero

/-- Anticommutation $J A(M) = -A(M) J$ of `glPolarLog M` with `symplecticJ`. -/
theorem symplecticJ_mul_glPolarLog (M : Matrix.symplecticGroup n ℝ) :
    symplecticJ n ℝ * glPolarLog M = -(glPolarLog M * symplecticJ n ℝ) := by
  set Q := glPolarPos M.1
  have hQpos : Q.PosDef := posDef_glPolarPos (SymplecticGroup.symplectic_det M.2).ne_zero
  have hJconj : Matrix.J n ℝ * Q * (Matrix.J n ℝ)⁻¹ = Q⁻¹ := by
    have hr := SymplecticGroup.rpow_neg_eq_J_conj_rpow (glPolarPos_mem_symplecticGroup M) 1
    rw [CFC.rpow_one Q hQpos.posSemidef.nonneg] at hr
    have hmul : Q * Q ^ (-1 : ℝ) = 1 := by
      nth_rw 1 [← CFC.rpow_one Q hQpos.posSemidef.nonneg]
      exact CFC.rpow_mul_rpow_neg 1 (isStrictlyPositive_iff_posDef.2 hQpos)
    rwa [← (Matrix.inv_eq_right_inv hmul).symm, eq_comm]
  set A := glPolarLog M
  let B := Matrix.J n ℝ * (-A) * (Matrix.J n ℝ)⁻¹
  have hAsymm : A.IsSymm := isSymm_glPolarLog M
  have hBherm : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; dsimp [B]
    rw [Matrix.J_inv, transpose_mul, transpose_mul, transpose_neg, transpose_neg,
      Matrix.J_transpose, hAsymm.eq]; simp [Matrix.mul_assoc]
  have hexpB : NormedSpace.exp B = Q := by
    dsimp [B]; rw [Matrix.exp_conj _ _ (Matrix.isUnit_J n ℝ), Matrix.exp_neg, exp_glPolarLog,
      ← hJconj]
    calc Matrix.J n ℝ * (Matrix.J n ℝ * Q * (Matrix.J n ℝ)⁻¹) * (Matrix.J n ℝ)⁻¹
        = (Matrix.J n ℝ * Matrix.J n ℝ) * Q * ((Matrix.J n ℝ)⁻¹ * (Matrix.J n ℝ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [Matrix.J_inv, neg_mul_neg, Matrix.J_squared]; simp
  have hBA : B = A := by rw [← hBherm.cfc_log_exp, hexpB, ← glPolarLog_def]
  have hJA : Matrix.J n ℝ * (-A) = A * Matrix.J n ℝ :=
    ((Matrix.eq_J_conj_iff_mul_J_eq A (-A)).1 hBA.symm).symm
  rw [symplecticJ_eq_neg_J]
  calc (-Matrix.J n ℝ) * A = Matrix.J n ℝ * (-A) := by simp
    _ = A * Matrix.J n ℝ := hJA
    _ = -(A * (-Matrix.J n ℝ)) := by simp

/-- Block form `glPolarLog M = fromBlocks a₁ a₂ a₂ (-a₁)` with symmetric `a₁, a₂`. -/
theorem glPolarLog_eq_fromBlocks (M : Matrix.symplecticGroup n ℝ) :
    (glPolarLogBlock₁ M).IsSymm ∧ (glPolarLogBlock₂ M).IsSymm ∧
      glPolarLog M = Matrix.fromBlocks (glPolarLogBlock₁ M) (glPolarLogBlock₂ M)
        (glPolarLogBlock₂ M) (-glPolarLogBlock₁ M) := by
  set A := glPolarLog M
  have hfb := A.fromBlocks_toBlocks.symm
  have hAsymm : A.IsSymm := isSymm_glPolarLog M; rw [hfb] at hAsymm
  obtain ⟨h1, h21_eq, _, _⟩ := isSymm_fromBlocks_iff.1 hAsymm
  have hanti_fb : (-Matrix.J n ℝ) * fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ =
      -(fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ * (-Matrix.J n ℝ)) := by
    rw [← symplecticJ_eq_neg_J, ← hfb]; exact symplecticJ_mul_glPolarLog M
  simp only [Matrix.J, fromBlocks_neg, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, neg_zero, zero_add, add_zero,
    neg_neg] at hanti_fb
  obtain ⟨h21, h22, _, _⟩ := fromBlocks_inj.1 hanti_fb
  exact ⟨by rw [glPolarLogBlock₁_def]; exact h1,
    by rw [glPolarLogBlock₂_def]; exact h21_eq.trans h21,
    by rw [glPolarLogBlock₁_def, glPolarLogBlock₂_def]; nth_rw 1 [hfb]; rw [h21, h22]⟩

/-- Conversely, for symmetric `a₁, a₂`, `fromBlocks a₁ a₂ a₂ (-a₁)` is symmetric, anticommutes
with `symplecticJ`, and exponentiates into `Sp(2n, ℝ)`. -/
theorem exp_fromBlocks_symm_mem_symplecticGroup {a₁ a₂ : Matrix n n ℝ}
    (ha₁ : a₁.IsSymm) (ha₂ : a₂.IsSymm) :
    let A := Matrix.fromBlocks a₁ a₂ a₂ (-a₁)
    A.IsSymm ∧ symplecticJ n ℝ * A = -(A * symplecticJ n ℝ) ∧
      NormedSpace.exp A ∈ Matrix.symplecticGroup n ℝ := by
  intro A
  have hAsymm : A.IsSymm := IsSymm.fromBlocks ha₁ ha₂.eq ha₁.neg
  have hAanti : symplecticJ n ℝ * A = -(A * symplecticJ n ℝ) := by
    rw [symplecticJ_eq_neg_J]; simp [A, Matrix.J, fromBlocks_neg, fromBlocks_multiply]
  refine ⟨hAsymm, hAanti, ?_⟩
  have hJconj : Matrix.J n ℝ * A * (Matrix.J n ℝ)⁻¹ = -A := by
    have h := hAanti; rw [symplecticJ_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
    have hJA : Matrix.J n ℝ * A = -A * Matrix.J n ℝ := by
      simpa [Matrix.neg_mul] using congrArg Neg.neg h
    rw [Matrix.J_inv, Matrix.mul_neg, hJA, Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg,
      mul_one, neg_neg]
  rw [SymplecticGroup.mem_iff, hAsymm.exp.eq]
  calc NormedSpace.exp A * Matrix.J n ℝ * NormedSpace.exp A
      = NormedSpace.exp A * (Matrix.J n ℝ * NormedSpace.exp A * (Matrix.J n ℝ)⁻¹) *
          Matrix.J n ℝ := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul _ (Matrix.isUnit_det_J n ℝ), mul_one]
    _ = (NormedSpace.exp A * NormedSpace.exp (-A)) * Matrix.J n ℝ := by
        rw [← Matrix.exp_conj _ _ (Matrix.isUnit_J n ℝ), hJconj, Matrix.mul_assoc]
    _ = Matrix.J n ℝ := by
        rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel, exp_zero,
          one_mul]

end SymplecticPolar

/-! ### Euclidean coordinate identification, smoothness, and dimension erratum counterexample -/

section SymmCoords

private theorem card_upperTri (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}
    let e : S (m + 1) ≃ S m ⊕ Fin (m + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j.1 < m then Sum.inl ⟨(⟨i.1, lt_of_le_of_lt hij hj⟩, ⟨j.1, hj⟩), hij⟩
          else Sum.inr i
        invFun := Sum.elim (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨(i.castSucc, j.castSucc), hij⟩)
          (fun i ↦ ⟨(i, Fin.last m), Fin.le_last i⟩)
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases hj : j.1 < m
          · simp [hj]
          · obtain rfl : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            simp
        right_inv := fun x ↦ by rcases x with ⟨⟨_, j⟩, _⟩ | _; exacts [by simp [j.2], by simp] }
    change Fintype.card (S (m + 1)) = (m + 1) * (m + 2) / 2
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    change Fintype.card (S m) = m * (m + 1) / 2 at ih
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    rw [ih, hk, show (m + 1) * (m + 2) = 2 * (k + (m + 1)) by linarith]; omega

/-- The ℝ-submodule of real symmetric `m × m` matrices. -/
def symmMatrixSubmodule (m : Type*) : Submodule ℝ (Matrix m m ℝ) where
  carrier := {S | S.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := isSymm_zero
  smul_mem' c _ ha := ha.smul c

@[simp]
theorem mem_symmMatrixSubmodule {m : Type*} {S : Matrix m m ℝ} :
    S ∈ symmMatrixSubmodule m ↔ S.IsSymm := Iff.rfl

private def upperTriIdxEquiv (m : ℕ) :
    {p : Fin m × Fin m // p.1 ≤ p.2} ≃ Fin (m * (m + 1) / 2) :=
  Fintype.equivOfCardEq ((card_upperTri m).trans (Fintype.card_fin _).symm)

/-- Standard ℝ-linear isomorphism between `m × m` real symmetric matrices and
`ℝ^{m(m+1)/2}` given by reading upper-triangular entries `i ≤ j`. -/
def symmMatrixEquivEuclid (m : ℕ) :
    symmMatrixSubmodule (Fin m) ≃ₗ[ℝ] (Fin (m * (m + 1) / 2) → ℝ) :=
  let toUpper : symmMatrixSubmodule (Fin m) ≃ₗ[ℝ] ({p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) :=
    { toFun := fun S p ↦ S.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦
        ⟨Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩,
        Matrix.IsSymm.ext fun i j ↦ by
          simp only [Matrix.of_apply]
          rcases lt_trichotomy i j with hij | rfl | hji <;> simp [le_of_lt, not_le.mpr, *]⟩
      left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [Matrix.of_apply]; split_ifs with h; exacts [rfl, hS.apply i j]
      right_inv := fun v ↦ funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp [hij] }
  toUpper.trans (LinearEquiv.funCongrLeft ℝ ℝ (upperTriIdxEquiv m).symm)

/-- ℝ-linear projection reading upper-triangular coordinates `ℝ^{m(m+1)/2}` of an `m × m`
real matrix, agreeing with `symmMatrixEquivEuclid m` on `symmMatrixSubmodule (Fin m)`. -/
def symmMatrixProjEuclid (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin (m * (m + 1) / 2) → ℝ) where
  toFun A k := A ((upperTriIdxEquiv m).symm k).1.1 ((upperTriIdxEquiv m).symm k).1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- ℝ-linear embedding sending `ℝ^{m(m+1)/2}` coordinates to real symmetric `m × m` matrices. -/
def symmEuclidToMatrix (m : ℕ) :
    (Fin (m * (m + 1) / 2) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  (symmMatrixSubmodule (Fin m)).subtype.comp (symmMatrixEquivEuclid m).symm.toLinearMap

@[simp]
theorem symmMatrixProjEuclid_coe (m : ℕ) (S : symmMatrixSubmodule (Fin m)) :
    symmMatrixProjEuclid m S.1 = symmMatrixEquivEuclid m S := by rfl

theorem isSymm_symmEuclidToMatrix (m : ℕ) (v : Fin (m * (m + 1) / 2) → ℝ) :
    (symmEuclidToMatrix m v).IsSymm :=
  ((symmMatrixEquivEuclid m).symm v).2

@[simp]
theorem symmMatrixProjEuclid_symmEuclidToMatrix (m : ℕ) (v : Fin (m * (m + 1) / 2) → ℝ) :
    symmMatrixProjEuclid m (symmEuclidToMatrix m v) = v := by
  change symmMatrixProjEuclid m ((symmMatrixEquivEuclid m).symm v).1 = v
  rw [symmMatrixProjEuclid_coe, (symmMatrixEquivEuclid m).apply_symm_apply]

theorem symmEuclidToMatrix_symmMatrixProjEuclid (m : ℕ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) :
    symmEuclidToMatrix m (symmMatrixProjEuclid m A) = A := by
  have hmem : symmMatrixProjEuclid m A = symmMatrixEquivEuclid m ⟨A, hA⟩ := by rfl
  rw [hmem]
  exact congrArg Subtype.val ((symmMatrixEquivEuclid m).symm_apply_apply ⟨A, hA⟩)

private def glPolarSymmToFun {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    Matrix.unitaryGroup n ℂ × symmMatrixSubmodule n × symmMatrixSubmodule n :=
  (glPolarRetract M, ⟨glPolarLogBlock₁ M, (glPolarLog_eq_fromBlocks M).1⟩,
    ⟨glPolarLogBlock₂ M, (glPolarLog_eq_fromBlocks M).2.1⟩)

private def glPolarSymmInvFun {n : Type*} [Fintype n] [DecidableEq n]
    (p : Matrix.unitaryGroup n ℂ × symmMatrixSubmodule n × symmMatrixSubmodule n) :
    Matrix.symplecticGroup n ℝ :=
  unitaryInclusion p.1 *
    ⟨NormedSpace.exp (Matrix.fromBlocks p.2.1.1 p.2.2.1 p.2.2.1 (-p.2.1.1)),
      (exp_fromBlocks_symm_mem_symplecticGroup p.2.1.2 p.2.2.2).2.2⟩

private theorem glPolarSymmToFun_eq_of_val_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {U : Matrix.unitaryGroup n ℂ}
    {a₁ a₂ : symmMatrixSubmodule n}
    (hMval : M.1 = (unitaryInclusion U).1 *
      NormedSpace.exp (Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1))) :
    glPolarSymmToFun M = (U, a₁, a₂) := by
  have hA := exp_fromBlocks_symm_mem_symplecticGroup a₁.2 a₂.2
  have hAherm : (Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA.1.eq
  have hQpos := hAherm.posDef_exp
  have hUorth := (mem_range_unitaryInclusion_iff (M := unitaryInclusion U)).1 ⟨U, rfl⟩
  have hQsq : NormedSpace.exp (Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1)) *
      NormedSpace.exp (Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1)) = M.1ᵀ * M.1 := by
    rw [hMval, transpose_mul, hA.1.exp.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((unitaryInclusion U).1ᵀ) (unitaryInclusion U).1,
      (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1 hUorth, one_mul]
  have hQeq : NormedSpace.exp (Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1)) = glPolarPos M.1 :=
    (CFC.sqrt_unique hQsq (nonneg_iff_posSemidef.2 hQpos.posSemidef)).symm
  have hQunit : IsUnit (glPolarPos M.1).det := (isUnit_iff_isUnit_det _).1 (hQeq ▸ hQpos).isUnit
  have hPeq : (unitaryInclusion U).1 = glPolarOrth M.1 := by
    rw [glPolarOrth_def]; nth_rw 1 [hMval]
    rw [hQeq, Matrix.mul_assoc, mul_nonsing_inv _ hQunit, mul_one]
  have hUeq : glPolarRetract M = U :=
    unitaryInclusion_injective (Subtype.ext ((unitaryInclusion_glPolarRetract M).trans hPeq.symm))
  have hAeq : glPolarLog M = Matrix.fromBlocks a₁.1 a₂.1 a₂.1 (-a₁.1) := by
    rw [glPolarLog_def, ← hQeq, hAherm.cfc_log_exp]
  refine Prod.ext hUeq (Prod.ext (Subtype.coe_inj.1 ?_) (Subtype.coe_inj.1 ?_))
  · change glPolarLogBlock₁ M = a₁.1; rw [glPolarLogBlock₁_def, hAeq]; rfl
  · change glPolarLogBlock₂ M = a₂.1; rw [glPolarLogBlock₂_def, hAeq]; rfl

private def glPolarSymmHomeomorph (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.symplecticGroup n ℝ ≃ₜ
      Matrix.unitaryGroup n ℂ × symmMatrixSubmodule n × symmMatrixSubmodule n where
  toFun := glPolarSymmToFun
  invFun := glPolarSymmInvFun
  left_inv M := Subtype.ext <| by
    have hval : (glPolarSymmInvFun (glPolarSymmToFun M)).1 =
        (unitaryInclusion (glPolarRetract M)).1 *
          NormedSpace.exp (Matrix.fromBlocks (glPolarLogBlock₁ M) (glPolarLogBlock₂ M)
            (glPolarLogBlock₂ M) (-glPolarLogBlock₁ M)) := rfl
    rw [hval, ← (glPolarLog_eq_fromBlocks M).2.2]; exact mul_exp_glPolarLog M
  right_inv p := glPolarSymmToFun_eq_of_val_eq rfl
  continuous_toFun := by
    have hMval : Continuous (fun M : Matrix.symplecticGroup n ℝ ↦ M.1) := continuous_subtype_val
    have hQcont := (contDiffOn_glPolarPos (m := n ⊕ n) (k := 0)).continuousOn.comp_continuous hMval
      fun M ↦ SymplecticGroup.symplectic_det M.2
    have hPcont := (contDiffOn_glPolarOrth (m := n ⊕ n) (k := 0)).continuousOn.comp_continuous hMval
      fun M ↦ SymplecticGroup.symplectic_det M.2
    have hAcont : Continuous (glPolarLog (n := n)) :=
      (Matrix.contDiffOn_cfc_log (n := n ⊕ n) (𝕜 := ℝ) (k := 0)).continuousOn.comp_continuous hQcont
        fun M ↦ posDef_glPolarPos (SymplecticGroup.symplectic_det M.2).ne_zero
    have hUcont : Continuous (glPolarRetract (n := n)) :=
      continuous_induced_rng.2 <|
        (Matrix.isClosedEmbedding_realify (m := n) (n := n) (𝕜 := ℂ)).isInducing.continuous_iff.2 <|
          hPcont.congr fun M ↦ by
            change glPolarOrth M.1 = (glPolarRetract M : Matrix n n ℂ).realify
            rw [← coe_unitaryInclusion, unitaryInclusion_glPolarRetract]
    have hb1 := Continuous.subtype_mk ((mkCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₁₁, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hAcont) fun M ↦ (glPolarLog_eq_fromBlocks M).1
    have hb2 := Continuous.subtype_mk ((mkCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₁₂, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hAcont)
      fun M ↦ (glPolarLog_eq_fromBlocks M).2.1
    exact hUcont.prodMk (hb1.prodMk hb2)
  continuous_invFun := by
    have ha1 := continuous_subtype_val.comp (continuous_fst.comp
      (continuous_snd (X := Matrix.unitaryGroup n ℂ)
        (Y := symmMatrixSubmodule n × symmMatrixSubmodule n)))
    have ha2 := continuous_subtype_val.comp (continuous_snd.comp
      (continuous_snd (X := Matrix.unitaryGroup n ℂ)
        (Y := symmMatrixSubmodule n × symmMatrixSubmodule n)))
    have hA : Continuous (fun p :
        Matrix.unitaryGroup n ℂ × symmMatrixSubmodule n × symmMatrixSubmodule n ↦
        Matrix.fromBlocks p.2.1.1 p.2.2.1 p.2.2.1 (-p.2.1.1)) := by
      refine continuous_matrix ?_; rintro (i | i) (j | j)
      exacts [(continuous_apply j).comp ((continuous_apply i).comp ha1),
        (continuous_apply j).comp ((continuous_apply i).comp ha2),
        (continuous_apply j).comp ((continuous_apply i).comp ha2),
        ((continuous_apply j).comp ((continuous_apply i).comp ha1)).neg]
    exact (continuous_unitaryInclusion.comp continuous_fst).mul <| Continuous.subtype_mk
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (0 : ℕ∞ω))).continuous.comp hA) _

/-- The homeomorphism `Sp(2m, ℝ) ≃ₜ U(m) × ℝ^{m(m+1)/2} × ℝ^{m(m+1)/2}` induced by
`glPolarRetract`, `glPolarLogBlock₁`, and `glPolarLogBlock₂`. -/
def glPolarHomeomorph (m : ℕ) :
    Matrix.symplecticGroup (Fin m) ℝ ≃ₜ
      Matrix.unitaryGroup (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) :=
  let eSymm := (symmMatrixEquivEuclid m).toContinuousLinearEquiv.toHomeomorph
  (glPolarSymmHomeomorph (Fin m)).trans ((Homeomorph.refl _).prodCongr (eSymm.prodCongr eSymm))

/-- Left inverse of `Matrix.realify` as an `ℝ`-linear map
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ↦ A₁₁ + i A₂₁`. -/
def realifyUnembed (n : Type*) : Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun P := P.toBlocks₁₁.map Complex.ofReal + Complex.I • P.toBlocks₂₁.map Complex.ofReal
  map_add' P Q := by ext i j; simp [toBlocks₁₁, toBlocks₂₁]; ring
  map_smul' r P := by ext i j; simp [toBlocks₁₁, toBlocks₂₁, Complex.real_smul]; ring

@[simp]
theorem realifyUnembed_realify {n : Type*} (A : Matrix n n ℂ) :
    realifyUnembed n A.realify = A := by
  ext i j
  simp [realifyUnembed, toBlocks₁₁, toBlocks₂₁, Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inr_inl, mul_comm Complex.I, Complex.re_add_im]

theorem realifyUnembed_glPolarOrth {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    realifyUnembed n (glPolarOrth M.1) = (glPolarRetract M : Matrix n n ℂ) := by
  rw [← realify_glPolarRetract M, realifyUnembed_realify]

/-- Ambient right polar coordinate map
`N ↦ (realifyUnembed (P(N)), C(a₁(N)), C(a₂(N)))` on `(2m) × (2m)` real matrices, agreeing with
`glPolarHomeomorph m` on `Sp(2m, ℝ)`. -/
def glPolarCoords (m : ℕ) (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) :=
  let A := cfc Real.log (glPolarPos N)
  (realifyUnembed (Fin m) (glPolarOrth N),
    symmMatrixProjEuclid m A.toBlocks₁₁,
    symmMatrixProjEuclid m A.toBlocks₁₂)

/-- Ambient inverse polar reconstruction `(U, v₁, v₂) ↦ K(U) * exp(fromBlocks a₁ a₂ a₂ (-a₁))`
agreeing with `(glPolarHomeomorph m).symm` on `U(m) × ℝ^{m(m+1)/2} × ℝ^{m(m+1)/2}`. -/
def glPolarInvCoords (m : ℕ)
    (p : Matrix (Fin m) (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let a₁ := symmEuclidToMatrix m p.2.1
  let a₂ := symmEuclidToMatrix m p.2.2
  p.1.realify * NormedSpace.exp (Matrix.fromBlocks a₁ a₂ a₂ (-a₁))

theorem glPolarCoords_symplectic (m : ℕ) (M : Matrix.symplecticGroup (Fin m) ℝ) :
    glPolarCoords m M.1 = ((glPolarHomeomorph m M).1.1, (glPolarHomeomorph m M).2) :=
  Prod.ext (realifyUnembed_glPolarOrth M) (Prod.ext rfl rfl)

theorem glPolarInvCoords_prod (m : ℕ)
    (p : Matrix.unitaryGroup (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) :
    glPolarInvCoords m (p.1.1, p.2) = ((glPolarHomeomorph m).symm p).1 := by
  change _ = (glPolarSymmInvFun (p.1, (symmMatrixEquivEuclid m).symm p.2.1,
    (symmMatrixEquivEuclid m).symm p.2.2)).1
  simp [glPolarInvCoords, symmEuclidToMatrix, glPolarSymmInvFun, coe_unitaryInclusion]

/-- Smoothness (`C^k` for every `k : ℕ∞ω`, including `k = ∞`) of `glPolarCoords m` on the open
invertible locus `{N | IsUnit N.det}`. -/
theorem contDiffOn_glPolarCoords {m : ℕ} {k : ℕ∞ω} :
    ContDiffOn ℝ k (glPolarCoords m)
      {N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ | IsUnit N.det} := by
  let unembCLM : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    mkCLM (realifyUnembed (Fin m))
  let b₁₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let b₁₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := toBlocks₁₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let p₁CLM : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ] (Fin (m * (m + 1) / 2) → ℝ) :=
    mkCLM ((symmMatrixProjEuclid m).comp b₁₁)
  let p₂CLM : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ] (Fin (m * (m + 1) / 2) → ℝ) :=
    mkCLM ((symmMatrixProjEuclid m).comp b₁₂)
  have h1 := unembCLM.contDiff.comp_contDiffOn
    (contDiffOn_glPolarOrth (m := Fin m ⊕ Fin m) (k := k))
  have h2 := p₁CLM.contDiff.comp_contDiffOn (contDiffOn_glPolarLog (n := Fin m) (k := k))
  have h3 := p₂CLM.contDiff.comp_contDiffOn (contDiffOn_glPolarLog (n := Fin m) (k := k))
  exact h1.prodMk (h2.prodMk h3)

/-- Global `C^k` smoothness (`k : ℕ∞ω`, including `k = ∞`) of `glPolarInvCoords m`. -/
theorem contDiff_glPolarInvCoords {m : ℕ} {k : ℕ∞ω} :
    ContDiff ℝ k (glPolarInvCoords m) := by
  let rCLM := mkCLM (E := Matrix (Fin m) (Fin m) ℂ)
    (F := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (Matrix.realifyLinearMap (Fin m) (Fin m) ℂ)
  let bCLM : ((Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) →L[ℝ]
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    mkCLM
      { toFun := fun q ↦ Matrix.fromBlocks (symmEuclidToMatrix m q.1)
          (symmEuclidToMatrix m q.2) (symmEuclidToMatrix m q.2) (-(symmEuclidToMatrix m q.1))
        map_add' := fun p q ↦ by
          ext (i | i) (j | j) <;> simp [map_add, fromBlocks]; ring
        map_smul' := fun r q ↦ by
          ext (i | i) (j | j) <;> simp [map_smul, fromBlocks] }
  have hr : ContDiff ℝ k (fun p : Matrix (Fin m) (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦ p.1.realify) := by
    rw [show (fun p : Matrix (Fin m) (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦ p.1.realify) =
        fun p ↦ rCLM p.1 from funext fun p ↦ (Matrix.realifyLinearMap_apply p.1).symm]
    exact rCLM.contDiff.comp contDiff_fst
  have he : ContDiff ℝ k (fun p : Matrix (Fin m) (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
      NormedSpace.exp (bCLM p.2)) :=
    (NormedSpace.contDiff_exp ℝ).comp (bCLM.contDiff.comp contDiff_snd)
  exact hr.mul he

/-- A map `M : E → Sp(2m, ℝ)` from a real normed space is `C^k` iff its Gelfand–Lidskii polar
coordinates `(Π(M), C(a₁(M)), C(a₂(M)))` are `C^k`. -/
theorem contDiff_glPolarHomeomorph_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : ℕ∞ω} {M : E → Matrix.symplecticGroup (Fin m) ℝ} :
    ContDiff ℝ k (fun x ↦ (M x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ↔
      ContDiff ℝ k (fun x ↦ ((glPolarHomeomorph m (M x)).1 : Matrix (Fin m) (Fin m) ℂ)) ∧
        ContDiff ℝ k (fun x ↦ (glPolarHomeomorph m (M x)).2) := by
  constructor
  · intro hM
    have hcoords : ContDiff ℝ k (glPolarCoords m ∘ fun x ↦ (M x).1) :=
      contDiff_iff_contDiffAt.2 fun x ↦
        (contDiffOn_glPolarCoords.contDiffAt
          (isOpen_isUnit_det.mem_nhds (SymplecticGroup.symplectic_det (M x).2))).comp x
          hM.contDiffAt
    have hcoords' : ContDiff ℝ k
        (fun x ↦ (((glPolarHomeomorph m (M x)).1 : Matrix (Fin m) (Fin m) ℂ),
          (glPolarHomeomorph m (M x)).2)) := by
      simpa only [Function.comp_def, glPolarCoords_symplectic] using hcoords
    exact ⟨by simpa only [Function.comp_def] using contDiff_fst.comp hcoords',
      by simpa only [Function.comp_def] using contDiff_snd.comp hcoords'⟩
  · rintro ⟨hU, hv⟩
    simpa only [Function.comp_def, glPolarInvCoords_prod, Homeomorph.symm_apply_apply] using
      contDiff_glPolarInvCoords.comp (hU.prodMk hv)

/-- For any finite index type `n`, a `C^k` map `M : E → Sp(2n, ℝ)` has `C^k` unitary polar
retraction `glPolarRetract (M x)` and `C^k` polar logarithm `glPolarLog (M x)`. -/
theorem contDiff_glPolarRetract_of_contDiff {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {k : ℕ∞ω} {M : E → Matrix.symplecticGroup n ℝ}
    (hM : ContDiff ℝ k (fun x ↦ (M x : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    ContDiff ℝ k (fun x ↦ (glPolarRetract (M x) : Matrix n n ℂ)) := by
  let unembCLM : Matrix (n ⊕ n) (n ⊕ n) ℝ →L[ℝ] Matrix n n ℂ := mkCLM (realifyUnembed n)
  have horth : ContDiff ℝ k (glPolarOrth ∘ fun x ↦ (M x).1) :=
    contDiff_iff_contDiffAt.2 fun x ↦
      ((contDiffOn_glPolarOrth (m := n ⊕ n) (k := k)).contDiffAt
        (isOpen_isUnit_det.mem_nhds (SymplecticGroup.symplectic_det (M x).2))).comp x
        hM.contDiffAt
  simpa only [Function.comp_def, show ∀ x, unembCLM (glPolarOrth (M x).1) =
    (glPolarRetract (M x) : Matrix n n ℂ) from fun x ↦ realifyUnembed_glPolarOrth (M x)] using
    unembCLM.contDiff.comp horth

theorem contDiff_glPolarLog_of_contDiff {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {k : ℕ∞ω} {M : E → Matrix.symplecticGroup n ℝ}
    (hM : ContDiff ℝ k (fun x ↦ (M x : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    ContDiff ℝ k (fun x ↦ glPolarLog (M x)) := by
  have hlog : ContDiff ℝ k ((fun N : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ cfc Real.log (glPolarPos N)) ∘
      fun x ↦ (M x).1) :=
    contDiff_iff_contDiffAt.2 fun x ↦
      ((contDiffOn_glPolarLog (n := n) (k := k)).contDiffAt
        (isOpen_isUnit_det.mem_nhds (SymplecticGroup.symplectic_det (M x).2))).comp x
        hM.contDiffAt
  exact hlog

/-- Entrywise `ℝ`-linear equivalence `Matrix m m ℝ ≃ₗ[ℝ] (m × m → ℝ)`. -/
def matRealEquivPi (m : Type*) : Matrix m m ℝ ≃ₗ[ℝ] (m × m → ℝ) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entrywise `ℝ`-linear equivalence `Matrix m m ℂ ≃ₗ[ℝ] (m × m → ℂ)`. -/
def matComplexEquivPi (m : Type*) : Matrix m m ℂ ≃ₗ[ℝ] (m × m → ℂ) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Norm-independent entrywise form of `contDiffOn_glPolarCoords`. -/
theorem contDiffOn_glPolarCoords_entrywise {m : ℕ} {k : ℕ∞ω} :
    ContDiffOn ℝ k
      (fun v : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) → ℝ ↦
        let res := glPolarCoords m ((matRealEquivPi (Fin m ⊕ Fin m)).symm v)
        (matComplexEquivPi (Fin m) res.1, res.2))
      {v | IsUnit ((matRealEquivPi (Fin m ⊕ Fin m)).symm v).det} := by
  let eR := (matRealEquivPi (Fin m ⊕ Fin m)).toContinuousLinearEquiv
  let eC := (matComplexEquivPi (Fin m)).toContinuousLinearEquiv
  have hpre : ContDiffOn ℝ k (fun v ↦ glPolarCoords m (eR.symm v))
      {v | IsUnit ((matRealEquivPi (Fin m ⊕ Fin m)).symm v).det} :=
    contDiffOn_glPolarCoords.comp eR.symm.contDiff.contDiffOn fun _ hv ↦ hv
  exact (eC.contDiff.comp contDiff_fst).prodMk contDiff_snd |>.comp_contDiffOn hpre

/-- Norm-independent entrywise form of `contDiff_glPolarInvCoords`. -/
theorem contDiff_glPolarInvCoords_entrywise {m : ℕ} {k : ℕ∞ω} :
    ContDiff ℝ k
      (fun q : (Fin m × Fin m → ℂ) ×
          (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
        matRealEquivPi (Fin m ⊕ Fin m)
          (glPolarInvCoords m ((matComplexEquivPi (Fin m)).symm q.1, q.2))) := by
  let eR := (matRealEquivPi (Fin m ⊕ Fin m)).toContinuousLinearEquiv
  let eC := (matComplexEquivPi (Fin m)).toContinuousLinearEquiv
  exact eR.contDiff.comp
    (contDiff_glPolarInvCoords.comp ((eC.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))

/-- For `m = 1`, `Sp(2, ℝ)` admits no continuous bijection to
`U(1) × ℝ^{1(1-1)/2} × ℝ^{1(1-1)/2}`, witnessing that the symmetric block dimension is
`m(m+1)/2` rather than `m(m-1)/2`. -/
theorem not_injective_symplectic_to_wrong_symm_dim_fin_one :
    ¬ ∃ f : Matrix.symplecticGroup (Fin 1) ℝ →
        Matrix.unitaryGroup (Fin 1) ℂ ×
          (Fin (1 * (1 - 1) / 2) → ℝ) × (Fin (1 * (1 - 1) / 2) → ℝ),
      Continuous f ∧ Function.Bijective f := by
  rintro ⟨f, hfcont, hfinj, _⟩
  let Aof (p : ℝ × ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal fun _ ↦ p.1) (Matrix.diagonal fun _ ↦ p.2)
      (Matrix.diagonal fun _ ↦ p.2) (-(Matrix.diagonal fun _ ↦ p.1))
  let emb (p : ℝ × ℝ) : Matrix.symplecticGroup (Fin 1) ℝ :=
    ⟨NormedSpace.exp (Aof p),
      (exp_fromBlocks_symm_mem_symplecticGroup (isSymm_diagonal _) (isSymm_diagonal _)).2.2⟩
  have hAherm (p : ℝ × ℝ) : (Aof p).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (exp_fromBlocks_symm_mem_symplecticGroup (n := Fin 1)
      (isSymm_diagonal _) (isSymm_diagonal _)).1.eq
  have hemb_inj : Function.Injective emb := fun p q hpq ↦ by
    have hexp_eq : NormedSpace.exp (Aof p) = NormedSpace.exp (Aof q) := congrArg Subtype.val hpq
    have hA : Aof p = Aof q := by
      rw [← (hAherm p).cfc_log_exp, hexp_eq, (hAherm q).cfc_log_exp]
    exact Prod.ext (by simpa [Aof] using congrFun (congrFun hA (.inl 0)) (.inl 0))
      (by simpa [Aof] using congrFun (congrFun hA (.inl 0)) (.inr 0))
  have hemb_cont : Continuous emb := by
    refine Continuous.subtype_mk ((NormedSpace.contDiff_exp (𝕂 := ℝ)
      (k := (0 : ℕ∞ω))).continuous.comp (continuous_matrix ?_)) _
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [Aof, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.neg_apply, diagonal_apply_eq]
    exacts [continuous_fst, continuous_snd, continuous_snd, continuous_fst.neg]
  let φ : ℝ × ℝ → Circle := fun p ↦ Matrix.UnitaryGroup.detCircle (f (emb p)).1
  have hφ_cont : Continuous φ :=
    Matrix.UnitaryGroup.continuous_detCircle.comp (continuous_fst.comp (hfcont.comp hemb_cont))
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ hemb_inj <| hfinj <|
    Prod.ext (Subtype.ext <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simpa [φ, Matrix.UnitaryGroup.coe_detCircle] using congrArg Subtype.val hpq)
      (Prod.ext (funext fun x ↦ absurd x.2 (by omega)) (funext fun x ↦ absurd x.2 (by omega)))
  let Hmap : C(unitInterval × (ℝ × ℝ), Circle) :=
    ⟨fun q ↦ φ ((q.1 : ℝ) • q.2),
      hφ_cont.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)⟩
  let c0 : C(ℝ × ℝ, ℝ) := ContinuousMap.const _ (Complex.arg (φ 0 : ℂ))
  have hH0 (p : ℝ × ℝ) : Hmap (0, p) = Circle.exp (c0 p) := by simp [Hmap, c0, Circle.exp_arg]
  let Γ := Circle.isCoveringMap_exp.liftHomotopy Hmap c0 hH0
  let θ : ℝ × ℝ → ℝ := fun p ↦ Γ (1, p)
  have hθ_cont : Continuous θ := Γ.continuous.comp (continuous_const.prodMk continuous_id)
  have hθ_lift (p : ℝ × ℝ) : Circle.exp (θ p) = φ p :=
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Hmap c0 hH0) (1, p)).trans
      (by simp [Hmap])
  have hθ_inj : Function.Injective θ := fun p q hpq ↦ hφ_inj (by rw [← hθ_lift p, ← hθ_lift q, hpq])
  let γ₁ (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)
  let γ₂ (t : ℝ) : ℝ × ℝ := (Real.cos t, -Real.sin t)
  have hγ₁ : Continuous (θ ∘ γ₁) := hθ_cont.comp (Real.continuous_cos.prodMk Real.continuous_sin)
  have hγ₂ : Continuous (θ ∘ γ₂) :=
    hθ_cont.comp (Real.continuous_cos.prodMk Real.continuous_sin.neg)
  have hne0π : (θ ∘ γ₁) 0 ≠ (θ ∘ γ₁) Real.pi := fun h ↦ by
    have h1 := congrArg Prod.fst (hθ_inj h); simp only [γ₁, Real.cos_zero, Real.cos_pi] at h1
    linarith
  set mid : ℝ := ((θ ∘ γ₁) 0 + (θ ∘ γ₁) Real.pi) / 2 with hmid_def
  have hmid_mem {γ : ℝ → ℝ × ℝ} (hγ : Continuous (θ ∘ γ))
      (h0 : (θ ∘ γ) 0 = (θ ∘ γ₁) 0) (hπ : (θ ∘ γ) Real.pi = (θ ∘ γ₁) Real.pi) :
      mid ∈ θ ∘ γ '' Icc 0 Real.pi := by
    rcases lt_or_gt_of_ne hne0π with hlt | hgt
    · exact isPreconnected_Icc.intermediate_value (left_mem_Icc.2 Real.pi_pos.le)
        (right_mem_Icc.2 Real.pi_pos.le) hγ.continuousOn ⟨by linarith, by linarith⟩
    · exact isPreconnected_Icc.intermediate_value (right_mem_Icc.2 Real.pi_pos.le)
        (left_mem_Icc.2 Real.pi_pos.le) hγ.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨t₁, ht₁, hval₁⟩ := hmid_mem hγ₁ rfl rfl
  obtain ⟨t₂, ht₂, hval₂⟩ := hmid_mem hγ₂ (by simp [γ₁, γ₂]) (by simp [γ₁, γ₂])
  have hsin_eq : Real.sin t₁ = -Real.sin t₂ := congrArg Prod.snd (hθ_inj (hval₁.trans hval₂.symm))
  have hsin₁_zero : Real.sin t₁ = 0 := by
    linarith [Real.sin_nonneg_of_mem_Icc ht₁, Real.sin_nonneg_of_mem_Icc ht₂]
  rcases eq_or_lt_of_le ht₁.1 with rfl | h0
  · exact hne0π (by linarith [hval₁, hmid_def])
  · rcases eq_or_lt_of_le ht₁.2 with rfl | hπ
    · exact hne0π (by linarith [hval₁, hmid_def])
    · exact absurd hsin₁_zero (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'

end SymmCoords

end Papers.arxiv_2609_03061
