module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2607_06723.SpdMetricGeometry
public import Papers.arxiv_2607_06723.VariationalReduction

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Visible Action Space and Orthonormal Action Frames

This module formalizes the visible action map $\pi_A(P) = PA$, the admissible base
$\mathcal{B}_A = \{B : A^\top B \in \mathrm{SPD}^m\}$, the determinant-one action fiber
$\mathcal{P}_A(B) = \{P \in \mathscr{P}_d : PA = B\}$, thin orthonormal column factorizations
$A = UC$ with orthogonal complement $Q = [U, V] \in O(d)$ (`ActionFrame`), and the resulting
orthogonal congruence isometry `ActionFrame.congrQ` on `PosDefMatrix` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.actionMap`, `Papers.arxiv_2607_06723.ActionBase`,
  `Papers.arxiv_2607_06723.ActionSymSubspace`, `Papers.arxiv_2607_06723.ActionFiber`,
  `Papers.arxiv_2607_06723.isOpen_actionBase_symSubspace`: the visible action map
  $\pi_A(P) = P A$, admissible base $\mathcal{B}_A$, $A^\top$-symmetric subspace, openness of
  $\mathcal{B}_A$, and determinant-one action fiber $\mathcal{P}_A(B)$.
* `Papers.arxiv_2607_06723.ActionFrame`, `Papers.arxiv_2607_06723.exists_actionFrame`,
  `Papers.arxiv_2607_06723.ActionFrame.Q`,
  `Papers.arxiv_2607_06723.ActionFrame.conjQAlgEquiv`,
  `Papers.arxiv_2607_06723.ActionFrame.congrQ`,
  `Papers.arxiv_2607_06723.ActionFrame.dist_congrQ`,
  `Papers.arxiv_2607_06723.ActionFrame.congrQ_geodesic`: thin orthonormal column factorization
  $A = U C$ with orthogonal completion $Q = [U, V]$, its existence for full-column-rank $A$, and
  AIRM distance/geodesic preservation under orthogonal conjugation by $Q$.

## Source correspondence

* `sections/06_spd_action_bundle.tex`:
  - : `actionMap`, `ActionBase`, `ActionSymSubspace`, `ActionFiber`,
    `isOpen_actionBase_symSubspace`.
  - : `ActionFrame`, `exists_actionFrame`, `ActionFrame.Q`,
    `ActionFrame.congrQ`.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open NormedSpace (exp)
open scoped ContDiff MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open scoped Papers.arxiv_2607_06723
open Matrix.PosDefMatrix (frobNorm frobNormSq)

/-! ### Private linear-algebraic and matrix-calculus helpers -/

section Helpers

private lemma isHermitian_transpose_eq {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_of_transpose_eq {n : Type*} {M : Matrix n n ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]

private lemma isHermitian_cfc_log {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma isHermitian_smul_real {n : Type*} {H : Matrix n n ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • H).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma posDef_smul_of_pos {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  classical
  have := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_smul_real hM.1 c) fun x hx ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa using hM.dotProduct_mulVec_pos hx)

private lemma posDef_fromBlocks_zero {k l : Type*} [Finite k] [Finite l]
    {M : Matrix k k ℝ} {S : Matrix l l ℝ}
    (hM : M.PosDef) (hS : S.PosDef) : (Matrix.fromBlocks M 0 0 S).PosDef := by
  classical
  have := Fintype.ofFinite k
  have := Fintype.ofFinite l
  have h_herm : (Matrix.fromBlocks M 0 0 S).IsHermitian :=
    isHermitian_of_transpose_eq (by
      simp [fromBlocks_transpose, isHermitian_transpose_eq hM.1, isHermitian_transpose_eq hS.1])
  refine PosDef.of_dotProduct_mulVec_pos h_herm fun x hx ↦ ?_
  let xl : k → ℝ := x ∘ Sum.inl
  let xr : l → ℝ := x ∘ Sum.inr
  have hx_eq : x = Sum.elim xl xr := (Sum.elim_comp_inl_inr x).symm
  have hdot_eq : star x ⬝ᵥ (Matrix.fromBlocks M 0 0 S) *ᵥ x =
      xl ⬝ᵥ M *ᵥ xl + xr ⬝ᵥ S *ᵥ xr := by
    rw [hx_eq, fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hdot_eq]
  have h1 : 0 ≤ xl ⬝ᵥ M *ᵥ xl := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg xl
  have h2 : 0 ≤ xr ⬝ᵥ S *ᵥ xr := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg xr
  by_cases hxl : xl = 0
  · have hxr : xr ≠ 0 := fun hxr ↦ hx <| by
      rw [hx_eq, hxl, hxr]
      ext s; cases s <;> rfl
    exact add_pos_of_nonneg_of_pos h1 (by simpa using hS.dotProduct_mulVec_pos hxr)
  · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hxl) h2

private lemma posDef_of_fromBlocks_zero {k l : Type*} {M : Matrix k k ℝ} {S : Matrix l l ℝ}
    (h : (Matrix.fromBlocks M 0 0 S).PosDef) : M.PosDef ∧ S.PosDef := by
  classical
  have h1 : (Matrix.fromBlocks M 0 0 S).submatrix Sum.inl Sum.inl = M := by ext; rfl
  have h2 : (Matrix.fromBlocks M 0 0 S).submatrix Sum.inr Sum.inr = S := by ext; rfl
  exact ⟨h1 ▸ h.submatrix Sum.inl_injective, h2 ▸ h.submatrix Sum.inr_injective⟩

open scoped Matrix.Norms.L2Operator in
private lemma exp_mem_eball {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    M ∈ Metric.eball (0 : Matrix n n ℝ) (NormedSpace.expSeries ℝ (Matrix n n ℝ)).radius := by
  rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

private lemma exp_add_smul {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (a b : ℝ) :
    exp (a • H) * exp (b • H) = exp ((a + b) • H) := by
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _), ← add_smul]

/-- Given any subspace `W` of `EuclideanSpace ℝ (Fin d)` of dimension `r` with `r + q = d`,
constructs orthonormal basis matrices `E : Matrix (Fin d) (Fin r) ℝ` for `W` and
`Z : Matrix (Fin d) (Fin q) ℝ` for `Wᗮ`. -/
private lemma exists_orthonormal_subspace_matrices {d r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hr : Module.finrank ℝ W = r) (hrq : r + q = d) :
    ∃ (E : Matrix (Fin d) (Fin r) ℝ) (Z : Matrix (Fin d) (Fin q) ℝ),
      Eᵀ * E = 1 ∧ Zᵀ * Z = 1 ∧ Eᵀ * Z = 0 ∧ E * Eᵀ + Z * Zᵀ = 1 ∧
      ∀ v : Fin d → ℝ, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) ∈ W → Zᵀ *ᵥ v = 0 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hq : Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = q := by
    have hsum := W.finrank_add_finrank_orthogonal
    omega
  let bE : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hr)
  let bZ : OrthonormalBasis (Fin q) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hq)
  let E : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j ↦ ((bE j : EuclideanSpace ℝ (Fin d))).ofLp i
  let Z : Matrix (Fin d) (Fin q) ℝ := Matrix.of fun i k ↦ ((bZ k : EuclideanSpace ℝ (Fin d))).ofLp i
  have hinner_eq (x y : EuclideanSpace ℝ (Fin d)) :
      ∑ i : Fin d, x.ofLp i * y.ofLp i = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hEE : Eᵀ * E = 1 := by
    ext j₁ j₂
    change (∑ i : Fin d, ((bE j₁ : EuclideanSpace ℝ (Fin d))).ofLp i *
      ((bE j₂ : EuclideanSpace ℝ (Fin d))).ofLp i) = _
    rw [hinner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.mp bE.orthonormal]
    simp [Matrix.one_apply]
  have hZZ : Zᵀ * Z = 1 := by
    ext k₁ k₂
    change (∑ i : Fin d, ((bZ k₁ : EuclideanSpace ℝ (Fin d))).ofLp i *
      ((bZ k₂ : EuclideanSpace ℝ (Fin d))).ofLp i) = _
    rw [hinner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.mp bZ.orthonormal]
    simp [Matrix.one_apply]
  have hEZ : Eᵀ * Z = 0 := by
    ext j k
    change (∑ i : Fin d, ((bE j : EuclideanSpace ℝ (Fin d))).ofLp i *
      ((bZ k : EuclideanSpace ℝ (Fin d))).ofLp i) = 0
    rw [hinner_eq]
    exact Submodule.inner_right_of_mem_orthogonal (bE j).2 (bZ k).2
  have hZE : Zᵀ * E = 0 := by
    rw [← transpose_zero, ← hEZ, transpose_mul, transpose_transpose]
  let e : Fin r ⊕ Fin q ≃ Fin d := finSumFinEquiv.trans (finCongr hrq)
  let Q : Matrix (Fin d) (Fin r ⊕ Fin q) ℝ := Matrix.of fun i ↦ Sum.elim (E i) (Z i)
  have hQtQ : Qᵀ * Q = 1 := by
    ext s₁ s₂
    cases s₁ with
    | inl j₁ =>
      cases s₂ with
      | inl j₂ =>
        simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
          congrFun (congrFun hEE j₁) j₂
      | inr k₂ =>
        simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
          congrFun (congrFun hEZ j₁) k₂
    | inr k₁ =>
      cases s₂ with
      | inl j₂ =>
        simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
          congrFun (congrFun hZE k₁) j₂
      | inr k₂ =>
        simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
          congrFun (congrFun hZZ k₁) k₂
  let Qsq : Matrix (Fin d) (Fin d) ℝ := Q.submatrix id e.symm
  have hQsq_t : Qsqᵀ * Qsq = 1 := by
    ext i₁ i₂
    simpa [Qsq, Matrix.mul_apply, transpose_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun hQtQ (e.symm i₁)) (e.symm i₂)
  have hQsq_mul : Qsq * Qsqᵀ = 1 := mul_eq_one_comm.mp hQsq_t
  have hproj : E * Eᵀ + Z * Zᵀ = 1 := by
    ext i₁ i₂
    have h1 := congrFun (congrFun hQsq_mul i₁) i₂
    simp only [Qsq, submatrix_apply, transpose_apply, id_eq, Matrix.mul_apply] at h1
    have hsum : (∑ j : Fin d, Q i₁ (e.symm j) * Q i₂ (e.symm j)) =
        ∑ s : Fin r ⊕ Fin q, Q i₁ s * Q i₂ s :=
      e.symm.sum_comp (fun s ↦ Q i₁ s * Q i₂ s)
    rw [hsum, Fintype.sum_sum_type] at h1
    simpa [Q, Matrix.add_apply, Matrix.mul_apply, transpose_apply, Function.swap_def] using h1
  refine ⟨E, Z, hEE, hZZ, hEZ, hproj, fun v hv ↦ ?_⟩
  ext k
  change (∑ i : Fin d, ((bZ k : EuclideanSpace ℝ (Fin d))).ofLp i *
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)).ofLp i) = 0
  rw [hinner_eq]
  exact Submodule.inner_left_of_mem_orthogonal hv (bZ k).2

end Helpers

/-! ### 1. Action map, admissible base, and SPD/unit-determinant feasibility -/

section ActionMapAndBase

/-- The visible linear action map $\pi_A : \mathscr{P}_d \to \mathbb{R}^{d \times m}$ defined by
$\pi_A(P) = P A$. -/
def actionMap {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (P : DetOneSPD d) :
    Matrix (Fin d) (Fin m) ℝ :=
  ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * A

/-- Unapplied definitional equality for `actionMap`. -/
theorem actionMap_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    actionMap A =
      fun P : DetOneSPD d ↦ ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * A := by
  rfl

@[simp]
theorem actionMap_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (P : DetOneSPD d) :
    actionMap A P = ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * A := by
  rfl

/-- The admissible action base $\mathcal{B}_A = \{B \in \mathbb{R}^{d \times m} :
A^\top B \in \mathrm{SPD}^m\}$. -/
@[ext]
structure ActionBase {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) where
  /-- The underlying $d \times m$ action target matrix. -/
  val : Matrix (Fin d) (Fin m) ℝ
  /-- Symmetric positive definiteness of $A^\top B$. -/
  posDef : (Aᵀ * val).PosDef

/-- Coercion from `ActionBase A` to `Matrix (Fin d) (Fin m) ℝ`. -/
scoped instance instCoeOutActionBase {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} :
    CoeOut (ActionBase A) (Matrix (Fin d) (Fin m) ℝ) :=
  ⟨ActionBase.val⟩

namespace ActionBase

@[simp]
theorem coe_mk {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} (B : Matrix (Fin d) (Fin m) ℝ)
    (hB : (Aᵀ * B).PosDef) : ((⟨B, hB⟩ : ActionBase A) : Matrix (Fin d) (Fin m) ℝ) = B :=
  rfl

/-- Injectivity of the coercion from `ActionBase A` to ambient matrices. -/
theorem val_injective {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} :
    Function.Injective (ActionBase.val : ActionBase A → Matrix (Fin d) (Fin m) ℝ) :=
  fun _ _ h ↦ ActionBase.ext h

/-- Symmetry identity $B^\top A = A^\top B$ for every $B \in \mathcal{B}_A$. -/
theorem transpose_mul_eq {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} (B : ActionBase A) :
    (B : Matrix (Fin d) (Fin m) ℝ)ᵀ * A = Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
  simpa [transpose_mul, transpose_transpose] using isHermitian_transpose_eq B.posDef.1

end ActionBase

/-- The linear subspace $\{B \in \mathbb{R}^{d \times m} : (A^\top B)^\top = A^\top B\}$ in which
the admissible action base $\mathcal{B}_A$ sits as an open cone. -/
def ActionSymSubspace {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin m) ℝ) where
  carrier := {B | (Aᵀ * B)ᵀ = Aᵀ * B}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (Aᵀ * (X + Y))ᵀ = Aᵀ * (X + Y)
    rw [Matrix.mul_add, transpose_add, hX, hY]
  smul_mem' c {X} hX := by
    change (Aᵀ * (c • X))ᵀ = Aᵀ * (c • X)
    rw [Matrix.mul_smul, transpose_smul, hX]

/-- Definitional equality for the carrier of `ActionSymSubspace`. -/
theorem actionSymSubspace_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    (ActionSymSubspace A : Set (Matrix (Fin d) (Fin m) ℝ)) = {B | (Aᵀ * B)ᵀ = Aᵀ * B} := by
  rfl

@[simp]
theorem mem_actionSymSubspace_iff {d m : ℕ} {A B : Matrix (Fin d) (Fin m) ℝ} :
    B ∈ ActionSymSubspace A ↔ (Aᵀ * B)ᵀ = Aᵀ * B := by
  rfl

/-- Every $B \in \mathcal{B}_A$ belongs to `ActionSymSubspace A`. -/
theorem ActionBase.mem_actionSymSubspace {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (B : ActionBase A) : (B : Matrix (Fin d) (Fin m) ℝ) ∈ ActionSymSubspace A :=
  isHermitian_transpose_eq B.posDef.1

/-- The admissible cone $\{B \in \mathrm{ActionSymSubspace}(A) : A^\top B \in \mathrm{SPD}^m\}$ is
open in `ActionSymSubspace A`. -/
theorem isOpen_actionBase_symSubspace {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    IsOpen {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  let f : ActionSymSubspace A → selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := fun B ↦
    ⟨Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ), by
      change IsSelfAdjoint (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ))
      rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact B.2⟩
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_const.matrix_mul continuous_subtype_val) _
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf

/-- The determinant-one SPD action fiber $\mathcal{P}_A(B) = \{P \in \mathscr{P}_d : P A = B\}$. -/
def ActionFiber {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) : Set (DetOneSPD d) :=
  {P : DetOneSPD d | actionMap A P = B}

/-- Definitional equality for `ActionFiber`. -/
theorem actionFiber_def {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    ActionFiber A B = {P : DetOneSPD d | actionMap A P = B} := by
  rfl

@[simp]
theorem mem_actionFiber_iff {d m : ℕ} {A B : Matrix (Fin d) (Fin m) ℝ} {P : DetOneSPD d} :
    P ∈ ActionFiber A B ↔ actionMap A P = B := by
  rfl

/-- For full-column-rank $A \in \mathbb{R}^{d \times m}$, an SPD solution $P \in \mathrm{SPD}^d$ to
$P A = B$ exists if and only if $A^\top B \in \mathrm{SPD}^m$. -/
theorem exists_posDef_mul_eq_iff {d m : ℕ} {A B : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) :
    (∃ P : PosDefMatrix (Fin d), (P : Matrix (Fin d) (Fin d) ℝ) * A = B) ↔ (Aᵀ * B).PosDef := by
  constructor
  · rintro ⟨P, rfl⟩
    rw [← Matrix.mul_assoc]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      P.prop.conjTranspose_mul_mul_same hA
  · intro hW
    set W : Matrix (Fin m) (Fin m) ℝ := Aᵀ * B
    have hWt : Bᵀ * A = W := by
      simpa [W, transpose_mul, transpose_transpose] using isHermitian_transpose_eq hW.1
    have hWinv : W⁻¹.PosDef := hW.inv
    have hAtA : (Aᵀ * A).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
        (PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef).conjTranspose_mul_mul_same hA
    let P_orth : Matrix (Fin d) (Fin d) ℝ := 1 - A * (Aᵀ * A)⁻¹ * Aᵀ
    have hP_orthA : P_orth * A = 0 := by
      dsimp [P_orth]
      rw [Matrix.sub_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      rw [nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hAtA.isUnit), Matrix.mul_one, sub_self]
    let P_mat : Matrix (Fin d) (Fin d) ℝ := B * W⁻¹ * Bᵀ + P_orthᵀ * P_orth
    have hPA : P_mat * A = B := by
      dsimp [P_mat]
      rw [Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      rw [hWt, nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hW.isUnit), Matrix.mul_one,
        hP_orthA, Matrix.mul_zero, add_zero]
    have hP_psd : P_mat.PosSemidef := by
      have h1 : (B * W⁻¹ * Bᵀ).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hWinv.posSemidef.conjTranspose_mul_mul_same Bᵀ
      have h2 : (P_orthᵀ * P_orth).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_orth
      exact h1.add h2
    have hP_pos : P_mat.PosDef := by
      refine hP_psd.posDef_iff_mulVec_injective.mpr fun x₁ x₂ hx₁₂ ↦ sub_eq_zero.mp ?_
      set x : Fin d → ℝ := x₁ - x₂
      have hPx : P_mat *ᵥ x = 0 := by rw [mulVec_sub, hx₁₂, sub_self]
      have hdot : x ⬝ᵥ (P_mat *ᵥ x) = 0 := by rw [hPx, dotProduct_zero]
      have hexp : x ⬝ᵥ (P_mat *ᵥ x) =
          (Bᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Bᵀ *ᵥ x)) + (P_orth *ᵥ x) ⬝ᵥ (P_orth *ᵥ x) := by
        dsimp [P_mat]
        rw [add_mulVec, dotProduct_add]
        congr 1
        · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
          congr 1
          exact (mulVec_transpose B x).symm
        · rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose]
      rw [hexp] at hdot
      have hnn1 : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
        simpa using hWinv.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ x)
      have hnn2 : 0 ≤ (P_orth *ᵥ x) ⬝ᵥ (P_orth *ᵥ x) := dotProduct_self_star_nonneg (P_orth *ᵥ x)
      have hBx : Bᵀ *ᵥ x = 0 := by
        by_contra hne
        have hp : 0 < (Bᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
          simpa using hWinv.dotProduct_mulVec_pos hne
        linarith
      have hP_orthx : P_orth *ᵥ x = 0 :=
        dotProduct_self_eq_zero.mp (by linarith)
      have hx_eq : x = A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ x) := by
        have hsub : x - (A * (Aᵀ * A)⁻¹ * Aᵀ) *ᵥ x = 0 := by
          simpa [P_orth, sub_mulVec, one_mulVec] using hP_orthx
        conv_lhs => rw [sub_eq_zero.mp hsub]
        rw [Matrix.mul_assoc, mulVec_mulVec]
      have hu0 : W *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ x) = 0 := by
        rw [← hWt, ← mulVec_mulVec, ← hx_eq, hBx]
      have hu : ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ x = 0 :=
        hW.mulVec_injective (by rw [hu0, mulVec_zero])
      rw [hx_eq, hu, mulVec_zero]
    exact ⟨⟨P_mat, hP_pos⟩, hPA⟩

end ActionMapAndBase

/-! ### 2. Orthonormal action frame (`ActionFrame`) and unconditional existence -/

section ActionFrame

/-- A thin orthonormal factorization $A = U C$ (`IsUnit C`, $U^\top U = I_m$) together with an
orthonormal basis $V \in \mathbb{R}^{d \times n}$ of $(\mathrm{col}\, A)^\perp$ satisfying
$m + n = d$, $n > 0$, and $U U^\top + V V^\top = I_d$. -/
structure ActionFrame {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) where
  /-- Ambient dimension decomposition $m + n = d$. -/
  dim_add : m + n = d
  /-- Nonempty hidden complement dimension $n > 0$. -/
  hn_pos : 0 < n
  /-- Orthonormal visible column frame $U \in \mathbb{R}^{d \times m}$. -/
  U : Matrix (Fin d) (Fin m) ℝ
  /-- Orthonormal hidden complement frame $V \in \mathbb{R}^{d \times n}$. -/
  V : Matrix (Fin d) (Fin n) ℝ
  /-- Invertible visible coordinate factor $C \in \mathrm{GL}_m(\mathbb{R})$. -/
  C : Matrix (Fin m) (Fin m) ℝ
  /-- Invertibility of $C$. -/
  isUnit_C : IsUnit C
  /-- Thin factorization $U C = A$. -/
  fac_A : U * C = A
  /-- Orthonormality of $U$. -/
  orth_U : Uᵀ * U = 1
  /-- Orthonormality of $V$. -/
  orth_V : Vᵀ * V = 1
  /-- Mutual orthogonality $U^\top V = 0$. -/
  orth_UV : Uᵀ * V = 0
  /-- Resolution of the identity $U U^\top + V V^\top = I_d$. -/
  proj_sum : U * Uᵀ + V * Vᵀ = 1

/-- Every full-column-rank matrix $A \in \mathbb{R}^{d \times m}$ with $m + n = d$ and $n > 0$
admits an `ActionFrame`. -/
theorem exists_actionFrame {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hmn : m + n = d) (hn : 0 < n) :
    Nonempty (ActionFrame (n := n) A) := by
  let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin A)
  have hf_inj : Function.Injective f :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective.comp hA
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range f
  have hm : Module.finrank ℝ W = m := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf_inj).symm, Module.finrank_fin_fun]
  obtain ⟨U, V, hUU, hVV, hUV, hproj, hZ_orth⟩ :=
    exists_orthonormal_subspace_matrices W hm hmn
  have hVtA : Vᵀ * A = 0 := by
    ext k j
    have hj : (WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin d)) ∈ W :=
      ⟨Pi.single j 1, by
        ext i
        simp [f, Matrix.mulVec_single]⟩
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hZ_orth _ hj) k
  let C : Matrix (Fin m) (Fin m) ℝ := Uᵀ * A
  have hUC : U * C = A := by
    calc U * (Uᵀ * A) = (U * Uᵀ + V * Vᵀ) * A - V * (Vᵀ * A) := by
          rw [Matrix.add_mul, Matrix.mul_assoc U, Matrix.mul_assoc V, add_sub_cancel_right]
      _ = A := by rw [hproj, Matrix.one_mul, hVtA, Matrix.mul_zero, sub_zero]
  have hC_unit : IsUnit C := by
    refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ hA ?_
    rw [← hUC, ← mulVec_mulVec, hxy, mulVec_mulVec]
  exact ⟨{
    dim_add := hmn
    hn_pos := hn
    U := U
    V := V
    C := C
    isUnit_C := hC_unit
    fac_A := hUC
    orth_U := hUU
    orth_V := hVV
    orth_UV := hUV
    proj_sum := hproj
  }⟩

namespace ActionFrame

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} (F : ActionFrame (n := n) A)

/-- Strict inequality $m < d$ implied by $m + n = d$ and $n > 0$. -/
theorem dim_lt (F : ActionFrame (n := n) A) : m < d := by
  have h1 := F.dim_add
  have h2 := F.hn_pos
  omega

/-- Full column rank of $A$ implied by an `ActionFrame`. -/
theorem mulVec_injective (F : ActionFrame (n := n) A) : Function.Injective A.mulVec := by
  intro x y hxy
  refine (Matrix.mulVec_injective_iff_isUnit.mpr F.isUnit_C) ?_
  have h1 : F.Uᵀ *ᵥ ((F.U * F.C) *ᵥ x) = F.Uᵀ *ᵥ ((F.U * F.C) *ᵥ y) := by
    rw [F.fac_A, hxy]
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, F.orth_U] using h1

theorem orth_VU : F.Vᵀ * F.U = 0 := by
  rw [← transpose_zero, ← F.orth_UV, transpose_mul, transpose_transpose]

theorem mul_C_inv : F.C * F.C⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp F.isUnit_C)

theorem C_inv_mul : F.C⁻¹ * F.C = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp F.isUnit_C)

theorem isUnit_C_inv : IsUnit F.C⁻¹ :=
  (isUnit_nonsing_inv_iff).mpr F.isUnit_C

theorem transpose_U_mul_A : F.Uᵀ * A = F.C := by
  calc F.Uᵀ * A = F.Uᵀ * (F.U * F.C) := congrArg (F.Uᵀ * ·) F.fac_A.symm
    _ = (F.Uᵀ * F.U) * F.C := (Matrix.mul_assoc _ _ _).symm
    _ = F.C := by rw [F.orth_U, Matrix.one_mul]

theorem transpose_V_mul_A : F.Vᵀ * A = 0 := by
  calc F.Vᵀ * A = F.Vᵀ * (F.U * F.C) := congrArg (F.Vᵀ * ·) F.fac_A.symm
    _ = (F.Vᵀ * F.U) * F.C := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [F.orth_VU, Matrix.zero_mul]

theorem A_mul_C_inv : A * F.C⁻¹ = F.U := by
  calc A * F.C⁻¹ = (F.U * F.C) * F.C⁻¹ := congrArg (· * F.C⁻¹) F.fac_A.symm
    _ = F.U * (F.C * F.C⁻¹) := Matrix.mul_assoc _ _ _
    _ = F.U := by rw [F.mul_C_inv, Matrix.mul_one]

/-- The ambient block-orthogonal matrix $Q = [U, V] : \mathbb{R}^{d \times (m \oplus n)}$. -/
def Q : Matrix (Fin d) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i ↦ Sum.elim (F.U i) (F.V i)

/-- Definitional equality for `ActionFrame.Q`. -/
theorem Q_def : F.Q = Matrix.of fun i ↦ Sum.elim (F.U i) (F.V i) := by
  rfl

@[simp]
theorem Q_apply_inl (i : Fin d) (j : Fin m) : F.Q i (Sum.inl j) = F.U i j := by
  rfl

@[simp]
theorem Q_apply_inr (i : Fin d) (k : Fin n) : F.Q i (Sum.inr k) = F.V i k := by
  rfl

/-- Orthonormality $Q^\top Q = I_{m \oplus n}$. -/
@[simp]
theorem transpose_Q_mul_Q : F.Qᵀ * F.Q = 1 := by
  ext s₁ s₂
  cases s₁ with
  | inl j₁ =>
    cases s₂ with
    | inl j₂ =>
      simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun F.orth_U j₁) j₂
    | inr k₂ =>
      simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun F.orth_UV j₁) k₂
  | inr k₁ =>
    cases s₂ with
    | inl j₂ =>
      simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun (orth_VU F) k₁) j₂
    | inr k₂ =>
      simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun F.orth_V k₁) k₂

/-- Resolution of the identity $Q Q^\top = I_d$. -/
@[simp]
theorem Q_mul_transpose_Q : F.Q * F.Qᵀ = 1 := by
  ext i₁ i₂
  rw [← F.proj_sum, Matrix.add_apply]
  simp [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Fintype.sum_sum_type]

/-- Canonical index equivalence `(Fin m ⊕ Fin n) ≃ Fin d` associated with `F.dim_add`. -/
def indexEquiv : Fin m ⊕ Fin n ≃ Fin d :=
  finSumFinEquiv.trans (finCongr F.dim_add)

/-- Orthogonal conjugation `X ↦ F.Q * X * F.Qᵀ` as an `ℝ`-algebra isomorphism between
$(m \oplus n) \times (m \oplus n)$ and $d \times d$ matrices. -/
def conjQAlgEquiv :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ ≃ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := F.Q * X * F.Qᵀ
  invFun Y := F.Qᵀ * Y * F.Q
  left_inv X := by
    simp only [Matrix.mul_assoc]
    rw [F.transpose_Q_mul_Q, Matrix.mul_one, ← Matrix.mul_assoc F.Qᵀ F.Q,
      F.transpose_Q_mul_Q, Matrix.one_mul]
  right_inv Y := by
    simp only [Matrix.mul_assoc]
    rw [F.Q_mul_transpose_Q, Matrix.mul_one, ← Matrix.mul_assoc F.Q F.Qᵀ,
      F.Q_mul_transpose_Q, Matrix.one_mul]
  map_mul' X₁ X₂ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul]
  map_add' X₁ X₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, F.Q_mul_transpose_Q]

/-- Orthogonal conjugation by `F.Q` preserves matrix determinants. -/
theorem det_conj_Q (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    (F.Q * X * F.Qᵀ).det = X.det := by
  let e := F.indexEquiv
  let Qsq : Matrix (Fin d) (Fin d) ℝ := F.Q.submatrix id e.symm
  have hQsq_t : Qsqᵀ * Qsq = 1 := by
    ext i₁ i₂
    simpa [Qsq, Matrix.mul_apply, transpose_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun F.transpose_Q_mul_Q (e.symm i₁)) (e.symm i₂)
  have hQsq_det : Qsq.det ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] using
      congrArg Matrix.det hQsq_t
  have h_eq : F.Q * X * F.Qᵀ = Qsq * X.submatrix e.symm e.symm * Qsqᵀ := by
    ext i₁ i₂
    simp only [Qsq, Matrix.mul_apply, submatrix_apply, transpose_apply, id_eq]
    refine Eq.symm <| (e.symm.sum_comp
      (fun s₂ ↦ (∑ j_1, F.Q i₁ (e.symm j_1) * X (e.symm j_1) s₂) * F.Q i₂ s₂)).trans ?_
    exact Finset.sum_congr rfl fun s₂ _ ↦
      congrArg (· * F.Q i₂ s₂) (e.symm.sum_comp (fun s₁ ↦ F.Q i₁ s₁ * X s₁ s₂))
  rw [h_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_submatrix_equiv_self]
  calc Qsq.det * X.det * Qsq.det = Qsq.det ^ 2 * X.det := by ring
    _ = X.det := by rw [hQsq_det, one_mul]

/-- Orthogonal conjugation by `F.Q` preserves trace. -/
theorem trace_conj_Q (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    (F.Q * X * F.Qᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, F.transpose_Q_mul_Q, Matrix.one_mul]

/-- Orthogonal conjugation by `F.Q` preserves squared Frobenius norm. -/
theorem frobNormSq_conj_Q (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    frobNormSq (F.Q * X * F.Qᵀ) = frobNormSq X := by
  rw [PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
  have hmul : (F.Q * X * F.Qᵀ)ᵀ * (F.Q * X * F.Qᵀ) = F.Q * (Xᵀ * X) * F.Qᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul]
  rw [hmul, F.trace_conj_Q]

/-- Orthogonal conjugation by `F.Q` preserves Frobenius norm. -/
theorem frobNorm_conj_Q (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    frobNorm (F.Q * X * F.Qᵀ) = frobNorm X := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def, F.frobNormSq_conj_Q]

/-- Orthogonal conjugation by `F.Q` preserves positive definiteness. -/
theorem posDef_conj_Q_iff (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    (F.Q * X * F.Qᵀ).PosDef ↔ X.PosDef := by
  constructor
  · intro h
    have hinj : Function.Injective F.Q.mulVec := fun u v huv ↦ by
      have := congrArg F.Qᵀ.mulVec huv
      simpa [mulVec_mulVec, F.transpose_Q_mul_Q] using this
    have h1 : (F.Qᵀ * (F.Q * X * F.Qᵀ) * F.Q).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same hinj
    have h2 : F.Qᵀ * (F.Q * X * F.Qᵀ) * F.Q = X := F.conjQAlgEquiv.left_inv X
    rwa [h2] at h1
  · intro h
    have hinj : Function.Injective F.Qᵀ.mulVec := fun u v huv ↦ by
      have := congrArg F.Q.mulVec huv
      simpa [mulVec_mulVec, F.Q_mul_transpose_Q] using this
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc] using
      h.conjTranspose_mul_mul_same hinj

/-- Orthogonal conjugation by `F.Q` commutes with the matrix exponential. -/
theorem exp_conj_Q (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    F.Q * exp X * F.Qᵀ = exp (F.Q * X * F.Qᵀ) := by
  open scoped Matrix.Norms.L2Operator in
  let f : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →A[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { F.conjQAlgEquiv.toAlgHom with
      cont := F.conjQAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous }
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous X (exp_mem_eball X)

/-- Orthogonal conjugation by `F.Q` commutes with `cfc Real.log` on SPD matrices. -/
theorem cfc_log_conj_Q {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : X.PosDef) :
    cfc Real.log (F.Q * X * F.Qᵀ) = F.Q * cfc Real.log X * F.Qᵀ := by
  have hlog : (F.Q * cfc Real.log X * F.Qᵀ).IsHermitian := by
    refine isHermitian_of_transpose_eq ?_
    simp [transpose_mul, isHermitian_transpose_eq (isHermitian_cfc_log X), Matrix.mul_assoc]
  conv_lhs => rw [← hX.exp_cfc_log, F.exp_conj_Q]
  exact hlog.cfc_log_exp

/-- Orthogonal conjugation by `F.Q` commutes with real matrix powers on SPD matrices. -/
theorem rpow_conj_Q {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : X.PosDef) (s : ℝ) :
    (F.Q * X * F.Qᵀ) ^ s = F.Q * (X ^ s) * F.Qᵀ := by
  have hQX : (F.Q * X * F.Qᵀ).PosDef := (F.posDef_conj_Q_iff X).mpr hX
  rw [hQX.rpow_eq_exp_smul_cfc_log, hX.rpow_eq_exp_smul_cfc_log, F.cfc_log_conj_Q hX,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← F.exp_conj_Q]

/-- Orthogonal conjugation `X ↦ F.Q * X * F.Qᵀ` on `PosDefMatrix`. -/
def congrQ (X : PosDefMatrix (Fin m ⊕ Fin n)) : PosDefMatrix (Fin d) :=
  ⟨F.Q * (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) * F.Qᵀ,
    (F.posDef_conj_Q_iff _).mpr X.prop⟩

@[simp]
theorem coe_congrQ (X : PosDefMatrix (Fin m ⊕ Fin n)) :
    (F.congrQ X : Matrix (Fin d) (Fin d) ℝ) =
      F.Q * (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) * F.Qᵀ := by
  rfl

@[simp]
theorem congrQ_one : F.congrQ 1 = 1 := by
  ext : 1
  simp [F.Q_mul_transpose_Q]

/-- `F.congrQ` preserves the affine-invariant Riemannian distance. -/
theorem dist_congrQ (X Y : PosDefMatrix (Fin m ⊕ Fin n)) :
    dist (F.congrQ X) (F.congrQ Y) = dist X Y := by
  let Xm : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := X
  let Ym : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Y
  rw [PosDefMatrix.dist_def, PosDefMatrix.dist_def, coe_congrQ, coe_congrQ,
    F.rpow_conj_Q X.prop]
  have hmul : (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) * (F.Q * Ym * F.Qᵀ) *
      (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) =
      F.Q * (Xm ^ (-(1 / 2 : ℝ)) * Ym * Xm ^ (-(1 / 2 : ℝ))) * F.Qᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul,
      ← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul]
  have hinner_pos : (Xm ^ (-(1 / 2 : ℝ)) * Ym * Xm ^ (-(1 / 2 : ℝ))).PosDef := by
    have hXnh := X.invSqrt.prop
    rw [PosDefMatrix.coe_invSqrt] at hXnh
    simpa only [Xm, Ym, ← conjTranspose_eq_transpose_of_trivial, hXnh.1.eq] using
      Y.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hXnh.isUnit)
  change frobNorm (cfc Real.log ((F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) * (F.Q * Ym * F.Qᵀ) *
    (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ))) =
    frobNorm (cfc Real.log (Xm ^ (-(1 / 2 : ℝ)) * Ym * Xm ^ (-(1 / 2 : ℝ))))
  rw [hmul, F.cfc_log_conj_Q hinner_pos, F.frobNorm_conj_Q]

/-- `F.congrQ` commutes with affine-invariant geodesics for all $t \in \mathbb{R}$. -/
theorem congrQ_geodesic (X Y : PosDefMatrix (Fin m ⊕ Fin n)) (t : ℝ) :
    F.congrQ (PosDefMatrix.geodesic X Y t) = PosDefMatrix.geodesic (F.congrQ X) (F.congrQ Y) t := by
  let Xm : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := X
  let Ym : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Y
  ext : 1
  rw [coe_congrQ, PosDefMatrix.coe_geodesic, PosDefMatrix.coe_geodesic, coe_congrQ, coe_congrQ,
    F.rpow_conj_Q X.prop (1 / 2), F.rpow_conj_Q X.prop (-(1 / 2))]
  have hmul : (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) * (F.Q * Ym * F.Qᵀ) *
      (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) =
      F.Q * (Xm ^ (-(1 / 2 : ℝ)) * Ym * Xm ^ (-(1 / 2 : ℝ))) * F.Qᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul,
      ← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul]
  have hinner_pos : (Xm ^ (-(1 / 2 : ℝ)) * Ym * Xm ^ (-(1 / 2 : ℝ))).PosDef := by
    have hXnh := X.invSqrt.prop
    rw [PosDefMatrix.coe_invSqrt] at hXnh
    simpa only [Xm, Ym, ← conjTranspose_eq_transpose_of_trivial, hXnh.1.eq] using
      Y.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hXnh.isUnit)
  change F.Q * (Xm ^ (1 / 2 : ℝ) * exp (t • cfc Real.log (Xm ^ (-(1 / 2 : ℝ)) * Ym *
    Xm ^ (-(1 / 2 : ℝ)))) * Xm ^ (1 / 2 : ℝ)) * F.Qᵀ =
    (F.Q * Xm ^ (1 / 2 : ℝ) * F.Qᵀ) * exp (t • cfc Real.log
      ((F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ) * (F.Q * Ym * F.Qᵀ) *
        (F.Q * Xm ^ (-(1 / 2 : ℝ)) * F.Qᵀ))) * (F.Q * Xm ^ (1 / 2 : ℝ) * F.Qᵀ)
  rw [hmul, F.cfc_log_conj_Q hinner_pos, ← Matrix.smul_mul, ← Matrix.mul_smul, ← F.exp_conj_Q]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul,
    ← Matrix.mul_assoc F.Qᵀ F.Q, F.transpose_Q_mul_Q, Matrix.one_mul]

end ActionFrame

end ActionFrame

end Papers.arxiv_2607_06723
