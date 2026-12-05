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

public import Papers.arxiv_2607_06723.CanonicalController

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Active-Subspace Reduction and Unconstrained SPD Scale Comparison

This module formalizes Section 5.1 (Active reduction, ,
, Appendix B.1) and Section 5.2 (Scale and reference) of
`arXiv:2607.06723` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.activeSubspace`,
  `Papers.arxiv_2607_06723.finrank_activeSubspace_le`,
  `Papers.arxiv_2607_06723.ActiveDecomposition`,
  `Papers.arxiv_2607_06723.exists_activeDecomposition`,
  `Papers.arxiv_2607_06723.ActiveDecomposition.reflectMatrix`: the active subspace
  $W = \mathrm{span}(\mathrm{col}\, A, \mathrm{col}\, B)$ of dimension $r \le 2m$, orthonormal
  splitting $Q_{\mathrm{act}} = [E, Z]$ with $r + q = d$, and reflection $J = EE^\top - ZZ^\top$.
* `Papers.arxiv_2607_06723.reflectMatrix_conj_canonicalController`,
  `Papers.arxiv_2607_06723.activeControllerCore`,
  `Papers.arxiv_2607_06723.inactiveControllerBlock`,
  `Papers.arxiv_2607_06723.canonicalController_eq_active_add_inactive`,
  `Papers.arxiv_2607_06723.exists_detOneSPD_mem_actionFiber_of_active_blocks`: reflection
  invariance $J s_A(B) J = s_A(B)$, vanishing cross blocks, block splitting, and converse lifting.
* `Papers.arxiv_2607_06723.frobNorm_cfc_log_ge_sq_trace_div`,
  `Papers.arxiv_2607_06723.canonicalController_active_reduction`: scalar log-trace Cauchy-Schwarz
  bound on the inactive block and the active-subspace reduction
  $s_A(B) = H_\star \oplus (\det H_\star)^{-1/q} I_q$ solving the reduced variational problem
  –.
* `Papers.arxiv_2607_06723.unconstrainedActionFiber`,
  `Papers.arxiv_2607_06723.unconstrainedActionFiber_nonempty_isClosed_isGeodesicallyConvex`,
  `Papers.arxiv_2607_06723.unconstrainedCanonicalController`,
  `Papers.arxiv_2607_06723.unconstrainedCanonicalController_eq_active_add_proj`,
  `Papers.arxiv_2607_06723.smul_posDef_notMem_unconstrainedActionFiber`: unconstrained SPD
  projection, inactive block $I_q$ without determinant compensation, and rescaling gauge
  comparison (`06_spd_action_bundle.tex:180-189`).

## Source correspondence

* `sections/06_spd_action_bundle.tex`:
  , , and Section 5.2
  (`06_spd_action_bundle.tex:153-189`).
* `appendix/b_action_bundle.tex`:
  Appendix B.1 (`b_action_bundle.tex:199-230`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open NormedSpace (exp)
open scoped Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm frobNormSq)

/-! ### Private linear-algebraic and block-matrix helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • H).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma posDef_fromBlocks_diag {r q : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    {C : Matrix (Fin q) (Fin q) ℝ} (hH : H.PosDef) (hC : C.PosDef) :
    (fromBlocks H 0 0 C).PosDef := by
  let : NormedAlgebra ℚ (Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [← hH.exp_cfc_log, ← hC.exp_cfc_log, ← Matrix.exp_fromBlocks_diagonal]
  exact (Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log H) (by simp)
    (isHermitian_cfc_log C)).posDef_exp

private lemma cfc_log_fromBlocks_diag {r q : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    {C : Matrix (Fin q) (Fin q) ℝ} (hH : H.PosDef) (hC : C.PosDef) :
    cfc Real.log (fromBlocks H 0 0 C) = fromBlocks (cfc Real.log H) 0 0 (cfc Real.log C) := by
  let : NormedAlgebra ℚ (Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  have hh : (fromBlocks (cfc Real.log H) 0 0 (cfc Real.log C)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log H) (by simp) (isHermitian_cfc_log C)
  rw [← show exp (fromBlocks (cfc Real.log H) 0 0 (cfc Real.log C)) = fromBlocks H 0 0 C by
    rw [Matrix.exp_fromBlocks_diagonal, hH.exp_cfc_log, hC.exp_cfc_log], hh.cfc_log_exp]

private lemma cfc_log_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    cfc Real.log (1 : Matrix ι ι ℝ) = 0 := by
  rw [show (1 : Matrix ι ι ℝ) = exp (0 : Matrix ι ι ℝ) by simp,
    (isHermitian_zero : (0 : Matrix ι ι ℝ).IsHermitian).cfc_log_exp]

private lemma frobNorm_sq_fromBlocks_diag {r q : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) :
    frobNorm (fromBlocks H 0 0 C) ^ 2 = frobNorm H ^ 2 + frobNorm C ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq,
    PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def,
    Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

private lemma exp_mem_eball {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M ∈ Metric.eball (0 : Matrix ι ι ℝ) (NormedSpace.expSeries ℝ (Matrix ι ι ℝ)).radius := by
  rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

private lemma neg_eq_self_eq_zero {α : Type*} [AddCommGroup α] [Module ℝ α] {x : α}
    (h : -x = x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    calc x + x = -x + x := by rw [h]
      _ = 0 := neg_add_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Helpers

/-! ### 1. Active subspace and orthonormal splitting (`06_spd_action_bundle.tex:155-160`) -/

section ActiveSubspace

/-- The active subspace $W = \mathrm{span}(\mathrm{col}\, A, \mathrm{col}\, B) \subseteq
\mathbb{R}^d$ generated by the columns of $A$ and $B$. -/
def activeSubspace {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range (Sum.elim
    (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)))
    (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ B_mat i j : EuclideanSpace ℝ (Fin d)))))

/-- Definitional equality for `activeSubspace`. -/
theorem activeSubspace_def {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    activeSubspace A B_mat = Submodule.span ℝ (Set.range (Sum.elim
      (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)))
      (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ B_mat i j : EuclideanSpace ℝ (Fin d))))) := by
  rfl

/-- Every column of `A` lies in `activeSubspace A B_mat`. -/
theorem col_A_mem_activeSubspace {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)) ∈ activeSubspace A B_mat :=
  Submodule.subset_span ⟨Sum.inl j, rfl⟩

/-- Every column of `B_mat` lies in `activeSubspace A B_mat`. -/
theorem col_B_mem_activeSubspace {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    (WithLp.toLp 2 fun i ↦ B_mat i j : EuclideanSpace ℝ (Fin d)) ∈ activeSubspace A B_mat :=
  Submodule.subset_span ⟨Sum.inr j, rfl⟩

/-- Dimension bound $r = \dim W \le 2m$ for `activeSubspace A B_mat`. -/
theorem finrank_activeSubspace_le {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    Module.finrank ℝ (activeSubspace A B_mat) ≤ 2 * m := by
  let cols : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin d) := Sum.elim
    (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)))
    (fun j : Fin m ↦ (WithLp.toLp 2 fun i ↦ B_mat i j : EuclideanSpace ℝ (Fin d)))
  calc Module.finrank ℝ (activeSubspace A B_mat)
      = Set.finrank ℝ (Set.range cols) := rfl
    _ ≤ Fintype.card (Fin m ⊕ Fin m) := finrank_range_le_card cols
    _ = 2 * m := by simp [two_mul]

/-- Ambient dimension bound $\dim W \le d$ for `activeSubspace A B_mat`. -/
theorem finrank_activeSubspace_le_dim {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    Module.finrank ℝ (activeSubspace A B_mat) ≤ d := by
  simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (activeSubspace A B_mat)

/-- When `A` has full column rank, $m \le \dim W$. -/
theorem le_finrank_activeSubspace {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B_mat : Matrix (Fin d) (Fin m) ℝ) :
    m ≤ Module.finrank ℝ (activeSubspace A B_mat) := by
  let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin A)
  have hf_inj : Function.Injective f :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective.comp hA
  have hrange_le : LinearMap.range f ≤ activeSubspace A B_mat := by
    rintro _ ⟨x, rfl⟩
    have hx : f x = ∑ j : Fin m, x j •
        (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)) := by
      ext i
      simp [f, Matrix.mulVec, dotProduct, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (col_A_mem_activeSubspace A B_mat j)
  have hm_eq : Module.finrank ℝ (LinearMap.range f) = m := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf_inj).symm, Module.finrank_fin_fun]
  simpa [hm_eq] using Submodule.finrank_mono hrange_le

/-- Orthonormal splitting $\mathbb{R}^d = W \oplus W^\perp$ adapted to the active subspace
$W = \mathrm{span}(\mathrm{col}\, A, \mathrm{col}\, B)$ with orthonormal active basis
$E \in \mathbb{R}^{d \times r}$ and inactive complement basis $Z \in \mathbb{R}^{d \times q}$. -/
structure ActiveDecomposition {d m r q : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) where
  /-- Ambient dimension decomposition $r + q = d$. -/
  dim_add : r + q = d
  /-- Orthonormal basis matrix $E \in \mathbb{R}^{d \times r}$ for the active subspace $W$. -/
  E : Matrix (Fin d) (Fin r) ℝ
  /-- Orthonormal basis matrix $Z \in \mathbb{R}^{d \times q}$ for $W^\perp$. -/
  Z : Matrix (Fin d) (Fin q) ℝ
  /-- Orthonormality $E^\top E = I_r$. -/
  orth_E : Eᵀ * E = 1
  /-- Orthonormality $Z^\top Z = I_q$. -/
  orth_Z : Zᵀ * Z = 1
  /-- Mutual orthogonality $E^\top Z = 0$. -/
  orth_EZ : Eᵀ * Z = 0
  /-- Resolution of the identity $E E^\top + Z Z^\top = I_d$. -/
  proj_sum : E * Eᵀ + Z * Zᵀ = 1
  /-- Inactive orthogonality $Z^\top A = 0$. -/
  Z_mul_A : Zᵀ * A = 0
  /-- Inactive orthogonality $Z^\top B = 0$. -/
  Z_mul_B : Zᵀ * B_mat = 0
  /-- Every column of $E$ lies in `activeSubspace A B_mat`. -/
  col_E_mem : ∀ j : Fin r, (WithLp.toLp 2 fun i ↦ E i j) ∈ activeSubspace A B_mat

/-- Every matrix pair `(A, B_mat)` admits an `ActiveDecomposition` with
$r = \dim(\mathrm{activeSubspace}\, A\, B_{\mathrm{mat}})$ and $q = d - r$. -/
theorem exists_activeDecomposition {d m : ℕ} (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    let r := Module.finrank ℝ (activeSubspace A B_mat)
    let q := d - r
    Nonempty (ActiveDecomposition (r := r) (q := q) A B_mat) := by
  intro r q
  let W := activeSubspace A B_mat
  have hrq : r + q = d := Nat.add_sub_of_le (finrank_activeSubspace_le_dim A B_mat)
  have hq : Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = q := by
    have h := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  let bE : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr rfl)
  let bZ : OrthonormalBasis (Fin q) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hq)
  let E : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun i j ↦ ((bE j : EuclideanSpace ℝ (Fin d))).ofLp i
  let Z : Matrix (Fin d) (Fin q) ℝ :=
    Matrix.of fun i k ↦ ((bZ k : EuclideanSpace ℝ (Fin d))).ofLp i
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
    rcases s₁ with j₁ | k₁ <;> rcases s₂ with j₂ | k₂
    · simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun hEE j₁) j₂
    · simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun hEZ j₁) k₂
    · simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun hZE k₁) j₂
    · simpa [Q, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun hZZ k₁) k₂
  let Qsq : Matrix (Fin d) (Fin d) ℝ := Q.submatrix id e.symm
  have hQsq_t : Qsqᵀ * Qsq = 1 := by
    ext i₁ i₂
    simpa [Qsq, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun hQtQ (e.symm i₁)) (e.symm i₂)
  have hQsq_mul : Qsq * Qsqᵀ = 1 := mul_eq_one_comm.mp hQsq_t
  have hproj : E * Eᵀ + Z * Zᵀ = 1 := by
    ext i₁ i₂
    have h1 := congrFun (congrFun hQsq_mul i₁) i₂
    simp only [Qsq, submatrix_apply, transpose_apply, id_eq, Matrix.mul_apply] at h1
    rw [e.symm.sum_comp (fun s ↦ Q i₁ s * Q i₂ s), Fintype.sum_sum_type] at h1
    simpa [Q, Matrix.add_apply, Matrix.mul_apply] using h1
  have hZ_orth : ∀ v : Fin d → ℝ, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) ∈ W →
      Zᵀ *ᵥ v = 0 := fun v hv ↦ by
    ext k
    change (∑ i : Fin d, ((bZ k : EuclideanSpace ℝ (Fin d))).ofLp i *
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)).ofLp i) = 0
    rw [hinner_eq]
    exact Submodule.inner_left_of_mem_orthogonal hv (bZ k).2
  have hZA : Zᵀ * A = 0 := by
    ext k j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (hZ_orth (fun i ↦ A i j) (col_A_mem_activeSubspace A B_mat j)) k
  have hZB : Zᵀ * B_mat = 0 := by
    ext k j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (hZ_orth (fun i ↦ B_mat i j) (col_B_mem_activeSubspace A B_mat j)) k
  have hcolE : ∀ j : Fin r, (WithLp.toLp 2 fun i ↦ E i j) ∈ W := fun j ↦
    (show (WithLp.toLp 2 fun i ↦ E i j : EuclideanSpace ℝ (Fin d)) =
      (bE j : EuclideanSpace ℝ (Fin d)) from by ext i; rfl) ▸ (bE j).2
  exact ⟨⟨hrq, E, Z, hEE, hZZ, hEZ, hproj, hZA, hZB, hcolE⟩⟩

namespace ActiveDecomposition

variable {d m r q : ℕ} {A B_mat : Matrix (Fin d) (Fin m) ℝ}
  (D : ActiveDecomposition (r := r) (q := q) A B_mat)

/-- Mutual orthogonality $Z^\top E = 0$. -/
theorem orth_ZE : D.Zᵀ * D.E = 0 := by
  rw [← transpose_zero, ← D.orth_EZ, transpose_mul, transpose_transpose]

/-- Inactive orthogonal projection $Z Z^\top = I_d - E E^\top$. -/
theorem Z_mul_transpose_Z_eq : D.Z * D.Zᵀ = 1 - D.E * D.Eᵀ :=
  eq_sub_of_add_eq' D.proj_sum

/-- Active projection identity $E E^\top A = A$. -/
theorem E_mul_E_transpose_mul_A : D.E * (D.Eᵀ * A) = A := by
  calc D.E * (D.Eᵀ * A) = (D.E * D.Eᵀ + D.Z * D.Zᵀ) * A - D.Z * (D.Zᵀ * A) := by
        rw [Matrix.add_mul, Matrix.mul_assoc D.E, Matrix.mul_assoc D.Z, add_sub_cancel_right]
    _ = A := by rw [D.proj_sum, Matrix.one_mul, D.Z_mul_A, Matrix.mul_zero, sub_zero]

/-- Active projection identity $E E^\top B = B$. -/
theorem E_mul_E_transpose_mul_B : D.E * (D.Eᵀ * B_mat) = B_mat := by
  calc D.E * (D.Eᵀ * B_mat) = (D.E * D.Eᵀ + D.Z * D.Zᵀ) * B_mat - D.Z * (D.Zᵀ * B_mat) := by
        rw [Matrix.add_mul, Matrix.mul_assoc D.E, Matrix.mul_assoc D.Z, add_sub_cancel_right]
    _ = B_mat := by rw [D.proj_sum, Matrix.one_mul, D.Z_mul_B, Matrix.mul_zero, sub_zero]

/-- Injectivity of `D.E.mulVec`. -/
theorem mulVec_E_injective : Function.Injective D.E.mulVec := fun x y hxy ↦ by
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, D.orth_E] using congrArg D.Eᵀ.mulVec hxy

/-- Injectivity of `D.Z.mulVec`. -/
theorem mulVec_Z_injective : Function.Injective D.Z.mulVec := fun x y hxy ↦ by
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, D.orth_Z] using congrArg D.Zᵀ.mulVec hxy

/-- Any `ActiveDecomposition` has `r = Module.finrank ℝ (activeSubspace A B_mat)`. -/
theorem finrank_activeSubspace_eq
    (D : ActiveDecomposition (r := r) (q := q) A B_mat) :
    Module.finrank ℝ (activeSubspace A B_mat) = r := by
  let colE : Fin r → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 fun i ↦ D.E i j
  have hE_orth : Orthonormal ℝ colE := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (colE j₂).ofLp ⬝ᵥ star (colE j₁).ofLp = (D.Eᵀ * D.E) j₁ j₂ := by
      simp only [colE, dotProduct, Pi.star_apply, star_trivial, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum, D.orth_E, Matrix.one_apply, eq_comm]
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range colE)) = r := by
    rw [finrank_span_eq_card hE_orth.linearIndependent, Fintype.card_fin]
  have hle_span : Submodule.span ℝ (Set.range colE) ≤ activeSubspace A B_mat :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact D.col_E_mem j)
  have hact_le : activeSubspace A B_mat ≤ Submodule.span ℝ (Set.range colE) := by
    rw [activeSubspace_def, Submodule.span_le]
    rintro _ ⟨j | j, rfl⟩
    · simp only [Sum.elim_inl]
      have hcol : (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)) =
          ∑ k : Fin r, (D.Eᵀ * A) k j • colE k := by
        ext i
        simpa [colE, Matrix.mul_apply, mul_comm] using
          (congrFun (congrFun D.E_mul_E_transpose_mul_A i) j).symm
      rw [hcol]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · simp only [Sum.elim_inr]
      have hcol : (WithLp.toLp 2 fun i ↦ B_mat i j : EuclideanSpace ℝ (Fin d)) =
          ∑ k : Fin r, (D.Eᵀ * B_mat) k j • colE k := by
        ext i
        simpa [colE, Matrix.mul_apply, mul_comm] using
          (congrFun (congrFun D.E_mul_E_transpose_mul_B i) j).symm
      rw [hcol]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact le_antisymm (hcard ▸ Submodule.finrank_mono hact_le)
    (hcard ▸ Submodule.finrank_mono hle_span)

/-- When `A` has full column rank, $m \le r$. -/
theorem le_dim_active (D : ActiveDecomposition (r := r) (q := q) A B_mat)
    (hA : Function.Injective A.mulVec) : m ≤ r := by
  rw [← D.finrank_activeSubspace_eq]
  exact le_finrank_activeSubspace hA B_mat

/-- When `A` has full column rank and $0 < m$, the active subspace dimension satisfies $0 < r$
($1 \le r$). -/
theorem dim_active_pos (D : ActiveDecomposition (r := r) (q := q) A B_mat)
    (hA : Function.Injective A.mulVec) (hm : 0 < m) : 0 < r :=
  lt_of_lt_of_le hm (D.le_dim_active hA)

/-- The orthogonal reflection $J = E E^\top - Z Z^\top \in O(d)$ fixing $W$ and negating $W^\perp$
(Appendix B.1). -/
def reflectMatrix : Matrix (Fin d) (Fin d) ℝ :=
  D.E * D.Eᵀ - D.Z * D.Zᵀ

/-- Definitional equality for `reflectMatrix`. -/
theorem reflectMatrix_def : D.reflectMatrix = D.E * D.Eᵀ - D.Z * D.Zᵀ := by
  rfl

/-- Symmetry $J^\top = J$ of the active reflection matrix. -/
theorem reflectMatrix_transpose : D.reflectMatrixᵀ = D.reflectMatrix := by
  rw [reflectMatrix_def, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose]

/-- Involution property $J^2 = I_d$ of the active reflection matrix. -/
theorem reflectMatrix_sq : D.reflectMatrix * D.reflectMatrix = 1 := by
  rw [reflectMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Eᵀ D.E, D.orth_E, Matrix.one_mul,
    ← Matrix.mul_assoc D.Eᵀ D.Z, D.orth_EZ, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
    ← Matrix.mul_assoc D.Zᵀ D.E, D.orth_ZE, Matrix.zero_mul, Matrix.mul_zero, zero_sub,
    ← Matrix.mul_assoc D.Zᵀ D.Z, D.orth_Z, Matrix.one_mul, sub_neg_eq_add, D.proj_sum]

/-- Orthogonality $J^\top J = I_d$ of the active reflection matrix. -/
theorem reflectMatrix_transpose_mul : D.reflectMatrixᵀ * D.reflectMatrix = 1 := by
  rw [D.reflectMatrix_transpose, D.reflectMatrix_sq]

/-- Unit-modulus determinant $|\det J| = 1$ of the active reflection matrix. -/
theorem abs_det_reflectMatrix : |D.reflectMatrix.det| = 1 := by
  have hsq : D.reflectMatrix.det ^ 2 = 1 := by
    calc D.reflectMatrix.det ^ 2 = D.reflectMatrix.det * D.reflectMatrix.det := sq _
      _ = (D.reflectMatrix * D.reflectMatrix).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [D.reflectMatrix_sq, Matrix.det_one]
  simpa [sq_eq_one_iff, abs_eq zero_le_one] using hsq

/-- $J E = E$ on the active subspace. -/
theorem reflectMatrix_mul_E : D.reflectMatrix * D.E = D.E := by
  rw [reflectMatrix_def, Matrix.sub_mul, Matrix.mul_assoc, D.orth_E, Matrix.mul_one,
    Matrix.mul_assoc, D.orth_ZE, Matrix.mul_zero, sub_zero]

/-- $E^\top J = E^\top$ on the active subspace. -/
theorem transpose_E_mul_reflectMatrix : D.Eᵀ * D.reflectMatrix = D.Eᵀ := by
  have h := congrArg Matrix.transpose D.reflectMatrix_mul_E
  simpa [transpose_mul, D.reflectMatrix_transpose] using h

/-- $J Z = -Z$ on the inactive complement. -/
theorem reflectMatrix_mul_Z : D.reflectMatrix * D.Z = -D.Z := by
  rw [reflectMatrix_def, Matrix.sub_mul, Matrix.mul_assoc, D.orth_EZ, Matrix.mul_zero,
    Matrix.mul_assoc, D.orth_Z, Matrix.mul_one, zero_sub]

/-- $Z^\top J = -Z^\top$ on the inactive complement. -/
theorem transpose_Z_mul_reflectMatrix : D.Zᵀ * D.reflectMatrix = -D.Zᵀ := by
  have h := congrArg Matrix.transpose D.reflectMatrix_mul_Z
  simpa [transpose_mul, transpose_neg, D.reflectMatrix_transpose] using h

/-- The active reflection fixes $A$: $J A = A$. -/
theorem reflectMatrix_mul_A : D.reflectMatrix * A = A := by
  rw [reflectMatrix_def, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, D.Z_mul_A,
    Matrix.mul_zero, sub_zero, D.E_mul_E_transpose_mul_A]

/-- The active reflection fixes $B$: $J B = B$. -/
theorem reflectMatrix_mul_B : D.reflectMatrix * B_mat = B_mat := by
  rw [reflectMatrix_def, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, D.Z_mul_B,
    Matrix.mul_zero, sub_zero, D.E_mul_E_transpose_mul_B]

private def Q_act : Matrix (Fin d) (Fin r ⊕ Fin q) ℝ :=
  Matrix.of fun i ↦ Sum.elim (D.E i) (D.Z i)

private lemma transpose_Q_act_mul : D.Q_actᵀ * D.Q_act = 1 := by
  ext s₁ s₂
  cases s₁ with
  | inl j₁ =>
    cases s₂ with
    | inl j₂ =>
      simpa [Q_act, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun D.orth_E j₁) j₂
    | inr k₂ =>
      simpa [Q_act, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun D.orth_EZ j₁) k₂
  | inr k₁ =>
    cases s₂ with
    | inl j₂ =>
      simpa [Q_act, Matrix.mul_apply, transpose_apply, Function.swap_def] using
        congrFun (congrFun D.orth_ZE k₁) j₂
    | inr k₂ =>
      simpa [Q_act, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
        congrFun (congrFun D.orth_Z k₁) k₂

private lemma Q_act_mul_transpose : D.Q_act * D.Q_actᵀ = 1 := by
  ext i₁ i₂
  rw [← D.proj_sum, Matrix.add_apply]
  simp [Q_act, Matrix.mul_apply, transpose_apply, Function.swap_def, Fintype.sum_sum_type]

private lemma Q_act_conj_fromBlocks (H : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) :
    D.Q_act * fromBlocks H 0 0 C * D.Q_actᵀ = D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ := by
  ext i₁ i₂
  simp only [Q_act, Matrix.mul_apply, Matrix.add_apply, transpose_apply, of_apply,
    Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    Sum.elim_inl, Sum.elim_inr, add_zero, zero_add, Finset.sum_mul, mul_assoc]

private lemma det_conj_Q_act (X : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) :
    (D.Q_act * X * D.Q_actᵀ).det = X.det := by
  let e : Fin r ⊕ Fin q ≃ Fin d := finSumFinEquiv.trans (finCongr D.dim_add)
  let Qsq : Matrix (Fin d) (Fin d) ℝ := D.Q_act.submatrix id e.symm
  have hQsq_t : Qsqᵀ * Qsq = 1 := by
    ext i₁ i₂
    simpa [Qsq, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun D.transpose_Q_act_mul (e.symm i₁)) (e.symm i₂)
  have hQsq_det : Qsq.det ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] using
      congrArg Matrix.det hQsq_t
  have h_eq : D.Q_act * X * D.Q_actᵀ = Qsq * X.submatrix e.symm e.symm * Qsqᵀ := by
    ext i₁ i₂
    simp only [Qsq, Matrix.mul_apply, submatrix_apply, transpose_apply, id_eq]
    refine Eq.symm <| (e.symm.sum_comp
      (fun s₂ ↦ (∑ j_1, D.Q_act i₁ (e.symm j_1) * X (e.symm j_1) s₂) * D.Q_act i₂ s₂)).trans ?_
    exact Finset.sum_congr rfl fun s₂ _ ↦
      congrArg (· * D.Q_act i₂ s₂) (e.symm.sum_comp (fun s₁ ↦ D.Q_act i₁ s₁ * X s₁ s₂))
  rw [h_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_submatrix_equiv_self]
  calc Qsq.det * X.det * Qsq.det = Qsq.det ^ 2 * X.det := by ring
    _ = X.det := by rw [hQsq_det, one_mul]

private lemma frobNorm_sq_conj_Q_act (X : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) :
    frobNorm (D.Q_act * X * D.Q_actᵀ) ^ 2 = frobNorm X ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
  have hmul : (D.Q_act * X * D.Q_actᵀ)ᵀ * (D.Q_act * X * D.Q_actᵀ) =
      D.Q_act * (Xᵀ * X) * D.Q_actᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Q_actᵀ D.Q_act, D.transpose_Q_act_mul, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, D.transpose_Q_act_mul, Matrix.one_mul]

private lemma exp_conj_Q_act (X : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) :
    D.Q_act * exp X * D.Q_actᵀ = exp (D.Q_act * X * D.Q_actᵀ) := by
  let conjAlg : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ ≃ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun Y ↦ D.Q_act * Y * D.Q_actᵀ
      invFun := fun Y ↦ D.Q_actᵀ * Y * D.Q_act
      left_inv := fun Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [D.transpose_Q_act_mul, Matrix.mul_one, ← Matrix.mul_assoc D.Q_actᵀ D.Q_act,
          D.transpose_Q_act_mul, Matrix.one_mul]
      right_inv := fun Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [D.Q_act_mul_transpose, Matrix.mul_one, ← Matrix.mul_assoc D.Q_act D.Q_actᵀ,
          D.Q_act_mul_transpose, Matrix.one_mul]
      map_mul' := fun Y₁ Y₂ ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc D.Q_actᵀ D.Q_act, D.transpose_Q_act_mul, Matrix.one_mul]
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, D.Q_act_mul_transpose] }
  let f : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ →A[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { conjAlg.toAlgHom with
      cont := conjAlg.toLinearEquiv.toContinuousLinearEquiv.continuous }
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous X (exp_mem_eball X)

private lemma cfc_log_conj_Q_act {X : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ}
    (hX : X.PosDef) :
    cfc Real.log (D.Q_act * X * D.Q_actᵀ) = D.Q_act * cfc Real.log X * D.Q_actᵀ := by
  have hh : (D.Q_act * cfc Real.log X * D.Q_actᵀ).IsHermitian := by
    refine isHermitian_of_transpose_eq ?_
    simp [transpose_mul, isHermitian_transpose_eq (isHermitian_cfc_log X), Matrix.mul_assoc]
  conv_lhs => rw [← hX.exp_cfc_log, D.exp_conj_Q_act]
  exact hh.cfc_log_exp

private lemma block_splitting_of_reflect_conj {P : Matrix (Fin d) (Fin d) ℝ}
    (hPt : Pᵀ = P) (hrefl : D.reflectMatrix * P * D.reflectMatrix = P) :
    D.Eᵀ * P * D.Z = 0 ∧ D.Zᵀ * P * D.E = 0 ∧
      P = D.E * (D.Eᵀ * P * D.E) * D.Eᵀ + D.Z * (D.Zᵀ * P * D.Z) * D.Zᵀ := by
  have hEZ : D.Eᵀ * P * D.Z = 0 := by
    have hneg : -(D.Eᵀ * P * D.Z) = D.Eᵀ * P * D.Z := by
      calc -(D.Eᵀ * P * D.Z) = D.Eᵀ * P * (-D.Z) := by rw [Matrix.mul_neg]
        _ = (D.Eᵀ * D.reflectMatrix) * P * (D.reflectMatrix * D.Z) := by
            rw [D.transpose_E_mul_reflectMatrix, D.reflectMatrix_mul_Z]
        _ = D.Eᵀ * (D.reflectMatrix * P * D.reflectMatrix) * D.Z := by simp only [Matrix.mul_assoc]
        _ = D.Eᵀ * P * D.Z := by rw [hrefl]
    exact neg_eq_self_eq_zero hneg
  have hZE : D.Zᵀ * P * D.E = 0 := by
    calc D.Zᵀ * P * D.E = (D.Eᵀ * P * D.Z)ᵀ := by
          rw [transpose_mul, transpose_mul, transpose_transpose, hPt, Matrix.mul_assoc]
      _ = 0 := by rw [hEZ, transpose_zero]
  have hsplit : P = D.E * (D.Eᵀ * P * D.E) * D.Eᵀ + D.Z * (D.Zᵀ * P * D.Z) * D.Zᵀ := by
    calc P = (D.E * D.Eᵀ + D.Z * D.Zᵀ) * P * (D.E * D.Eᵀ + D.Z * D.Zᵀ) := by
          rw [D.proj_sum, Matrix.one_mul, Matrix.mul_one]
      _ = D.E * (D.Eᵀ * P * D.E) * D.Eᵀ + D.Z * (D.Zᵀ * P * D.Z) * D.Zᵀ := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
          have h1 : D.E * (D.Eᵀ * (P * (D.Z * D.Zᵀ))) = 0 := by
            rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc D.Eᵀ (P * D.Z),
              ← Matrix.mul_assoc D.Eᵀ P D.Z, hEZ, Matrix.zero_mul, Matrix.mul_zero]
          have h2 : D.Z * (D.Zᵀ * (P * (D.E * D.Eᵀ))) = 0 := by
            rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc D.Zᵀ (P * D.E),
              ← Matrix.mul_assoc D.Zᵀ P D.E, hZE, Matrix.zero_mul, Matrix.mul_zero]
          rw [h1, h2, add_zero, zero_add]
  exact ⟨hEZ, hZE, hsplit⟩

/-- Positive definiteness of block-diagonal matrices in the active-inactive frame. -/
theorem posDef_active_add_inactive {H : Matrix (Fin r) (Fin r) ℝ} {C : Matrix (Fin q) (Fin q) ℝ}
    (hH : H.PosDef) (hC : C.PosDef) :
    (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ).PosDef := by
  rw [← D.Q_act_conj_fromBlocks H C]
  have hinj : Function.Injective D.Q_actᵀ.mulVec := fun u v huv ↦ by
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, D.Q_act_mul_transpose] using
      congrArg D.Q_act.mulVec huv
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc] using
    (posDef_fromBlocks_diag hH hC).conjTranspose_mul_mul_same hinj

/-- Determinant formula $\det(E H E^\top + Z C Z^\top) = \det H \cdot \det C$. -/
theorem det_active_add_inactive (H : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin q) (Fin q) ℝ) :
    (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ).det = H.det * C.det := by
  rw [← D.Q_act_conj_fromBlocks H C, D.det_conj_Q_act, Matrix.det_fromBlocks_zero₂₁]

/-- Logarithm splitting $\log(E H E^\top + Z C Z^\top) = E (\log H) E^\top + Z (\log C) Z^\top$
for positive definite blocks `H` and `C`. -/
theorem cfc_log_active_add_inactive {H : Matrix (Fin r) (Fin r) ℝ} {C : Matrix (Fin q) (Fin q) ℝ}
    (hH : H.PosDef) (hC : C.PosDef) :
    cfc Real.log (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ) =
      D.E * cfc Real.log H * D.Eᵀ + D.Z * cfc Real.log C * D.Zᵀ := by
  rw [← D.Q_act_conj_fromBlocks H C, D.cfc_log_conj_Q_act (posDef_fromBlocks_diag hH hC),
    cfc_log_fromBlocks_diag hH hC, D.Q_act_conj_fromBlocks]

/-- Frobenius-squared log splitting
$\|\log(E H E^\top + Z C Z^\top)\|_F^2 = \|\log H\|_F^2 + \|\log C\|_F^2$. -/
theorem frobNorm_sq_cfc_log_active_add_inactive {H : Matrix (Fin r) (Fin r) ℝ}
    {C : Matrix (Fin q) (Fin q) ℝ} (hH : H.PosDef) (hC : C.PosDef) :
    frobNorm (cfc Real.log (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ)) ^ 2 =
      frobNorm (cfc Real.log H) ^ 2 + frobNorm (cfc Real.log C) ^ 2 := by
  rw [D.cfc_log_active_add_inactive hH hC, ← D.Q_act_conj_fromBlocks, D.frobNorm_sq_conj_Q_act,
    frobNorm_sq_fromBlocks_diag]

/-- Equivalence of the linear action equation under a general block-diagonal matrix:
$(E H E^\top + Z C Z^\top) A = B \iff H (E^\top A) = E^\top B$. -/
theorem active_add_inactive_mul_A_eq_iff (H : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) :
    (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ) * A = B_mat ↔ H * (D.Eᵀ * A) = D.Eᵀ * B_mat := by
  constructor
  · intro h
    have hmul := congrArg (D.Eᵀ * ·) h
    rw [Matrix.add_mul, Matrix.mul_add] at hmul
    simp only [Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc D.Eᵀ D.E, D.orth_E, Matrix.one_mul,
      ← Matrix.mul_assoc D.Eᵀ D.Z, D.orth_EZ, Matrix.zero_mul, add_zero] at hmul
    exact hmul
  · intro h
    rw [Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [D.Z_mul_A, Matrix.mul_zero, Matrix.mul_zero, add_zero, h, D.E_mul_E_transpose_mul_B]

/-- Equivalence of the linear action equation under a scalar inactive block:
$(E H E^\top + c Z Z^\top) A = B \iff H (E^\top A) = E^\top B$. -/
theorem active_scalar_mul_A_eq_iff (H : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) :
    (D.E * H * D.Eᵀ + c • (D.Z * D.Zᵀ)) * A = B_mat ↔ H * (D.Eᵀ * A) = D.Eᵀ * B_mat := by
  have hrew : c • (D.Z * D.Zᵀ) = D.Z * (c • (1 : Matrix (Fin q) (Fin q) ℝ)) * D.Zᵀ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hrew]
  exact D.active_add_inactive_mul_A_eq_iff H (c • 1)

private lemma transpose_E_mul_active_add_inactive_mul_E (H : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) :
    D.Eᵀ * (D.E * H * D.Eᵀ + D.Z * C * D.Zᵀ) * D.E = H := by
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc, D.orth_E, D.orth_ZE, Matrix.mul_one, Matrix.mul_zero, add_zero]
  rw [← Matrix.mul_assoc, D.orth_E, Matrix.one_mul]

end ActiveDecomposition

end ActiveSubspace

/-! ### 2. Reflection symmetry and active decomposition -/

section ReflectionSymmetry

variable {d m r q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- **Reflection symmetry (`Appendix B.1`):** conjugation by the active reflection
$J = E E^\top - Z Z^\top$ leaves the canonical controller invariant: $J s_A(B) J = s_A(B)$. -/
theorem reflectMatrix_conj_canonicalController (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    D.reflectMatrix *
        ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        D.reflectMatrix =
      ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) := by
  have hJ : D.reflectMatrixᵀ * D.reflectMatrix = 1 := D.reflectMatrix_transpose_mul
  have heq : ∀ (hRA : Function.Injective (D.reflectMatrix * A).mulVec)
      (hRB : ((D.reflectMatrix * A)ᵀ *
        (D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ))).PosDef),
      canonicalController hRA hlt ⟨D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ), hRB⟩ =
        canonicalController hA hlt B := by
    intro hRA hRB
    refine eq_canonicalController_of_dist_le hA hlt B ?_ ?_
    · have hmem := canonicalController_mul_A hRA hlt
        ⟨D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ), hRB⟩
      rw [mem_actionFiber_iff, actionMap_apply]
      calc ((canonicalController hRA hlt ⟨D.reflectMatrix * B.1, hRB⟩ : PosDefMatrix (Fin d)) :
              Matrix (Fin d) (Fin d) ℝ) * A
          = ((canonicalController hRA hlt ⟨D.reflectMatrix * B.1, hRB⟩ : PosDefMatrix (Fin d)) :
              Matrix (Fin d) (Fin d) ℝ) * (D.reflectMatrix * A) :=
              congrArg (_ * ·) D.reflectMatrix_mul_A.symm
        _ = D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ) := hmem
        _ = (B : Matrix (Fin d) (Fin m) ℝ) := D.reflectMatrix_mul_B
    · intro Q hQ
      rw [mem_actionFiber_iff, actionMap_apply] at hQ
      have hQ' : Q ∈ ActionFiber (D.reflectMatrix * A)
          (D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ)) := by
        rw [mem_actionFiber_iff, actionMap_apply, D.reflectMatrix_mul_A, D.reflectMatrix_mul_B]
        exact hQ
      exact dist_one_canonicalController_le hRA hlt ⟨D.reflectMatrix * B.1, hRB⟩ hQ'
  have hcoe := coe_canonicalController_orthogonal_left hA hlt B hJ
  dsimp only at hcoe
  rw [D.reflectMatrix_transpose] at hcoe
  exact hcoe.symm.trans (congrArg
    (fun P : DetOneSPD d ↦ ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) (heq _ _))

/-- Vanishing upper-right cross block $E^\top s_A(B) Z = 0$. -/
theorem transpose_E_mul_canonicalController_mul_Z (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    D.Eᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        D.Z = 0 :=
  (D.block_splitting_of_reflect_conj
    (isHermitian_transpose_eq (canonicalController hA hlt B).toPosDef.prop.1)
    (reflectMatrix_conj_canonicalController hA hlt B D)).1

/-- Vanishing lower-left cross block $Z^\top s_A(B) E = 0$. -/
theorem transpose_Z_mul_canonicalController_mul_E (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    D.Zᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        D.E = 0 :=
  (D.block_splitting_of_reflect_conj
    (isHermitian_transpose_eq (canonicalController hA hlt B).toPosDef.prop.1)
    (reflectMatrix_conj_canonicalController hA hlt B D)).2.1

/-- The active-subspace block $H_\star = E^\top s_A(B) E \in \mathrm{SPD}^r$ of the canonical
controller. -/
def activeControllerCore (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    PosDefMatrix (Fin r) :=
  ⟨D.Eᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
      D.E, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (canonicalController hA hlt B).toPosDef.prop.conjTranspose_mul_mul_same
        D.mulVec_E_injective⟩

/-- Definitional matrix formula for `activeControllerCore`. -/
theorem activeControllerCore_def (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    (activeControllerCore hA hlt B D : Matrix (Fin r) (Fin r) ℝ) =
      D.Eᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        D.E := by
  rfl

/-- The inactive-complement block $C_\star = Z^\top s_A(B) Z \in \mathrm{SPD}^q$ of the
canonical controller. -/
def inactiveControllerBlock (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    PosDefMatrix (Fin q) :=
  ⟨D.Zᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
      D.Z, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (canonicalController hA hlt B).toPosDef.prop.conjTranspose_mul_mul_same
        D.mulVec_Z_injective⟩

/-- Definitional matrix formula for `inactiveControllerBlock`. -/
theorem inactiveControllerBlock_def (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    (inactiveControllerBlock hA hlt B D : Matrix (Fin q) (Fin q) ℝ) =
      D.Zᵀ * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        D.Z := by
  rfl

/-- **Block splitting of the canonical controller:**
$s_A(B) = E H_\star E^\top + Z C_\star Z^\top$, $H_\star (E^\top A) = E^\top B$,
$\det H_\star \det C_\star = 1$, and $\|\log s_A(B)\|_F^2 = \|\log H_\star\|_F^2 +
\|\log C_\star\|_F^2$. -/
theorem canonicalController_eq_active_add_inactive (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    let H_star := activeControllerCore hA hlt B D
    let C_star := inactiveControllerBlock hA hlt B D
    ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
        D.E * (H_star : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
          D.Z * (C_star : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ ∧
      (H_star : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
        D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) ∧
      (H_star : Matrix (Fin r) (Fin r) ℝ).det * (C_star : Matrix (Fin q) (Fin q) ℝ).det = 1 ∧
      frobNorm (cfc Real.log ((canonicalController hA hlt B : PosDefMatrix (Fin d)) :
          Matrix (Fin d) (Fin d) ℝ)) ^ 2 =
        frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
          frobNorm (cfc Real.log (C_star : Matrix (Fin q) (Fin q) ℝ)) ^ 2 := by
  intro H_star C_star
  let P : Matrix (Fin d) (Fin d) ℝ := (canonicalController hA hlt B : PosDefMatrix (Fin d))
  have hsplit : P = D.E * (H_star : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
      D.Z * (C_star : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ :=
    (D.block_splitting_of_reflect_conj
      (isHermitian_transpose_eq (canonicalController hA hlt B).toPosDef.prop.1)
      (reflectMatrix_conj_canonicalController hA hlt B D)).2.2
  have hHA : (H_star : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
      D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
    have hPA : P * A = (B : Matrix (Fin d) (Fin m) ℝ) := canonicalController_mul_A hA hlt B
    rw [hsplit] at hPA
    exact (D.active_add_inactive_mul_A_eq_iff _ _).mp hPA
  exact ⟨hsplit, hHA,
    by rw [← D.det_active_add_inactive, ← hsplit]; exact (canonicalController hA hlt B).det_eq_one,
    by
      change frobNorm (cfc Real.log P) ^ 2 = _
      rw [hsplit]
      exact D.frobNorm_sq_cfc_log_active_add_inactive H_star.prop C_star.prop⟩

/-- **Converse lifting lemma:** any positive definite active block `H : PosDefMatrix (Fin r)`
solving `H * (D.Eᵀ * A) = D.Eᵀ * B` paired with `C : PosDefMatrix (Fin q)` satisfying
`det H * det C = 1` lifts to `P ∈ ActionFiber A B` with splitting Frobenius log energy. -/
theorem exists_detOneSPD_mem_actionFiber_of_active_blocks {B : ActionBase A}
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ))
    {H : PosDefMatrix (Fin r)} {C : PosDefMatrix (Fin q)}
    (hHA : (H : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) = D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ))
    (hdet : (H : Matrix (Fin r) (Fin r) ℝ).det * (C : Matrix (Fin q) (Fin q) ℝ).det = 1) :
    ∃ P : DetOneSPD d,
      ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
          D.E * (H : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
            D.Z * (C : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ ∧
        P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) ∧
        frobNorm (cfc Real.log ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) ^ 2 =
          frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
            frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 := by
  let P_mat : Matrix (Fin d) (Fin d) ℝ :=
    D.E * (H : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ + D.Z * (C : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ
  let P : DetOneSPD d := ⟨⟨P_mat, D.posDef_active_add_inactive H.prop C.prop⟩, by
    change P_mat.det = 1
    dsimp only [P_mat]
    rw [D.det_active_add_inactive, hdet]⟩
  exact ⟨P, rfl, mem_actionFiber_iff.mpr <| by
    rw [actionMap_apply]; exact (D.active_add_inactive_mul_A_eq_iff _ _).mpr hHA,
    D.frobNorm_sq_cfc_log_active_add_inactive H.prop C.prop⟩

end ReflectionSymmetry

/-! ### 3. Cauchy-Schwarz inactive block and active variational reduction -/

section ActiveReduction

private lemma log_det_eq_sum_log_eigenvalues {q : ℕ} (C : PosDefMatrix (Fin q)) :
    Real.log (C : Matrix (Fin q) (Fin q) ℝ).det =
      ∑ i : Fin q, Real.log (C.prop.1.eigenvalues i) := by
  have hexp_det : (C : Matrix (Fin q) (Fin q) ℝ).det =
      Real.exp (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)).trace := by
    conv_lhs => rw [← C.prop.exp_cfc_log]
    exact det_exp_of_isHermitian (isHermitian_cfc_log (C : Matrix (Fin q) (Fin q) ℝ))
  rw [hexp_det, Real.log_exp, Matrix.IsHermitian.trace_cfc C.prop.1 Real.log]
  simp

private lemma frobNorm_sq_cfc_log_eq_sum_sq {q : ℕ} (C : PosDefMatrix (Fin q)) :
    frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 =
      ∑ i : Fin q, Real.log (C.prop.1.eigenvalues i) ^ 2 := by
  rw [← PosDefMatrix.dist_one_right_eq_frobNorm, PosDefMatrix.dist_one_right,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Conversion between exponential log-mean scaling and determinant power $c = (\det C)^{1/q}$. -/
theorem exp_log_det_div_eq_det_rpow {q : ℕ} (C : PosDefMatrix (Fin q)) :
    Real.exp (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det / (q : ℝ)) =
      (C : Matrix (Fin q) (Fin q) ℝ).det ^ (1 / (q : ℝ)) := by
  rw [Real.rpow_def_of_pos C.prop.det_pos, mul_one_div]

/-- **Scalar log-trace Cauchy-Schwarz lemma (`Appendix B.1`):** for $q > 0$ and
$C \in \mathrm{SPD}^q$,
$$\frac{(\log \det C)^2}{q} \le \|\log C\|_F^2,$$
with equality if and only if $C = \exp(\frac{\log \det C}{q}) I_q = (\det C)^{1/q} I_q$. -/
theorem frobNorm_cfc_log_ge_sq_trace_div {q : ℕ} (hq : 0 < q) (C : PosDefMatrix (Fin q)) :
    (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) ≤
        frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 ∧
      (frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 =
          (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) ↔
        (C : Matrix (Fin q) (Fin q) ℝ) =
          Real.exp (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det / (q : ℝ)) •
            (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  let lam : Fin q → ℝ := fun i ↦ Real.log (C.prop.1.eigenvalues i)
  let mu : ℝ := Real.log (C : Matrix (Fin q) (Fin q) ℝ).det / (q : ℝ)
  have hsum_lam : ∑ i : Fin q, lam i = (q : ℝ) * mu := by
    rw [← log_det_eq_sum_log_eigenvalues C]
    dsimp only [mu]
    field_simp [hq_ne]
  have hvar : frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 -
      (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) =
      ∑ i : Fin q, (lam i - mu) ^ 2 := by
    rw [frobNorm_sq_cfc_log_eq_sum_sq C, log_det_eq_sum_log_eigenvalues C]
    change (∑ i : Fin q, lam i ^ 2) - (∑ i : Fin q, lam i) ^ 2 / (q : ℝ) =
      ∑ i : Fin q, (lam i - mu) ^ 2
    have hexp : ∑ i : Fin q, (lam i - mu) ^ 2 =
        (∑ i : Fin q, lam i ^ 2) - 2 * mu * (∑ i : Fin q, lam i) + (q : ℝ) * mu ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.card_fin]
      rw [Finset.mul_sum]
      refine congrArg (· + _) (congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ by ring))
    rw [hexp, hsum_lam]
    field_simp [hq_ne]
    ring
  have hineq : (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) ≤
      frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin q, (lam i - mu) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hvar, hnn]
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hzero : ∑ i : Fin q, (lam i - mu) ^ 2 = 0 := by linarith [hvar, heq]
    have hlam_eq : ∀ i : Fin q, lam i = mu := fun i ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
    have heig_eq : ∀ i : Fin q, C.prop.1.eigenvalues i = Real.exp mu := fun i ↦ by
      rw [← hlam_eq i]
      exact (Real.exp_log (C.prop.eigenvalues_pos i)).symm
    let U : Matrix (Fin q) (Fin q) ℝ := C.prop.1.eigenvectorUnitary
    have hU_mul : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self C.prop.1.eigenvectorUnitary
    have hspec := C.prop.1.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hspec
    have hdiag : diagonal (RCLike.ofReal ∘ C.prop.1.eigenvalues) =
        Real.exp mu • (1 : Matrix (Fin q) (Fin q) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig_eq i]
      · simp [hij]
    conv_lhs =>
      rw [hspec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      change Real.exp mu • (U * Uᵀ)
      rw [hU_mul]
  · intro hC_eq
    have hlog_eq : cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ) =
        mu • (1 : Matrix (Fin q) (Fin q) ℝ) := by
      rw [← show exp (mu • (1 : Matrix (Fin q) (Fin q) ℝ)) = (C : Matrix (Fin q) (Fin q) ℝ) by
        rw [NormedSpace.exp_real_smul_one, hC_eq]]
      exact (isHermitian_smul_real isHermitian_one mu).cfc_log_exp
    rw [hlog_eq, PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
      transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul]
    dsimp only [mu]
    field_simp [hq_ne]

/-- **Scalar log-trace Cauchy-Schwarz lemma (`det^{1/q}` form):** equality holds if and only if
$C = (\det C)^{1/q} I_q$. -/
theorem frobNorm_cfc_log_eq_sq_trace_div_iff_rpow {q : ℕ} (hq : 0 < q) (C : PosDefMatrix (Fin q)) :
    frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 =
        (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) ↔
      (C : Matrix (Fin q) (Fin q) ℝ) =
        ((C : Matrix (Fin q) (Fin q) ℝ).det ^ (1 / (q : ℝ))) •
          (1 : Matrix (Fin q) (Fin q) ℝ) := by
  rw [(frobNorm_cfc_log_ge_sq_trace_div hq C).2, exp_log_det_div_eq_det_rpow]

private lemma mk_scalar_inactive_block {r q : ℕ} (hq : 0 < q) (H : PosDefMatrix (Fin r)) :
    ∃ C : PosDefMatrix (Fin q),
      (C : Matrix (Fin q) (Fin q) ℝ) =
        ((H : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))) •
          (1 : Matrix (Fin q) (Fin q) ℝ) ∧
      (H : Matrix (Fin r) (Fin r) ℝ).det * (C : Matrix (Fin q) (Fin q) ℝ).det = 1 ∧
      frobNorm (cfc Real.log (C : Matrix (Fin q) (Fin q) ℝ)) ^ 2 =
        (Real.log (H : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  let c : ℝ := (H : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))
  let C : PosDefMatrix (Fin q) :=
    ⟨c • (1 : Matrix (Fin q) (Fin q) ℝ),
      Matrix.PosDef.one.smul (Real.rpow_pos_of_pos H.prop.det_pos _)⟩
  have hC_det : (C : Matrix (Fin q) (Fin q) ℝ).det = (H : Matrix (Fin r) (Fin r) ℝ).det⁻¹ := by
    simp only [C, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul H.prop.det_pos.le,
      show -(1 / (q : ℝ)) * (q : ℝ) = -1 by field_simp [hq_ne], Real.rpow_neg_one]
  have hC_scal : (C : Matrix (Fin q) (Fin q) ℝ) =
      Real.exp (Real.log (C : Matrix (Fin q) (Fin q) ℝ).det / (q : ℝ)) •
        (1 : Matrix (Fin q) (Fin q) ℝ) := by
    rw [exp_log_det_div_eq_det_rpow, hC_det, Real.inv_rpow H.prop.det_pos.le,
      ← Real.rpow_neg H.prop.det_pos.le]
  exact ⟨C, rfl, by rw [hC_det, mul_inv_cancel₀ H.prop.det_pos.ne'],
    by rw [((frobNorm_cfc_log_ge_sq_trace_div hq C).2).mpr hC_scal, hC_det, Real.log_inv, neg_sq]⟩

/-- **Active-subspace reduction (,
, Appendix B.1):**
When $q = d - r > 0$:
(a) $s_A(B) = E H_\star E^\top + (\det H_\star)^{-1/q} Z Z^\top$;
(b) $H_\star$ uniquely minimizes $\|\log H\|_F^2 + \frac{(\log \det H)^2}{q}$ over all
$H \in \mathrm{SPD}^r$ satisfying $H (E^\top A) = E^\top B$. -/
theorem canonicalController_active_reduction {d m r q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ))
    (hq : 0 < q) :
    let H_star := activeControllerCore hA hlt B D
    ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
        D.E * (H_star : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
          ((H_star : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))) • (D.Z * D.Zᵀ) ∧
      ∀ H : PosDefMatrix (Fin r),
        (H : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
          D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) →
        (frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
            (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) ≤
          frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
            (Real.log (H : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ)) ∧
        ((frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
            (Real.log (H : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) =
          frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
            (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ)) ↔
          H = H_star) := by
  intro H_star
  obtain ⟨hsplit, hH_star_A, hdet_star, hfrob_star⟩ :=
    canonicalController_eq_active_add_inactive hA hlt B D
  let C_star := inactiveControllerBlock hA hlt B D
  obtain ⟨C_opt, _, hC_opt_det, hC_opt_frob⟩ := mk_scalar_inactive_block hq H_star
  obtain ⟨P_opt, hP_opt_coe, hP_opt_fib, hP_opt_frob⟩ :=
    exists_detOneSPD_mem_actionFiber_of_active_blocks D hH_star_A hC_opt_det
  have hdist_sq_le_opt : frobNorm (cfc Real.log ((canonicalController hA hlt B :
        PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) ^ 2 ≤
      frobNorm (cfc Real.log ((P_opt : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ dist_nonneg
      (dist_one_canonicalController_le hA hlt B hP_opt_fib) 2
    rwa [← canonicalCost_def, canonicalCost_eq_frobNorm_log,
      DetOneSPD.dist_def, dist_comm, DetOneSPD.coe_one,
      PosDefMatrix.dist_one_right_eq_frobNorm] at hsq
  have hC_star_det_inv : (C_star : Matrix (Fin q) (Fin q) ℝ).det =
      (H_star : Matrix (Fin r) (Fin r) ℝ).det⁻¹ :=
    eq_inv_of_mul_eq_one_right hdet_star
  have hC_star_frob_le : frobNorm (cfc Real.log (C_star : Matrix (Fin q) (Fin q) ℝ)) ^ 2 ≤
      (Real.log (C_star : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) := by
    have h1 : frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        frobNorm (cfc Real.log (C_star : Matrix (Fin q) (Fin q) ℝ)) ^ 2 ≤
        frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
          frobNorm (cfc Real.log (C_opt : Matrix (Fin q) (Fin q) ℝ)) ^ 2 := by
      rw [← hfrob_star]
      simpa [hP_opt_coe] using hdist_sq_le_opt.trans_eq hP_opt_frob
    rw [hC_opt_frob, ← neg_sq (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det),
      ← Real.log_inv, ← hC_star_det_inv] at h1
    linarith
  have hC_star_frob_eq : frobNorm (cfc Real.log (C_star : Matrix (Fin q) (Fin q) ℝ)) ^ 2 =
      (Real.log (C_star : Matrix (Fin q) (Fin q) ℝ).det) ^ 2 / (q : ℝ) :=
    le_antisymm hC_star_frob_le (frobNorm_cfc_log_ge_sq_trace_div hq C_star).1
  have hC_star_scal : (C_star : Matrix (Fin q) (Fin q) ℝ) =
      ((H_star : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))) •
        (1 : Matrix (Fin q) (Fin q) ℝ) := by
    have h := (frobNorm_cfc_log_eq_sq_trace_div_iff_rpow hq C_star).mp hC_star_frob_eq
    rwa [hC_star_det_inv, Real.inv_rpow H_star.prop.det_pos.le,
      ← Real.rpow_neg H_star.prop.det_pos.le] at h
  have hpart_a : ((canonicalController hA hlt B : PosDefMatrix (Fin d)) :
      Matrix (Fin d) (Fin d) ℝ) =
      D.E * (H_star : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
        ((H_star : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))) • (D.Z * D.Zᵀ) := by
    rw [hsplit, hC_star_scal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hcost_star : frobNorm (cfc Real.log ((canonicalController hA hlt B :
      PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) ^ 2 =
      frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) := by
    rw [hfrob_star, hC_star_frob_eq, hC_star_det_inv, Real.log_inv, neg_sq]
  refine ⟨hpart_a, fun H hHA ↦ ?_⟩
  obtain ⟨C_H, _, hCH_det, hCH_frob⟩ := mk_scalar_inactive_block hq H
  obtain ⟨P_H, hPH_coe, hPH_fib, hPH_frob⟩ :=
    exists_detOneSPD_mem_actionFiber_of_active_blocks D hHA hCH_det
  have hPH_cost : dist (1 : DetOneSPD d) P_H ^ 2 =
      frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        (Real.log (H : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) := by
    rw [DetOneSPD.dist_def, dist_comm, DetOneSPD.coe_one, PosDefMatrix.dist_one_right_eq_frobNorm,
      hPH_frob, hCH_frob]
  have hs_cost : dist (1 : DetOneSPD d) (canonicalController hA hlt B) ^ 2 =
      frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) := by
    rw [← canonicalCost_def, canonicalCost_eq_frobNorm_log, hcost_star]
  have hmin : frobNorm (cfc Real.log (H_star : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
      (Real.log (H_star : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) ≤
      frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        (Real.log (H : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 / (q : ℝ) := by
    rw [← hs_cost, ← hPH_cost]
    exact pow_le_pow_left₀ dist_nonneg (dist_one_canonicalController_le hA hlt B hPH_fib) 2
  refine ⟨hmin, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  have hP_eq : P_H = canonicalController hA hlt B := by
    refine eq_canonicalController_of_dist_le hA hlt B hPH_fib fun Q hQ ↦ ?_
    have hdist_eq : dist (1 : DetOneSPD d) P_H =
        dist (1 : DetOneSPD d) (canonicalController hA hlt B) :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [hPH_cost, hs_cost, heq])
    rw [hdist_eq]
    exact dist_one_canonicalController_le hA hlt B hQ
  apply PosDefMatrix.ext
  have hmat := congrArg (fun P : DetOneSPD d ↦
    D.Eᵀ * ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * D.E) hP_eq
  rw [hPH_coe, D.transpose_E_mul_active_add_inactive_mul_E,
    ← activeControllerCore_def hA hlt B D] at hmat
  exact hmat

/-- Reduced active-subspace formula for the squared canonical AIRM cost $\mathfrak{C}_A(B)^2$. -/
theorem canonicalCost_sq_active_reduction {d m r q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ))
    (hq : 0 < q) :
    canonicalCost hA hlt B ^ 2 =
      frobNorm (cfc Real.log (activeControllerCore hA hlt B D : Matrix (Fin r) (Fin r) ℝ)) ^ 2 +
        (Real.log (activeControllerCore hA hlt B D : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 /
          (q : ℝ) := by
  have hpart := (canonicalController_active_reduction hA hlt B D hq).1
  obtain ⟨C, hC_val, _, hC_frob⟩ := mk_scalar_inactive_block hq (activeControllerCore hA hlt B D)
  have hrew : ((activeControllerCore hA hlt B D : Matrix (Fin r) (Fin r) ℝ).det ^
      (-(1 / (q : ℝ)))) • (D.Z * D.Zᵀ) =
      D.Z * (C : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ := by
    rw [hC_val, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [canonicalCost_eq_frobNorm_log, hpart, hrew,
    D.frobNorm_sq_cfc_log_active_add_inactive (activeControllerCore hA hlt B D).prop C.prop,
    hC_frob]

end ActiveReduction

/-! ### 4. Scale and unconstrained SPD comparison (`06_spd_action_bundle.tex:180-189`) -/

section UnconstrainedComparison

variable {d m : ℕ}

/-- The unconstrained SPD action fiber $\{P \in \mathrm{SPD}^d : P A = B\}$ obtained by dropping
the unit-determinant constraint $\det P = 1$. -/
def unconstrainedActionFiber (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    Set (PosDefMatrix (Fin d)) :=
  {P : PosDefMatrix (Fin d) | (P : Matrix (Fin d) (Fin d) ℝ) * A = B_mat}

/-- Definitional equality for `unconstrainedActionFiber`. -/
theorem unconstrainedActionFiber_def (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    unconstrainedActionFiber A B_mat =
      {P : PosDefMatrix (Fin d) | (P : Matrix (Fin d) (Fin d) ℝ) * A = B_mat} := by
  rfl

/-- Membership characterization for `unconstrainedActionFiber`. -/
@[simp]
theorem mem_unconstrainedActionFiber_iff {A B_mat : Matrix (Fin d) (Fin m) ℝ}
    {P : PosDefMatrix (Fin d)} :
    P ∈ unconstrainedActionFiber A B_mat ↔
      (P : Matrix (Fin d) (Fin d) ℝ) * A = B_mat := by
  rfl

/-- Nonemptiness of the unconstrained SPD fiber for full-column-rank `A` and admissible
`B : ActionBase A`. -/
theorem unconstrainedActionFiber_nonempty {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) :
    (unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)).Nonempty :=
  (exists_posDef_mul_eq_iff hA).mpr B.posDef

/-- Every unconstrained SPD action fiber is closed in `PosDefMatrix (Fin d)`. -/
theorem unconstrainedActionFiber_isClosed (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    IsClosed (unconstrainedActionFiber A B_mat) :=
  isClosed_singleton.preimage (PosDefMatrix.isEmbedding_coe.continuous.matrix_mul continuous_const)

/-- Every unconstrained SPD action fiber is complete in `PosDefMatrix (Fin d)`. -/
theorem unconstrainedActionFiber_isComplete (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    IsComplete (unconstrainedActionFiber A B_mat) :=
  (unconstrainedActionFiber_isClosed A B_mat).isComplete

/-- Every unconstrained SPD action fiber is invariant along all AIRM geodesic lines
`PosDefMatrix.geodesic P₀ P₁ t`. -/
theorem unconstrainedActionFiber_geodesic_mem (A B_mat : Matrix (Fin d) (Fin m) ℝ)
    {P₀ P₁ : PosDefMatrix (Fin d)} (h₀ : P₀ ∈ unconstrainedActionFiber A B_mat)
    (h₁ : P₁ ∈ unconstrainedActionFiber A B_mat) (t : ℝ) :
    PosDefMatrix.geodesic P₀ P₁ t ∈ unconstrainedActionFiber A B_mat := by
  let Ph : Matrix (Fin d) (Fin d) ℝ := P₀.sqrt
  let Pnh : Matrix (Fin d) (Fin d) ℝ := P₀.invSqrt
  let M : Matrix (Fin d) (Fin d) ℝ := Pnh * (P₁ : Matrix (Fin d) (Fin d) ℝ) * Pnh
  let X : Matrix (Fin d) (Fin m) ℝ := Ph * A
  have hPnh_mul_Ph : Pnh * Ph = 1 := P₀.invSqrt_mul_sqrt
  have hPh_sq : Ph * Ph = (P₀ : Matrix (Fin d) (Fin d) ℝ) := P₀.sqrt_mul_sqrt
  have hM_pos : M.PosDef := by
    have hnh := P₀.invSqrt.prop
    simpa only [M, Pnh, ← conjTranspose_eq_transpose_of_trivial, hnh.1.eq] using
      P₁.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hnh.isUnit)
  have hMX : M * X = X * (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.mul_one]
    calc M * X = Pnh * (P₁ : Matrix (Fin d) (Fin d) ℝ) * (Pnh * Ph) * A := by
          dsimp only [M, X]; simp only [Matrix.mul_assoc]
      _ = Pnh * ((P₁ : Matrix (Fin d) (Fin d) ℝ) * A) := by
          rw [hPnh_mul_Ph, Matrix.mul_one, Matrix.mul_assoc]
      _ = Pnh * ((P₀ : Matrix (Fin d) (Fin d) ℝ) * A) := by rw [h₁, h₀]
      _ = (Pnh * Ph) * (Ph * A) := by rw [← hPh_sq]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hPnh_mul_Ph, Matrix.one_mul]
  have hlogX : cfc Real.log M * X = 0 := by
    have hcomm := hM_pos.1.cfc_mul_eq_mul_cfc isHermitian_one hMX Real.log
    rwa [cfc_log_one, Matrix.mul_zero] at hcomm
  let H : Matrix (Fin d) (Fin d) ℝ := cfc Real.log M
  have hexpX : exp (t • H) * X = X := by
    have hpow : ∀ k : ℕ, (k ≠ 0) → ((k.factorial : ℝ)⁻¹ • (t • H) ^ k) * X = 0 := fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_mul, hlogX, smul_zero,
        Matrix.mul_zero, smul_zero]
    let mulR : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin m) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Z ↦ Z * X
          map_add' := fun Z₁ Z₂ ↦ Matrix.add_mul Z₁ Z₂ X
          map_smul' := fun c Z ↦ Matrix.smul_mul c Z X }
    have hmap : mulR (exp (t • H)) = ∑' k : ℕ, mulR ((k.factorial : ℝ)⁻¹ • (t • H) ^ k) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact mulR.map_tsum (NormedSpace.expSeries_summable' (t • H))
    change mulR (exp (t • H)) = X
    rw [hmap, tsum_eq_single (0 : ℕ) fun k hk ↦
      show mulR ((k.factorial : ℝ)⁻¹ • (t • H) ^ k) = 0 from hpow k hk]
    simp [mulR]
  rw [mem_unconstrainedActionFiber_iff, PosDefMatrix.coe_geodesic, ← PosDefMatrix.coe_sqrt P₀,
    ← PosDefMatrix.coe_invSqrt P₀]
  calc (Ph * exp (t • H) * Ph) * A = Ph * (exp (t • H) * X) := by
        dsimp only [X]; simp only [Matrix.mul_assoc]
    _ = (Ph * Ph) * A := by rw [hexpX]; dsimp only [X]; simp only [Matrix.mul_assoc]
    _ = B_mat := by rw [hPh_sq, h₀]

/-- Every unconstrained SPD action fiber is geodesically convex in `PosDefMatrix (Fin d)`. -/
theorem unconstrainedActionFiber_isGeodesicallyConvex (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    Metric.IsGeodesicallyConvex (unconstrainedActionFiber A B_mat) := by
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
  rw [Metric.isGeodesicallyConvex_def]
  rintro γ P₀ P₁ hγ h₀ h₁ t ht
  rw [hγ.eqOn (isGeodesicSegment_posDefGeodesic P₀ P₁) ht]
  exact unconstrainedActionFiber_geodesic_mem A B_mat h₀ h₁ t

/-- Combined geometry of `unconstrainedActionFiber A B`: nonempty, closed, and geodesically
convex in the $\mathrm{CAT}(0)$ cone `PosDefMatrix (Fin d)`. -/
theorem unconstrainedActionFiber_nonempty_isClosed_isGeodesicallyConvex
    {A : Matrix (Fin d) (Fin m) ℝ} (hA : Function.Injective A.mulVec) (B : ActionBase A) :
    (unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)).Nonempty ∧
      IsClosed (unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) ∧
      Metric.IsGeodesicallyConvex (unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) :=
  ⟨unconstrainedActionFiber_nonempty hA B,
   unconstrainedActionFiber_isClosed A (B : Matrix (Fin d) (Fin m) ℝ),
   unconstrainedActionFiber_isGeodesicallyConvex A (B : Matrix (Fin d) (Fin m) ℝ)⟩

/-- The unconstrained nearest-to-identity SPD completion
$s_A^{\mathrm{unc}}(B) = \arg\min_{P \in \mathrm{SPD}^d,\, PA = B} d_{\mathrm{AI}}(I_d, P)$
obtained by dropping the unit-determinant constraint (`06_spd_action_bundle.tex:184-186`). -/
def unconstrainedCanonicalController {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) : PosDefMatrix (Fin d) :=
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
  Metric.catZeroProj (unconstrainedActionFiber_nonempty hA B)
    (unconstrainedActionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
    (unconstrainedActionFiber_isGeodesicallyConvex A (B : Matrix (Fin d) (Fin m) ℝ)) 1

/-- Definitional equality for `unconstrainedCanonicalController`. -/
theorem unconstrainedCanonicalController_def {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) :
    unconstrainedCanonicalController hA B =
      let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
      Metric.catZeroProj (unconstrainedActionFiber_nonempty hA B)
        (unconstrainedActionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
        (unconstrainedActionFiber_isGeodesicallyConvex A (B : Matrix (Fin d) (Fin m) ℝ)) 1 := by
  rfl

/-- `unconstrainedCanonicalController hA B` lies in `unconstrainedActionFiber A B`. -/
theorem unconstrainedCanonicalController_mem {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) :
    unconstrainedCanonicalController hA B ∈
      unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
  Metric.catZeroProj_mem _ _ _ _

/-- Action identity $s_A^{\mathrm{unc}}(B) A = B$. -/
@[simp]
theorem unconstrainedCanonicalController_mul_A {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) :
    (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) * A =
      (B : Matrix (Fin d) (Fin m) ℝ) :=
  mem_unconstrainedActionFiber_iff.mp (unconstrainedCanonicalController_mem hA B)

/-- Optimality of `unconstrainedCanonicalController hA B` over `unconstrainedActionFiber A B`. -/
theorem dist_one_unconstrainedCanonicalController_le {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) {P : PosDefMatrix (Fin d)}
    (hP : P ∈ unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) :
    dist (1 : PosDefMatrix (Fin d)) (unconstrainedCanonicalController hA B) ≤
      dist (1 : PosDefMatrix (Fin d)) P :=
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
  Metric.dist_catZeroProj_le _ _ _ 1 hP

/-- Uniqueness characterization of `unconstrainedCanonicalController hA B`. -/
theorem eq_unconstrainedCanonicalController_of_dist_le {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A) {P : PosDefMatrix (Fin d)}
    (hP : P ∈ unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ))
    (hmin : ∀ Q ∈ unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ),
      dist (1 : PosDefMatrix (Fin d)) P ≤ dist (1 : PosDefMatrix (Fin d)) Q) :
    P = unconstrainedCanonicalController hA B :=
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) := instIsCATZeroSpacePosDefMatrix
  Metric.eq_catZeroProj_of_dist_le _ _ _ hP hmin

/-- Reflection invariance $J s_A^{\mathrm{unc}}(B) J = s_A^{\mathrm{unc}}(B)$. -/
theorem reflectMatrix_conj_unconstrainedCanonicalController {r q : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} (hA : Function.Injective A.mulVec) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    D.reflectMatrix * (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) *
        D.reflectMatrix =
      (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) := by
  have hJ_unit : IsUnit D.reflectMatrix := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using D.abs_det_reflectMatrix
  let P_unc := unconstrainedCanonicalController hA B
  let P_refl : PosDefMatrix (Fin d) := PosDefMatrix.congr D.reflectMatrix hJ_unit P_unc
  have hP_refl_eq : P_refl = P_unc := by
    refine eq_unconstrainedCanonicalController_of_dist_le hA B ?_ fun Q hQ ↦ ?_
    · rw [mem_unconstrainedActionFiber_iff, PosDefMatrix.coe_congr, D.reflectMatrix_transpose]
      calc D.reflectMatrix * (P_unc : Matrix (Fin d) (Fin d) ℝ) * D.reflectMatrix * A
          = D.reflectMatrix * ((P_unc : Matrix (Fin d) (Fin d) ℝ) * (D.reflectMatrix * A)) := by
            simp only [Matrix.mul_assoc]
        _ = D.reflectMatrix * (B : Matrix (Fin d) (Fin m) ℝ) := by
            rw [D.reflectMatrix_mul_A, unconstrainedCanonicalController_mul_A]
        _ = (B : Matrix (Fin d) (Fin m) ℝ) := D.reflectMatrix_mul_B
    · have h1_refl : PosDefMatrix.congr D.reflectMatrix hJ_unit (1 : PosDefMatrix (Fin d)) = 1 := by
        ext : 1
        rw [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, Matrix.mul_one,
          D.reflectMatrix_transpose_mul]
      calc dist (1 : PosDefMatrix (Fin d)) P_refl
          = dist (PosDefMatrix.congr D.reflectMatrix hJ_unit 1)
              (PosDefMatrix.congr D.reflectMatrix hJ_unit P_unc) := by rw [h1_refl]
        _ = dist (1 : PosDefMatrix (Fin d)) P_unc :=
            PosDefMatrix.dist_congr D.reflectMatrix hJ_unit 1 P_unc
        _ ≤ dist (1 : PosDefMatrix (Fin d)) Q :=
            dist_one_unconstrainedCanonicalController_le hA B hQ
  have hmat := congrArg PosDefMatrix.val hP_refl_eq
  rwa [PosDefMatrix.coe_congr, D.reflectMatrix_transpose] at hmat

/-- The active-subspace block $H_{\mathrm{unc}} = E^\top s_A^{\mathrm{unc}}(B) E \in
\mathrm{SPD}^r$ of the unconstrained canonical SPD controller. -/
def unconstrainedActiveCore {r q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    PosDefMatrix (Fin r) :=
  ⟨D.Eᵀ * (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) * D.E, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (unconstrainedCanonicalController hA B).prop.conjTranspose_mul_mul_same
        D.mulVec_E_injective⟩

/-- Definitional matrix formula for `unconstrainedActiveCore`. -/
theorem unconstrainedActiveCore_def {r q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    (unconstrainedActiveCore hA B D : Matrix (Fin r) (Fin r) ℝ) =
      D.Eᵀ * (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) * D.E := by
  rfl

/-- **Unconstrained SPD active reduction (`06_spd_action_bundle.tex:184-186`):** dropping the
unit-determinant constraint sets the inactive block to $I_q$ with no determinant-compensation
factor $(\det H)^{-1/q}$, and $H_{\mathrm{unc}}$ uniquely minimizes $\|\log H\|_F^2$ over
$H \in \mathrm{SPD}^r$ with $H (E^\top A) = E^\top B$. -/
theorem unconstrainedCanonicalController_eq_active_add_proj {r q : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} (hA : Function.Injective A.mulVec) (B : ActionBase A)
    (D : ActiveDecomposition (r := r) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ)) :
    let H_unc := unconstrainedActiveCore hA B D
    (unconstrainedCanonicalController hA B : Matrix (Fin d) (Fin d) ℝ) =
        D.E * (H_unc : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ + D.Z * D.Zᵀ ∧
      (H_unc : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
        D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) ∧
      ∀ H : PosDefMatrix (Fin r),
        (H : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
          D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) →
        frobNorm (cfc Real.log (H_unc : Matrix (Fin r) (Fin r) ℝ)) ^ 2 ≤
          frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 ∧
        (frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 =
          frobNorm (cfc Real.log (H_unc : Matrix (Fin r) (Fin r) ℝ)) ^ 2 ↔ H = H_unc) := by
  intro H_unc
  let P : Matrix (Fin d) (Fin d) ℝ := unconstrainedCanonicalController hA B
  let C_unc : PosDefMatrix (Fin q) := ⟨D.Zᵀ * P * D.Z, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (unconstrainedCanonicalController hA B).prop.conjTranspose_mul_mul_same
        D.mulVec_Z_injective⟩
  have hsplit : P = D.E * (H_unc : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ +
      D.Z * (C_unc : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ :=
    (D.block_splitting_of_reflect_conj
      (isHermitian_transpose_eq (unconstrainedCanonicalController hA B).prop.1)
      (reflectMatrix_conj_unconstrainedCanonicalController hA B D)).2.2
  have hHA_unc : (H_unc : Matrix (Fin r) (Fin r) ℝ) * (D.Eᵀ * A) =
      D.Eᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
    have hPA : P * A = (B : Matrix (Fin d) (Fin m) ℝ) :=
      unconstrainedCanonicalController_mul_A hA B
    rw [hsplit] at hPA
    exact (D.active_add_inactive_mul_A_eq_iff _ _).mp hPA
  let liftOne (H : PosDefMatrix (Fin r)) : PosDefMatrix (Fin d) :=
    ⟨D.E * (H : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ + D.Z * (1 : Matrix (Fin q) (Fin q) ℝ) * D.Zᵀ,
      D.posDef_active_add_inactive H.prop Matrix.PosDef.one⟩
  have hlift_frob (H : PosDefMatrix (Fin r)) :
      dist (1 : PosDefMatrix (Fin d)) (liftOne H) ^ 2 =
        frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 := by
    rw [dist_comm, PosDefMatrix.dist_one_right_eq_frobNorm]
    dsimp only [liftOne]
    rw [PosDefMatrix.coe_mk, D.frobNorm_sq_cfc_log_active_add_inactive H.prop Matrix.PosDef.one,
      cfc_log_one, PosDefMatrix.frobNorm_zero, zero_pow two_ne_zero, add_zero]
  have hC_unc_one : (C_unc : Matrix (Fin q) (Fin q) ℝ) = 1 := by
    have hP'_mem : liftOne H_unc ∈ unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
      mem_unconstrainedActionFiber_iff.mpr ((D.active_add_inactive_mul_A_eq_iff _ _).mpr hHA_unc)
    have hsq := pow_le_pow_left₀ dist_nonneg
      (dist_one_unconstrainedCanonicalController_le hA B hP'_mem) 2
    rw [hlift_frob H_unc, dist_comm, PosDefMatrix.dist_one_right_eq_frobNorm] at hsq
    change frobNorm (cfc Real.log P) ^ 2 ≤ _ at hsq
    rw [hsplit, D.frobNorm_sq_cfc_log_active_add_inactive H_unc.prop C_unc.prop] at hsq
    have hf0 : frobNorm (cfc Real.log (C_unc : Matrix (Fin q) (Fin q) ℝ)) = 0 := by
      nlinarith [PosDefMatrix.frobNorm_nonneg (cfc Real.log (C_unc : Matrix (Fin q) (Fin q) ℝ))]
    calc (C_unc : Matrix (Fin q) (Fin q) ℝ)
        = exp (cfc Real.log (C_unc : Matrix (Fin q) (Fin q) ℝ)) := C_unc.prop.exp_cfc_log.symm
      _ = 1 := by rw [(PosDefMatrix.frobNorm_eq_zero_iff _).mp hf0, NormedSpace.exp_zero]
  have hpart_a : P = D.E * (H_unc : Matrix (Fin r) (Fin r) ℝ) * D.Eᵀ + D.Z * D.Zᵀ := by
    rw [hsplit, hC_unc_one, Matrix.mul_one]
  have hP_frob : dist (1 : PosDefMatrix (Fin d)) (unconstrainedCanonicalController hA B) ^ 2 =
      frobNorm (cfc Real.log (H_unc : Matrix (Fin r) (Fin r) ℝ)) ^ 2 := by
    rw [dist_comm, PosDefMatrix.dist_one_right_eq_frobNorm]
    change frobNorm (cfc Real.log P) ^ 2 = _
    rw [hsplit, D.frobNorm_sq_cfc_log_active_add_inactive H_unc.prop C_unc.prop,
      hC_unc_one, cfc_log_one, PosDefMatrix.frobNorm_zero, zero_pow two_ne_zero, add_zero]
  refine ⟨hpart_a, hHA_unc, fun H hHA ↦ ?_⟩
  have hPH_mem : liftOne H ∈ unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
    mem_unconstrainedActionFiber_iff.mpr ((D.active_add_inactive_mul_A_eq_iff _ _).mpr hHA)
  have hmin : frobNorm (cfc Real.log (H_unc : Matrix (Fin r) (Fin r) ℝ)) ^ 2 ≤
      frobNorm (cfc Real.log (H : Matrix (Fin r) (Fin r) ℝ)) ^ 2 := by
    rw [← hP_frob, ← hlift_frob H]
    exact pow_le_pow_left₀ dist_nonneg (dist_one_unconstrainedCanonicalController_le hA B hPH_mem) 2
  refine ⟨hmin, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  have hP_eq : liftOne H = unconstrainedCanonicalController hA B := by
    refine eq_unconstrainedCanonicalController_of_dist_le hA B hPH_mem fun Q hQ ↦ ?_
    have hdist_eq : dist (1 : PosDefMatrix (Fin d)) (liftOne H) =
        dist (1 : PosDefMatrix (Fin d)) (unconstrainedCanonicalController hA B) :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [hlift_frob H, hP_frob, heq])
    rw [hdist_eq]
    exact dist_one_unconstrainedCanonicalController_le hA B hQ
  apply PosDefMatrix.ext
  have hmat := congrArg (fun Q : PosDefMatrix (Fin d) ↦
    D.Eᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) * D.E) hP_eq
  dsimp only [liftOne] at hmat
  rw [PosDefMatrix.coe_mk, D.transpose_E_mul_active_add_inactive_mul_E,
    ← unconstrainedActiveCore_def hA B D] at hmat
  exact hmat

/-- For $q > 0$, the determinant-compensation inactive block $(\det H)^{-1/q} I_q$ agrees with
the unconstrained inactive block $I_q$ if and only if $\det H = 1$. -/
theorem inactive_det_comp_eq_one_iff {r q : ℕ} (hq : 0 < q) (H : PosDefMatrix (Fin r)) :
    ((H : Matrix (Fin r) (Fin r) ℝ).det ^ (-(1 / (q : ℝ)))) • (1 : Matrix (Fin q) (Fin q) ℝ) =
        1 ↔
      (H : Matrix (Fin r) (Fin r) ℝ).det = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  constructor
  · intro h
    have hentry := congrFun (congrFun h ⟨0, hq⟩) ⟨0, hq⟩
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hentry
    have hpow := congrArg (· ^ q) hentry
    rw [← Real.rpow_natCast, ← Real.rpow_mul H.prop.det_pos.le,
      show -(1 / (q : ℝ)) * (q : ℝ) = -1 by field_simp [hq_ne], Real.rpow_neg_one, one_pow] at hpow
    exact inv_eq_one.mp hpow
  · intro h
    rw [h, Real.one_rpow, one_smul]

/-- **Rescaling gauge comparison (`06_spd_action_bundle.tex:182-183`):** for $m > 0$ and
$c \ne 1$, scalar rescaling $P \mapsto c P$ breaks the action constraint $PA = B$ (since
$A^\top B \in \mathrm{SPD}^m$ implies $B \ne 0$). -/
theorem smul_actionMap_ne_of_ne_one {A : Matrix (Fin d) (Fin m) ℝ} {B : ActionBase A}
    (hm : 0 < m) {c : ℝ} (hc1 : c ≠ 1) {P : DetOneSPD d}
    (hP : P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) :
    (c • ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)) * A ≠
      (B : Matrix (Fin d) (Fin m) ℝ) := by
  intro heq
  rw [mem_actionFiber_iff, actionMap_apply] at hP
  rw [Matrix.smul_mul, hP] at heq
  have hB0 : (B : Matrix (Fin d) (Fin m) ℝ) = 0 :=
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, heq, sub_self])).resolve_left (sub_ne_zero.mpr hc1)
  have hx0 : (Pi.single ⟨0, hm⟩ (1 : ℝ) : Fin m → ℝ) ≠ 0 := by
    intro h0; have h := congrFun h0 ⟨0, hm⟩; simp at h
  have hpos := B.posDef.dotProduct_mulVec_pos hx0
  rw [hB0, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **SPD rescaling leaves the unconstrained fiber (`06_spd_action_bundle.tex:182-183`):** for
$m > 0$ and $c > 0$ with $c \ne 1$, the rescaled SPD matrix $c P$ does not lie in
`unconstrainedActionFiber A B` for any $P \in \mathcal{P}_A(B)$. -/
theorem smul_posDef_notMem_unconstrainedActionFiber {A : Matrix (Fin d) (Fin m) ℝ}
    {B : ActionBase A} (hm : 0 < m) {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) {P : DetOneSPD d}
    (hP : P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) :
    (⟨c • ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ),
        P.toPosDef.prop.smul hc⟩ : PosDefMatrix (Fin d)) ∉
      unconstrainedActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
  fun hmem ↦ smul_actionMap_ne_of_ne_one hm hc1 hP (mem_unconstrainedActionFiber_iff.mp hmem)

end UnconstrainedComparison

end Papers.arxiv_2607_06723
