module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Cao, Lihua Xie, "Element-based
   Formation Control: a Unified Perspective from Continuum Mechanics", arXiv:2604.04027 (v1),
   https://arxiv.org/abs/2604.04027v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2604_04027.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Laplacian Formulation, Harmonic Interpolation, and SDP Weight Design (`arXiv:2604.04027v1`)

Equivalence between element-based Dirichlet distortion energy minimization and Laplacian or
stress-matrix quadratic forms, single-point collapse under unconstrained positive weights, unique
harmonic affine boundary interpolation, and SDP signed-weight design under standard Lean axioms.

## Main declarations

- `simplexDiffMatrix`, `elemPosMatrix`, `refMetricInv`, `localStiffnessBasis`, `elemLaplacian`,
  `globalLaplacian`, `configMatrix`, `dirichletEdgeStress`,
  `totalEnergy_psiDE_eq_laplacian_quadForm`, `totalEnergy_psiDE_eq_trace_configMatrix`,
  `totalEnergy_psiDE_eq_trace_kronecker`, `isFrameworkStress_dirichletEdgeStress`,
  `stressMatrix_dirichletEdgeStress`.
- `globalLaplacian_mulVec_eq_zero_iff`, `totalEnergy_psiDE_eq_zero_iff`, `followerLaplacian`,
  `posDef_followerLaplacian_of_pos_weights`, `sum_globalLaplacian_affine_eq_zero`,
  `deformationGrad_affine_config`, `totalEnergy_psiDE_affine_le`,
  `totalEnergy_psiDE_eq_affine_iff`, `IsSDPFeasible`, `sdpObjective`, `convex_sdpFeasibleSet`,
  `IsSDPFeasible.posDef_followerLaplacian`, `IsSDPFeasible.totalEnergy_psiDE_eq_affine_iff`,
  `exists_twoDim_sdpFeasible_witness`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section IV-C:
  Proposition 5 (`\label{prop:lap}`, L692--730), unconstrained collapse and harmonic affine
  boundary interpolation (L732--741), and SDP weight design (`\label{eq:sdp}`, L749--765).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Kronecker

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Incidence-difference operator `B = [-1_d | I_d] ∈ ℝ^{d × (d + 1)}` mapping `P_e` to `S_eᵀ`. -/
def simplexDiffMatrix (d : ℕ) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun k ↦ Fin.cases (-1) (fun j ↦ if k = j then 1 else 0)
theorem simplexDiffMatrix_def (d : ℕ) : simplexDiffMatrix d =
    Matrix.of fun k ↦ Fin.cases (-1) (fun j ↦ if k = j then 1 else 0) := by rfl
@[simp, grind =] theorem simplexDiffMatrix_apply_zero (d : ℕ) (k : Fin d) :
    simplexDiffMatrix d k 0 = -1 := by rfl
@[simp, grind =] theorem simplexDiffMatrix_apply_succ (d : ℕ) (k j : Fin d) :
    simplexDiffMatrix d k j.succ = if k = j then 1 else 0 := by rfl
@[simp] theorem simplexDiffMatrix_mulVec_ones (d : ℕ) :
    simplexDiffMatrix d *ᵥ (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = 0 := by
  ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Global `V × d` configuration matrix `P` whose `u`-th row is agent `u`'s position vector. -/
def configMatrix {V : Type*} {d : ℕ} (p : Config V d) : Matrix V (Fin d) ℝ :=
  Matrix.of fun u r ↦ p.ofLp u r
theorem configMatrix_def {V : Type*} {d : ℕ} (p : Config V d) :
    configMatrix p = Matrix.of fun u r ↦ p.ofLp u r := by rfl
@[simp, grind =] theorem configMatrix_apply {V : Type*} {d : ℕ} (p : Config V d) (u : V)
    (r : Fin d) : configMatrix p u r = p.ofLp u r := by rfl

/-- Regularized stability-margin objective `λ - γ ‖w‖_2` of the element-weight SDP. -/
def sdpObjective {E : Type*} [Fintype E] (γ : ℝ) (w : PiLp 2 (fun _ : E ↦ ℝ)) (lam : ℝ) : ℝ :=
  lam - γ * ‖w‖
theorem sdpObjective_def {E : Type*} [Fintype E] (γ : ℝ) (w : PiLp 2 (fun _ : E ↦ ℝ))
    (lam : ℝ) : sdpObjective γ w lam = lam - γ * ‖w‖ := by rfl

/-! ### 1. Carrier Definitions and Algebraic Identities -/

section ExplicitCarriers

variable {V E : Type*} {d : ℕ} (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d))

/-- Local vertex position matrix `P_e = [p_{e_0}, ..., p_{e_d}]ᵀ ∈ ℝ^{(d + 1) × d}` of `e`. -/
def elemPosMatrix (p : V → EuclideanSpace ℝ (Fin d)) (e : E) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  Matrix.of fun m r ↦ p (F.verts e m) r
theorem elemPosMatrix_def (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    elemPosMatrix F p e = Matrix.of fun m r ↦ p (F.verts e m) r := by rfl
@[simp, grind =] theorem elemPosMatrix_apply (p : V → EuclideanSpace ℝ (Fin d)) (e : E)
    (m : Fin (d + 1)) (r : Fin d) : elemPosMatrix F p e m r = p (F.verts e m) r := by rfl
theorem simplexDiffMatrix_mul_elemPosMatrix (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    simplexDiffMatrix d * elemPosMatrix F p e = (shapeMatrix F p e)ᵀ := by
  ext k r; simp only [Matrix.mul_apply, Fin.sum_univ_succ, simplexDiffMatrix_apply_zero,
    simplexDiffMatrix_apply_succ, elemPosMatrix_apply, neg_one_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, shapeMatrix_apply]
  ring
theorem transpose_simplexDiffMatrix_mul_elemPosMatrix (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    (simplexDiffMatrix d * elemPosMatrix F p e)ᵀ = shapeMatrix F p e := by
  rw [simplexDiffMatrix_mul_elemPosMatrix, Matrix.transpose_transpose]

/-- Inverse reference metric tensor `(S_{e,ref}ᵀ S_{e,ref})⁻¹ ∈ ℝ^{d × d}` of element `e`. -/
def refMetricInv (e : E) : Matrix (Fin d) (Fin d) ℝ :=
  ((shapeMatrix F q e)ᵀ * shapeMatrix F q e)⁻¹
theorem refMetricInv_def (e : E) :
    refMetricInv F q e = ((shapeMatrix F q e)ᵀ * shapeMatrix F q e)⁻¹ := by rfl
theorem isSymm_refMetricInv (e : E) : (refMetricInv F q e).IsSymm := by
  rw [Matrix.IsSymm, refMetricInv_def, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Unit-weight local element stiffness matrix `L_e = Bᵀ (S_{e,ref}ᵀ S_{e,ref})⁻¹ B`. -/
def localStiffnessBasis (e : E) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (simplexDiffMatrix d)ᵀ * refMetricInv F q e * simplexDiffMatrix d
theorem localStiffnessBasis_def (e : E) : localStiffnessBasis F q e =
    (simplexDiffMatrix d)ᵀ * refMetricInv F q e * simplexDiffMatrix d := by rfl
theorem isSymm_localStiffnessBasis (e : E) : (localStiffnessBasis F q e).IsSymm := by
  rw [Matrix.IsSymm, localStiffnessBasis_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_refMetricInv F q e).eq, Matrix.mul_assoc]
@[simp] theorem localStiffnessBasis_mulVec_ones (e : E) :
    localStiffnessBasis F q e *ᵥ (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = 0 := by
  rw [localStiffnessBasis_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    simplexDiffMatrix_mulVec_ones, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Global `V × V` element stiffness basis `L_e` assembled from `localStiffnessBasis F q e`. -/
def elemLaplacian [DecidableEq V] (e : E) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
    if F.verts e a = u ∧ F.verts e b = v then localStiffnessBasis F q e a b else 0
theorem elemLaplacian_def [DecidableEq V] (e : E) :
    elemLaplacian F q e = Matrix.of fun u v ↦ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      if F.verts e a = u ∧ F.verts e b = v then localStiffnessBasis F q e a b else 0 := by rfl
@[simp, grind =] theorem elemLaplacian_apply [DecidableEq V] (e : E) (u v : V) :
    elemLaplacian F q e u v = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      if F.verts e a = u ∧ F.verts e b = v then localStiffnessBasis F q e a b else 0 := by rfl
theorem elemLaplacian_eq_zero_of_not_mem [DecidableEq V] (e : E) {u v : V}
    (h : u ∉ Set.range (F.verts e) ∨ v ∉ Set.range (F.verts e)) :
    elemLaplacian F q e u v = 0 := by
  rw [elemLaplacian_apply]; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rcases h with hu | hv
  · exact ite_eq_right_iff.mpr fun hab ↦ (hu ⟨a, hab.1⟩).elim
  · exact ite_eq_right_iff.mpr fun hab ↦ (hv ⟨b, hab.2⟩).elim
theorem isSymm_elemLaplacian [DecidableEq V] (e : E) : (elemLaplacian F q e).IsSymm := by
  ext u v; rw [Matrix.transpose_apply, elemLaplacian_apply, elemLaplacian_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : F.verts e a = u ∧ F.verts e b = v
  · simp [hab, (isSymm_localStiffnessBasis F q e).apply a b]
  · simp [hab, show ¬ (F.verts e b = v ∧ F.verts e a = u) from fun h ↦ hab ⟨h.2, h.1⟩]

private lemma sum_elemLaplacian_mul [Fintype V] [DecidableEq V] (e : E) (g : V → V → ℝ) :
    ∑ u : V, ∑ v : V, elemLaplacian F q e u v * g u v = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      localStiffnessBasis F q e a b * g (F.verts e a) (F.verts e b) := by
  simp only [elemLaplacian_apply, Finset.sum_mul, ite_mul, zero_mul, ite_and]
  conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, u]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma dotProduct_elemLaplacian_mulVec [Fintype V] [DecidableEq V] (e : E) (x : V → ℝ) :
    x ⬝ᵥ (elemLaplacian F q e *ᵥ x) =
      (x ∘ F.verts e) ⬝ᵥ (localStiffnessBasis F q e *ᵥ (x ∘ F.verts e)) := by
  trans ∑ u : V, ∑ v : V, elemLaplacian F q e u v * (x u * x v)
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [sum_elemLaplacian_mul]; simp only [dotProduct, Matrix.mulVec, Function.comp_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_elemLaplacian_row [Fintype V] [DecidableEq V] (e : E) (u : V) :
    ∑ v : V, elemLaplacian F q e u v = 0 := by
  simp only [elemLaplacian_apply, ite_and]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  split_ifs with ha
  · simpa [Matrix.mulVec, dotProduct] using congrFun (localStiffnessBasis_mulVec_ones F q e) a
  · rfl

/-- Global assembled stiffness/Laplacian matrix `L(w) = ∑_{e ∈ ℰ} w_e L_e ∈ ℝ^{V × V}`. -/
def globalLaplacian [Fintype E] [DecidableEq V] (w : E → ℝ) : Matrix V V ℝ :=
  ∑ e : E, w e • elemLaplacian F q e
theorem globalLaplacian_def [Fintype E] [DecidableEq V] (w : E → ℝ) :
    globalLaplacian F q w = ∑ e : E, w e • elemLaplacian F q e := by rfl
@[simp, grind =] theorem globalLaplacian_apply [Fintype E] [DecidableEq V] (w : E → ℝ) (u v : V) :
    globalLaplacian F q w u v = ∑ e : E, w e * elemLaplacian F q e u v := by
  simp [globalLaplacian_def, Matrix.sum_apply]
@[simp] theorem globalLaplacian_add [Fintype E] [DecidableEq V] (w₁ w₂ : E → ℝ) :
    globalLaplacian F q (w₁ + w₂) = globalLaplacian F q w₁ + globalLaplacian F q w₂ := by
  simp only [globalLaplacian_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
@[simp] theorem globalLaplacian_smul [Fintype E] [DecidableEq V] (c : ℝ) (w : E → ℝ) :
    globalLaplacian F q (c • w) = c • globalLaplacian F q w := by
  simp only [globalLaplacian_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
theorem isSymm_globalLaplacian [Fintype E] [DecidableEq V] (w : E → ℝ) :
    (globalLaplacian F q w).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, globalLaplacian_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [(isSymm_elemLaplacian F q e).apply u v]
theorem sum_globalLaplacian_row [Fintype V] [DecidableEq V] [Fintype E] (w : E → ℝ)
    (u : V) : ∑ v : V, globalLaplacian F q w u v = 0 := by
  simp only [globalLaplacian_apply]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.mul_sum, sum_elemLaplacian_row, mul_zero]
@[simp] theorem globalLaplacian_mulVec_ones [Fintype V] [DecidableEq V] [Fintype E] (w : E → ℝ) :
    globalLaplacian F q w *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  ext u; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, sum_globalLaplacian_row]

/-- Edge stress kernel `ω(u, v) = -L(w)_{u, v}` (`u ≠ v`) induced by `globalLaplacian F q w`. -/
def dirichletEdgeStress [Fintype E] [DecidableEq V] (w : E → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else -globalLaplacian F q w u v
theorem dirichletEdgeStress_def [Fintype E] [DecidableEq V] (w : E → ℝ) (u v : V) :
    dirichletEdgeStress F q w u v = if u = v then 0 else -globalLaplacian F q w u v := by rfl
@[simp, grind =] theorem dirichletEdgeStress_diag [Fintype E] [DecidableEq V] (w : E → ℝ)
    (u : V) : dirichletEdgeStress F q w u u = 0 := by simp [dirichletEdgeStress_def]
@[simp, grind =] theorem dirichletEdgeStress_of_ne [Fintype E] [DecidableEq V] (w : E → ℝ)
    {u v : V} (huv : u ≠ v) : dirichletEdgeStress F q w u v = -globalLaplacian F q w u v := by
  simp [dirichletEdgeStress_def, huv]
theorem isFrameworkStress_dirichletEdgeStress [Fintype E] [DecidableEq V] (w : E → ℝ) :
    EuclideanGeometry.IsFrameworkStress F.commGraph (dirichletEdgeStress F q w) := by
  rw [EuclideanGeometry.isFrameworkStress_iff]; refine ⟨fun u v ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases h : u = v
    · subst h; rfl
    · rw [dirichletEdgeStress_of_ne F q w h, dirichletEdgeStress_of_ne F q w (Ne.symm h),
        (isSymm_globalLaplacian F q w).apply u v]
  · by_cases h : u = v
    · subst h; exact dirichletEdgeStress_diag F q w u
    · rw [dirichletEdgeStress_of_ne F q w h, neg_eq_zero, globalLaplacian_apply]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : u ∉ Set.range (F.verts e) ∨ v ∉ Set.range (F.verts e) := by
        by_contra hmem; push Not at hmem
        exact huv (F.commGraph_adj_iff.mpr ⟨h, e, hmem.1, hmem.2⟩)
      rw [elemLaplacian_eq_zero_of_not_mem F q e hnot, mul_zero]
theorem stressMatrix_dirichletEdgeStress [Fintype V] [DecidableEq V] [Fintype E] (w : E → ℝ) :
    EuclideanGeometry.stressMatrix (dirichletEdgeStress F q w) = globalLaplacian F q w := by
  ext u v; by_cases huv : u = v
  · subst huv; rw [EuclideanGeometry.stressMatrix_apply_diag]
    have hoff : ∑ k ∈ Finset.univ.erase u, dirichletEdgeStress F q w u k =
        -∑ k ∈ Finset.univ.erase u, globalLaplacian F q w u k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦
        dirichletEdgeStress_of_ne F q w (Finset.ne_of_mem_erase hk).symm
    have hrow := sum_globalLaplacian_row F q w u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hrow; rw [hoff]; linarith
  · rw [EuclideanGeometry.stressMatrix_apply_of_ne _ huv, dirichletEdgeStress_of_ne F q w huv,
      neg_neg]

/-- Follower principal submatrix `L_FF(w)` of `globalLaplacian F q w` indexed by followers. -/
def followerLaplacian [Fintype E] [DecidableEq V] (w : E → ℝ) (leaders : Set V) :
    Matrix {i : V // i ∉ leaders} {i : V // i ∉ leaders} ℝ :=
  (globalLaplacian F q w).submatrix Subtype.val Subtype.val
theorem followerLaplacian_def [Fintype E] [DecidableEq V] (w : E → ℝ) (leaders : Set V) :
    followerLaplacian F q w leaders =
      (globalLaplacian F q w).submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] theorem followerLaplacian_apply [Fintype E] [DecidableEq V] (w : E → ℝ)
    (leaders : Set V) (i j : {i : V // i ∉ leaders}) :
    followerLaplacian F q w leaders i j = globalLaplacian F q w i.1 j.1 := by rfl
private lemma isSymm_followerLaplacian [Fintype E] [DecidableEq V] (w : E → ℝ) (leaders : Set V) :
    (followerLaplacian F q w leaders).IsSymm := by
  rw [followerLaplacian_def]; exact (isSymm_globalLaplacian F q w).submatrix Subtype.val

/-- Under follower equilibrium of `q`, `p_aff(u) = A q(u) + b` is harmonic on all followers. -/
theorem sum_globalLaplacian_affine_eq_zero [Fintype V] [DecidableEq V] [Fintype E] (w : E → ℝ)
    {leaders : Set V} (heq : ∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w i j • q j = 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    ∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w i j • p_aff.ofLp j = 0 := by
  intro p_aff i hi
  simp only [p_aff, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_globalLaplacian_row, zero_smul, add_zero]
  have hlin : ∑ j : V, globalLaplacian F q w i j • A.toEuclideanLin (q j) =
      A.toEuclideanLin (∑ j : V, globalLaplacian F q w i j • q j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul A.toEuclideanLin _ _).symm
  rw [hlin, heq i hi, map_zero]

/-- SDP feasibility: `L_FF(w) - λ I ⪰ 0`, follower equilibrium on `q`, and `λ ≥ λ_min`. -/
def IsSDPFeasible [Fintype E] [Fintype V] [DecidableEq V] (leaders : Set V) (lamMin : ℝ)
    (w : PiLp 2 (fun _ : E ↦ ℝ)) (lam : ℝ) : Prop :=
  (followerLaplacian F q w.ofLp leaders - lam • 1).PosSemidef ∧
    (∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w.ofLp i j • q j = 0) ∧ lamMin ≤ lam
theorem isSDPFeasible_def [Fintype E] [Fintype V] [DecidableEq V] (leaders : Set V) (lamMin : ℝ)
    (w : PiLp 2 (fun _ : E ↦ ℝ)) (lam : ℝ) : IsSDPFeasible F q leaders lamMin w lam =
      ((followerLaplacian F q w.ofLp leaders - lam • 1).PosSemidef ∧
        (∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w.ofLp i j • q j = 0) ∧ lamMin ≤ lam) := by
  rfl

/-- The joint feasible set `{(w, λ) | IsSDPFeasible F q leaders lamMin w lam}` is convex. -/
theorem convex_sdpFeasibleSet [Fintype E] [Fintype V] [DecidableEq V] (leaders : Set V)
    (lamMin : ℝ) :
    Convex ℝ {p : PiLp 2 (fun _ : E ↦ ℝ) × ℝ | IsSDPFeasible F q leaders lamMin p.1 p.2} := by
  rintro ⟨w₁, lam₁⟩ hw₁ ⟨w₂, lam₂⟩ hw₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, isSDPFeasible_def] at hw₁ hw₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · have hcomb :
        followerLaplacian F q (a • w₁ + b • w₂).ofLp leaders - (a * lam₁ + b * lam₂) • 1 =
          a • (followerLaplacian F q w₁.ofLp leaders - lam₁ • 1) +
          b • (followerLaplacian F q w₂.ofLp leaders - lam₂ • 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        followerLaplacian_apply, globalLaplacian_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_sub, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hcomb]; exact (hw₁.1.smul ha).add (hw₂.1.smul hb)
  · intro i hi; change ∑ j : V, globalLaplacian F q (a • w₁.ofLp + b • w₂.ofLp) i j • q j = 0
    simp only [globalLaplacian_add, globalLaplacian_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hw₁.2.1 i hi, hw₂.2.1 i hi, smul_zero, smul_zero, add_zero]
  · calc lamMin = a * lamMin + b * lamMin := by rw [← add_mul, hab, one_mul]
      _ ≤ a * lam₁ + b * lam₂ := add_le_add (mul_le_mul_of_nonneg_left hw₁.2.2 ha)
          (mul_le_mul_of_nonneg_left hw₂.2.2 hb)

end ExplicitCarriers

/-! ### 2. Quadratic Forms, Collapse, Harmonic Interpolation, and SDP Guarantees -/

section NonDegenerateAndSDP

variable {V E : Type*} {d : ℕ} {F : SimplicialFormation V E d} {q : V → EuclideanSpace ℝ (Fin d)}

@[simp, grind =] theorem isSDPFeasible_iff [Fintype E] [Fintype V] [DecidableEq V]
    {leaders : Set V} {lamMin : ℝ} {w : PiLp 2 (fun _ : E ↦ ℝ)} {lam : ℝ} :
    IsSDPFeasible F q leaders lamMin w lam ↔
      (followerLaplacian F q w.ofLp leaders - lam • 1).PosSemidef ∧
        (∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w.ofLp i j • q j = 0) ∧ lamMin ≤ lam :=
  Iff.rfl

theorem posDef_transpose_mul_shapeMatrix (hq : NonDegenerateReference F q) (e : E) :
    ((shapeMatrix F q e)ᵀ * shapeMatrix F q e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdet := isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
    exact dotProduct_self_pos fun h0 ↦ hx (by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using
        congrArg ((shapeMatrix F q e)⁻¹ *ᵥ ·) h0)
theorem isUnit_transpose_mul_shapeMatrix (hq : NonDegenerateReference F q) (e : E) :
    IsUnit ((shapeMatrix F q e)ᵀ * shapeMatrix F q e) :=
  (posDef_transpose_mul_shapeMatrix hq e).isUnit
theorem refMetricInv_eq_inv_mul_inv_transpose (hq : NonDegenerateReference F q) (e : E) :
    refMetricInv F q e = (shapeMatrix F q e)⁻¹ * ((shapeMatrix F q e)⁻¹)ᵀ := by
  have hdet := isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  have hdetT : IsUnit (shapeMatrix F q e)ᵀ.det := by rwa [Matrix.det_transpose]
  rw [refMetricInv_def]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shapeMatrix F q e), Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv _ hdetT]
theorem posDef_refMetricInv (hq : NonDegenerateReference F q) (e : E) :
    (refMetricInv F q e).PosDef := by
  rw [refMetricInv_def]; exact (posDef_transpose_mul_shapeMatrix hq e).inv
theorem posSemidef_localStiffnessBasis (hq : NonDegenerateReference F q) (e : E) :
    (localStiffnessBasis F q e).PosSemidef := by
  let M : Matrix (Fin d) (Fin (d + 1)) ℝ := ((shapeMatrix F q e)⁻¹)ᵀ * simplexDiffMatrix d
  have hfac : localStiffnessBasis F q e = Mᴴ * M := by
    rw [conjTranspose_eq_transpose_of_trivial]; dsimp only [M]
    rw [localStiffnessBasis_def, refMetricInv_eq_inv_mul_inv_transpose hq e,
      Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma dotProduct_localStiffnessBasis_mulVec_eq_zero_iff (hq : NonDegenerateReference F q)
    (e : E) (x : Fin (d + 1) → ℝ) :
    x ⬝ᵥ (localStiffnessBasis F q e *ᵥ x) = 0 ↔ ∀ a : Fin (d + 1), x a = x 0 := by
  have hB (k : Fin d) : (simplexDiffMatrix d *ᵥ x) k = x k.succ - x 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, simplexDiffMatrix_apply_zero,
      simplexDiffMatrix_apply_succ, neg_one_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  let y := simplexDiffMatrix d *ᵥ x
  have hquad : x ⬝ᵥ (localStiffnessBasis F q e *ᵥ x) = y ⬝ᵥ (refMetricInv F q e *ᵥ y) := by
    dsimp only [y]; rw [localStiffnessBasis_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hy0 : y ⬝ᵥ (refMetricInv F q e *ᵥ y) = 0 ↔ y = 0 := by
    refine ⟨fun h0 ↦ ?_, fun hy ↦ by simp [hy]⟩
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_refMetricInv hq e)).2 hne
    simp only [star_trivial] at hpos; linarith
  rw [hquad, hy0]; constructor
  · intro hx a; refine Fin.cases rfl (fun k ↦ ?_) a
    have hk : (simplexDiffMatrix d *ᵥ x) k = 0 := congrFun hx k; rwa [hB, sub_eq_zero] at hk
  · intro hx; ext k; change (simplexDiffMatrix d *ᵥ x) k = 0; rw [hB, hx k.succ, sub_self]

private lemma psiDE_deformationGrad_eq_trace_elemPosMatrix (hq : NonDegenerateReference F q)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    psiDE (deformationGrad F q p e) =
      ((elemPosMatrix F p e)ᵀ * localStiffnessBasis F q e * elemPosMatrix F p e).trace := by
  have hS : shapeMatrix F p e = (elemPosMatrix F p e)ᵀ * (simplexDiffMatrix d)ᵀ := by
    rw [← transpose_simplexDiffMatrix_mul_elemPosMatrix F p e, Matrix.transpose_mul]
  have hprod : deformationGrad F q p e * (deformationGrad F q p e)ᵀ =
      (elemPosMatrix F p e)ᵀ * localStiffnessBasis F q e * elemPosMatrix F p e := by
    rw [deformationGrad_def, hS, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, localStiffnessBasis_def,
      refMetricInv_eq_inv_mul_inv_transpose hq e]; simp only [Matrix.mul_assoc]
  rw [psiDE_def, ← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, hprod]

/-- Local Dirichlet energy expressed as a quadratic form in `localStiffnessBasis F q e`. -/
theorem psiDE_deformationGrad_eq_sum_localStiffnessBasis (hq : NonDegenerateReference F q)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    psiDE (deformationGrad F q p e) = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      localStiffnessBasis F q e a b * ⟪p (F.verts e a), p (F.verts e b)⟫_ℝ := by
  rw [psiDE_deformationGrad_eq_trace_elemPosMatrix hq p e, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, elemPosMatrix_apply,
    Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Weighted local matrix-trace identity `tr(P_eᵀ (w_e L_e) P_e) = w_e Ψ_DE(F_e(p))`. -/
theorem trace_elemPosMatrix_localStiffnessBasis (hq : NonDegenerateReference F q) (w : E → ℝ)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    ((elemPosMatrix F p e)ᵀ * (w e • localStiffnessBasis F q e) * elemPosMatrix F p e).trace =
      w e * psiDE (deformationGrad F q p e) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    psiDE_deformationGrad_eq_trace_elemPosMatrix hq p e]

theorem elemLaplacian_verts [DecidableEq V] (hq : NonDegenerateReference F q) (e : E)
    (a b : Fin (d + 1)) :
    elemLaplacian F q e (F.verts e a) (F.verts e b) = localStiffnessBasis F q e a b := by
  simp only [elemLaplacian_apply, (hq.verts_injective e).eq_iff, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
theorem posSemidef_elemLaplacian [Finite V] [DecidableEq V] (hq : NonDegenerateReference F q)
    (e : E) : (elemLaplacian F q e).PosSemidef := by
  cases nonempty_fintype V; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_elemLaplacian F q e), fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_elemLaplacian_mulVec]
  simpa only [star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_localStiffnessBasis hq e)).2 _

/-- Weighted Dirichlet energy equals the global Laplacian inner-product quadratic form. -/
theorem totalEnergy_psiDE_eq_laplacian_quadForm [Fintype V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) (w : E → ℝ) (p : Config V d) :
    totalEnergy F q w psiDE p =
      ∑ u : V, ∑ v : V, globalLaplacian F q w u v * ⟪p.ofLp u, p.ofLp v⟫_ℝ := by
  rw [totalEnergy_def]
  have helem (e : E) : psiDE (deformationGrad F q p.ofLp e) =
      ∑ u : V, ∑ v : V, elemLaplacian F q e u v * ⟪p.ofLp u, p.ofLp v⟫_ℝ := by
    rw [psiDE_deformationGrad_eq_sum_localStiffnessBasis hq p.ofLp e,
      ← sum_elemLaplacian_mul F q e (fun u v ↦ ⟪p.ofLp u, p.ofLp v⟫_ℝ)]
  simp_rw [helem, globalLaplacian_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix-trace equivalence `V(p) = tr(Pᵀ L(w) P)` for the weighted Dirichlet energy. -/
theorem totalEnergy_psiDE_eq_trace_configMatrix [Fintype V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) (w : E → ℝ) (p : Config V d) :
    totalEnergy F q w psiDE p =
      ((configMatrix p)ᵀ * globalLaplacian F q w * configMatrix p).trace := by
  rw [totalEnergy_psiDE_eq_laplacian_quadForm hq w p, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, configMatrix_apply,
    Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Kronecker trace identity `V(p) = tr(pᵀ (L(w) ⊗ I_d) p)` for the weighted Dirichlet energy. -/
theorem totalEnergy_psiDE_eq_trace_kronecker [Fintype V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) (w : E → ℝ) (p : Config V d) :
    let pCol := Matrix.replicateCol (Fin 1) (fun ur : V × Fin d ↦ p.ofLp ur.1 ur.2)
    totalEnergy F q w psiDE p = (pColᵀ * Matrix.kroneckerMap (· * ·)
      (globalLaplacian F q w) (1 : Matrix (Fin d) (Fin d) ℝ) * pCol).trace := by
  intro pCol; rw [totalEnergy_psiDE_eq_laplacian_quadForm hq w p, Matrix.trace]
  simp only [pCol, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.replicateCol_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    rw [(isSymm_globalLaplacian F q w).apply u v]; ring

private lemma dotProduct_globalLaplacian_mulVec [Fintype V] [DecidableEq V] [Fintype E]
    (w : E → ℝ) (x : V → ℝ) : x ⬝ᵥ (globalLaplacian F q w *ᵥ x) =
      ∑ e : E, w e * ((x ∘ F.verts e) ⬝ᵥ (localStiffnessBasis F q e *ᵥ (x ∘ F.verts e))) := by
  rw [globalLaplacian_def, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_elemLaplacian_mulVec]
theorem posSemidef_globalLaplacian [Finite V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) {w : E → ℝ} (hw : ∀ e : E, 0 ≤ w e) :
    (globalLaplacian F q w).PosSemidef := by
  rw [globalLaplacian_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun e _ ↦ (posSemidef_elemLaplacian hq e).smul (hw e)

private lemma exists_const_of_forall_elem_const [DecidableEq V] [NeZero d]
    (hconn : DualGraphConnected F) {α : Type*} (f : V → α)
    (helem : ∀ (e : E) (a : Fin (d + 1)), f (F.verts e a) = f (F.verts e 0)) :
    ∃ c : α, ∀ u : V, f u = c := by
  have hadj_eq : ∀ {e₁ e₂ : E}, F.dualGraph.Adj e₁ e₂ → f (F.verts e₁ 0) = f (F.verts e₂ 0) := by
    intro e₁ e₂ hadj
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (le_trans NeZero.one_le (F.dualGraph_adj_iff.mp hadj).2)
    rw [Finset.mem_inter, F.mem_vertexSet_iff, F.mem_vertexSet_iff] at hv
    obtain ⟨⟨a₁, rfl⟩, ⟨a₂, hv₂⟩⟩ := hv; rw [← helem e₁ a₁, ← hv₂, helem e₂ a₂]
  have hreach_eq : ∀ {e₁ e₂ : E}, F.dualGraph.Reachable e₁ e₂ →
      f (F.verts e₁ 0) = f (F.verts e₂ 0) := by
    rintro e₁ e₂ ⟨w⟩; induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  rw [dualGraphConnected_iff] at hconn; obtain ⟨e₀⟩ := hconn.nonempty
  refine ⟨f (F.verts e₀ 0), fun u ↦ ?_⟩
  obtain ⟨e, a, rfl⟩ := F.covers u; exact (helem e a).trans (hreach_eq (hconn.preconnected e e₀))

/-- For connected dual graph and positive weights, `ker L(w)` consists of constant vectors. -/
theorem globalLaplacian_mulVec_eq_zero_iff [Fintype V] [DecidableEq V] [Fintype E] [NeZero d]
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) (x : V → ℝ) :
    globalLaplacian F q w *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ u : V, x u = c := by
  have hpsd := posSemidef_globalLaplacian hq fun e ↦ (hw e).le
  have h0 := hpsd.dotProduct_mulVec_zero_iff (x := x); simp only [star_trivial] at h0
  rw [← h0, dotProduct_globalLaplacian_mulVec]; constructor
  · intro hsum
    have hnn : ∀ e ∈ Finset.univ,
        0 ≤ w e * ((x ∘ F.verts e) ⬝ᵥ (localStiffnessBasis F q e *ᵥ (x ∘ F.verts e))) :=
      fun e _ ↦ mul_nonneg (hw e).le (by simpa only [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_localStiffnessBasis hq e)).2 _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    refine exists_const_of_forall_elem_const hconn x fun e a ↦ ?_
    have he := (mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (hw e).ne'
    exact (dotProduct_localStiffnessBasis_mulVec_eq_zero_iff hq e (x ∘ F.verts e)).mp he a
  · rintro ⟨c, hc⟩; refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [(dotProduct_localStiffnessBasis_mulVec_eq_zero_iff hq e (x ∘ F.verts e)).mpr
      (fun _ ↦ by simp [hc]), mul_zero]

/-- Unconstrained positive-weight Dirichlet energy is zero iff all agents collapse to a point. -/
theorem totalEnergy_psiDE_eq_zero_iff [DecidableEq V] [Fintype E] [NeZero d]
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) (p : Config V d) :
    totalEnergy F q w psiDE p = 0 ↔ ∃ t : EuclideanSpace ℝ (Fin d), ∀ u : V, p.ofLp u = t := by
  rw [totalEnergy_eq_zero_iff_forall F q hw psiDE_nonneg p]; constructor
  · intro hall
    refine exists_const_of_forall_elem_const hconn p.ofLp fun e a ↦ Fin.cases rfl (fun k ↦ ?_) a
    have hF0 : deformationGrad F q p.ofLp e = 0 := by
      have h0 := hall e; rwa [psiDE_def, sq_eq_zero_iff, norm_eq_zero] at h0
    have hS0 : shapeMatrix F p.ofLp e = 0 := by
      rw [← deformationGrad_mul_shapeMatrix hq p.ofLp e, hF0, Matrix.zero_mul]
    ext r; have hr := congrFun (congrFun hS0 r) k
    rwa [shapeMatrix_apply, Matrix.zero_apply, sub_eq_zero] at hr
  · rintro ⟨t, ht⟩ e
    have hp : p.ofLp = fun u ↦ (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (q u) + t := by
      ext u r; simp [ht u]
    rw [hp, deformationGrad_affine hq fun _ _ ↦ rfl, psiDE_def, norm_zero, zero_pow two_ne_zero]

private lemma sum_eq_sum_followers [Fintype V] (leaders : Set V) [DecidablePred (· ∈ leaders)]
    {M : Type*} [AddCommMonoid M] (f : V → M) (hf : ∀ l ∈ leaders, f l = 0) :
    ∑ u : V, f u = ∑ i : {i : V // i ∉ leaders}, f i.1 := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun u : V ↦ u ∉ leaders) Finset.univ)]
  · exact Finset.sum_subtype (Finset.univ.filter (fun u : V ↦ u ∉ leaders))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f
  · intro u _ hu; rw [Finset.mem_filter] at hu
    exact hf u (by by_contra hnot; exact hu ⟨Finset.mem_univ u, hnot⟩)

/-- For positive weights, connected dual graph, and nonempty leaders, `L_FF(w)` is `PosDef`. -/
theorem posDef_followerLaplacian_of_pos_weights [Finite V] [DecidableEq V] [Fintype E] [NeZero d]
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {leaders : Set V} (hleaders : leaders.Nonempty) :
    (followerLaplacian F q w leaders).PosDef := by
  classical
  cases nonempty_fintype V; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_followerLaplacian F q w leaders),
    fun y hy ↦ ?_⟩; simp only [star_trivial]
  let x : V → ℝ := fun u ↦ if hu : u ∈ leaders then 0 else y ⟨u, hu⟩
  have hx_lead : ∀ l ∈ leaders, x l = 0 := fun l hl ↦ by simp [x, hl]
  have hsub : x ⬝ᵥ (globalLaplacian F q w *ᵥ x) =
      y ⬝ᵥ (followerLaplacian F q w leaders *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [sum_eq_sum_followers leaders _ fun l hl ↦ by simp [hx_lead l hl]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_sum_followers leaders _ fun l hl ↦ by simp [hx_lead l hl]]
    simp only [x, i.2, ↓reduceDIte]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte, followerLaplacian_apply]
  rw [← hsub]; have hpsd := posSemidef_globalLaplacian hq fun e ↦ (hw e).le
  have hnn : 0 ≤ x ⬝ᵥ (globalLaplacian F q w *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hz := hpsd.dotProduct_mulVec_zero_iff (x := x); simp only [star_trivial] at hz
  obtain ⟨c, hc⟩ := (globalLaplacian_mulVec_eq_zero_iff hq hconn hw x).mp (hz.mp hzero.symm)
  obtain ⟨l₀, hl₀⟩ := hleaders; have hc0 : c = 0 := by rw [← hc l₀, hx_lead l₀ hl₀]
  exact hy (funext fun i ↦ by simpa [x, i.2, hc0] using hc i.1)

/-- Every affine configuration `p_aff(u) = A q(u) + b` has constant deformation `F_e = A`. -/
theorem deformationGrad_affine_config (hq : NonDegenerateReference F q)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    ∀ e : E, deformationGrad F q p_aff.ofLp e = A :=
  fun _ ↦ deformationGrad_affine hq fun _ _ ↦ rfl

private lemma totalEnergy_psiDE_sub_affine_eq_follower_quadForm
    [Fintype V] [DecidableEq V] [Fintype E] (hq : NonDegenerateReference F q) (w : E → ℝ)
    {leaders : Set V} [DecidablePred (· ∈ leaders)]
    (heq : ∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w i j • q j = 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {p : Config V d} (hbdry : ∀ l ∈ leaders, p.ofLp l = A.toEuclideanLin (q l) + b) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    let δ : Config V d := p - p_aff
    totalEnergy F q w psiDE p - totalEnergy F q w psiDE p_aff =
      ∑ r : Fin d, (fun i : {i : V // i ∉ leaders} ↦ δ.ofLp i.1 r) ⬝ᵥ
        (followerLaplacian F q w leaders *ᵥ fun i : {i : V // i ∉ leaders} ↦ δ.ofLp i.1 r) := by
  intro p_aff δ; have hp : p = p_aff + δ := by simp [δ]
  have hδ_lead : ∀ l ∈ leaders, δ.ofLp l = 0 := fun l hl ↦ by simp [δ, p_aff, hbdry l hl]
  have hlap := sum_globalLaplacian_affine_eq_zero F q w heq A b; dsimp only at hlap
  have hc1 : ∑ u : V, ∑ v : V, globalLaplacian F q w u v * ⟪δ.ofLp u, p_aff.ofLp v⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hu : ∑ v : V, globalLaplacian F q w u v * ⟪δ.ofLp u, p_aff.ofLp v⟫_ℝ =
        ⟪δ.ofLp u, ∑ v : V, globalLaplacian F q w u v • p_aff.ofLp v⟫_ℝ := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_right _ _ _).symm
    rw [hu]; by_cases hul : u ∈ leaders
    · rw [hδ_lead u hul, inner_zero_left]
    · rw [hlap u hul, inner_zero_right]
  have hc2 : ∑ u : V, ∑ v : V, globalLaplacian F q w u v * ⟪p_aff.ofLp u, δ.ofLp v⟫_ℝ = 0 := by
    rw [Finset.sum_comm, ← hc1]; refine Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ by rw [(isSymm_globalLaplacian F q w).apply v u,
        real_inner_comm]
  trans ∑ u : V, ∑ v : V, globalLaplacian F q w u v * ⟪δ.ofLp u, δ.ofLp v⟫_ℝ
  · rw [totalEnergy_psiDE_eq_laplacian_quadForm hq w p,
      totalEnergy_psiDE_eq_laplacian_quadForm hq w p_aff, hp]
    simp only [PiLp.add_apply, inner_add_left, inner_add_right, mul_add, Finset.sum_add_distrib]
    linarith [hc1, hc2]
  · rw [sum_eq_sum_followers leaders _ fun l hl ↦ by simp [hδ_lead l hl]]
    have hsub : ∑ i : {i : V // i ∉ leaders}, ∑ v : V,
        globalLaplacian F q w i.1 v * ⟪δ.ofLp i.1, δ.ofLp v⟫_ℝ =
        ∑ i : {i : V // i ∉ leaders}, ∑ j : {i : V // i ∉ leaders},
          followerLaplacian F q w leaders i j * ⟪δ.ofLp i.1, δ.ofLp j.1⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦
        sum_eq_sum_followers leaders _ fun l hl ↦ by simp [hδ_lead l hl]
    rw [hsub]; simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under follower equilibrium and `PosDef` follower Laplacian, `p_aff` minimizes energy. -/
theorem totalEnergy_psiDE_affine_le [Fintype V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) {w : E → ℝ} {leaders : Set V}
    (hpd : (followerLaplacian F q w leaders).PosDef)
    (heq : ∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w i j • q j = 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {p : Config V d} (hbdry : ∀ l ∈ leaders, p.ofLp l = A.toEuclideanLin (q l) + b) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    totalEnergy F q w psiDE p_aff ≤ totalEnergy F q w psiDE p := by
  classical
  intro p_aff; have hdiff := totalEnergy_psiDE_sub_affine_eq_follower_quadForm hq w heq A b hbdry
  dsimp only at hdiff
  have hnn : 0 ≤ ∑ r : Fin d, (fun i : {i : V // i ∉ leaders} ↦ (p - p_aff).ofLp i.1 r) ⬝ᵥ
      (followerLaplacian F q w leaders *ᵥ fun i ↦ (p - p_aff).ofLp i.1 r) :=
    Finset.sum_nonneg fun _ _ ↦ by simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpd.posSemidef).2 _
  linarith

/-- Unique harmonic affine interpolation: `p_aff` is the unique minimizer matching leader data. -/
theorem totalEnergy_psiDE_eq_affine_iff [Fintype V] [DecidableEq V] [Fintype E]
    (hq : NonDegenerateReference F q) {w : E → ℝ} {leaders : Set V}
    (hpd : (followerLaplacian F q w leaders).PosDef)
    (heq : ∀ i ∉ leaders, ∑ j : V, globalLaplacian F q w i j • q j = 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {p : Config V d} (hbdry : ∀ l ∈ leaders, p.ofLp l = A.toEuclideanLin (q l) + b) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    totalEnergy F q w psiDE p = totalEnergy F q w psiDE p_aff ↔ p = p_aff := by
  classical
  intro p_aff; refine ⟨fun henergy ↦ ?_, fun hp ↦ by rw [hp]⟩
  have hdiff := totalEnergy_psiDE_sub_affine_eq_follower_quadForm hq w heq A b hbdry
  dsimp only at hdiff; rw [henergy, sub_self] at hdiff
  have hnn : ∀ r ∈ Finset.univ, 0 ≤ (fun i : {i : V // i ∉ leaders} ↦ (p - p_aff).ofLp i.1 r) ⬝ᵥ
      (followerLaplacian F q w leaders *ᵥ fun i ↦ (p - p_aff).ofLp i.1 r) := fun _ _ ↦ by
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpd.posSemidef).2 _
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff.symm
  ext u r; by_cases hul : u ∈ leaders
  · simp [p_aff, hbdry u hul]
  · let y : {i : V // i ∉ leaders} → ℝ := fun j ↦ (p - p_aff).ofLp j.1 r
    have hy0 : y = 0 := by
      by_contra hne; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
      simp only [star_trivial] at hpos; exact hpos.ne' (hall r (Finset.mem_univ r))
    simpa only [y, Pi.zero_apply, PiLp.sub_apply, sub_eq_zero] using congrFun hy0 ⟨u, hul⟩

/-- Every SDP-feasible pair `(w, λ)` with `0 < lamMin` certifies `PosDef` of `L_FF(w)`. -/
theorem IsSDPFeasible.posDef_followerLaplacian [Fintype E] [Fintype V] [DecidableEq V]
    {leaders : Set V} {lamMin : ℝ} {w : PiLp 2 (fun _ : E ↦ ℝ)} {lam : ℝ}
    (hfeas : IsSDPFeasible F q leaders lamMin w lam) (hlam : 0 < lamMin) :
    (followerLaplacian F q w.ofLp leaders).PosDef := by
  classical
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam hfeas.2.2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_followerLaplacian F q w.ofLp leaders),
    fun y hy ↦ ?_⟩; simp only [star_trivial]
  have hpsd : 0 ≤ y ⬝ᵥ ((followerLaplacian F q w.ofLp leaders - lam • 1) *ᵥ y) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hfeas.1).2 y
  have hsplit : y ⬝ᵥ (followerLaplacian F q w.ofLp leaders *ᵥ y) =
      y ⬝ᵥ ((followerLaplacian F q w.ofLp leaders - lam • 1) *ᵥ y) + lam * (y ⬝ᵥ y) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]; ring
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos hy; rw [hsplit]; nlinarith

/-- Any SDP-feasible `(w, λ)` with `0 < lamMin` yields unique affine boundary interpolation. -/
theorem IsSDPFeasible.totalEnergy_psiDE_eq_affine_iff [Fintype E] [Fintype V] [DecidableEq V]
    (hq : NonDegenerateReference F q) {leaders : Set V} {lamMin : ℝ}
    {w : PiLp 2 (fun _ : E ↦ ℝ)} {lam : ℝ}
    (hfeas : IsSDPFeasible F q leaders lamMin w lam) (hlam : 0 < lamMin)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {p : Config V d} (hbdry : ∀ l ∈ leaders, p.ofLp l = A.toEuclideanLin (q l) + b) :
    let p_aff : Config V d := WithLp.toLp 2 fun u ↦ A.toEuclideanLin (q u) + b
    totalEnergy F q w.ofLp psiDE p = totalEnergy F q w.ofLp psiDE p_aff ↔ p = p_aff :=
  Papers.arxiv_2604_04027.totalEnergy_psiDE_eq_affine_iff hq
    (hfeas.posDef_followerLaplacian hlam) hfeas.2.1 A b hbdry

end NonDegenerateAndSDP

/-! ### 3. Concrete Non-Degenerate 2D SDP Feasibility Witness -/

private def diamondFormation : SimplicialFormation (Fin 5) (Fin 4) 2 where
  verts := ![![4, 0, 1], ![4, 1, 2], ![4, 2, 3], ![4, 3, 0]]
  covers v := by
    fin_cases v <;> [exact ⟨0, 1, rfl⟩; exact ⟨0, 2, rfl⟩; exact ⟨1, 2, rfl⟩;
      exact ⟨2, 2, rfl⟩; exact ⟨0, 0, rfl⟩]
private def diamondRef : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  fun v ↦ WithLp.toLp 2 (![![1, 0], ![0, 1], ![-1, 0], ![0, -1], ![0, 0]] v)

/-- Concrete 2D simplicial formation witness with signed weights satisfying `IsSDPFeasible` at
positive margin `lamMin = 1`. -/
theorem exists_twoDim_sdpFeasible_witness :
    ∃ (F : SimplicialFormation (Fin 5) (Fin 4) 2) (q : Fin 5 → EuclideanSpace ℝ (Fin 2))
      (leaders : Set (Fin 5)) (w : PiLp 2 (fun _ : Fin 4 ↦ ℝ)) (lam : ℝ),
      NonDegenerateReference F q ∧ DualGraphConnected F ∧ leaders.Nonempty ∧
      (Set.univ \ leaders).Nonempty ∧ (∃ e : Fin 4, w.ofLp e < 0) ∧
      IsSDPFeasible F q leaders 1 w lam := by
  let leaders : Set (Fin 5) := {u : Fin 5 | u ≠ 4}
  let w : PiLp 2 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 2 ![3, -1, 3, -1]
  refine ⟨diamondFormation, diamondRef, leaders, w, 8, ?_, ?_, ⟨0, by simp [leaders]⟩,
    ⟨4, by simp [leaders]⟩, ⟨1, by simp [w]⟩, ?_⟩
  · rw [nonDegenerateReference_iff]; intro e
    rw [affineIndependent_iff_linearIndependent_vsub ℝ
      (fun k : Fin 3 ↦ diamondRef (diamondFormation.verts e k)) 0]
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    have huniv : (Finset.univ : Finset {m : Fin 3 // m ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have h0 := congrFun (congrArg WithLp.ofLp hc) 0
    have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    rw [WithLp.ofLp_sum, Finset.sum_apply, huniv, Finset.sum_pair (by decide)] at h0 h1
    fin_cases e <;> rcases k with ⟨k, hk⟩ <;> fin_cases k <;>
      simp [diamondFormation, diamondRef, vsub_eq_sub] at hk h0 h1 ⊢ <;> linarith
  · rw [dualGraphConnected_iff]; refine SimpleGraph.Connected.mk fun e₁ e₂ ↦ ?_
    have hadj (e : Fin 3) : diamondFormation.dualGraph.Adj e.castSucc e.succ := by
      fin_cases e <;> (rw [SimplicialFormation.dualGraph_adj_iff,
        SimplicialFormation.vertexSet_def, SimplicialFormation.vertexSet_def]; decide)
    have hr0 (e : Fin 4) : diamondFormation.dualGraph.Reachable 0 e := by
      fin_cases e <;> [exact .refl 0; exact (hadj 0).reachable;
        exact (hadj 0).reachable.trans (hadj 1).reachable;
        exact ((hadj 0).reachable.trans (hadj 1).reachable).trans (hadj 2).reachable]
    exact (hr0 e₁).symm.trans (hr0 e₂)
  · rw [isSDPFeasible_iff]
    have hgram (e : Fin 4) : (shapeMatrix diamondFormation diamondRef e)ᵀ *
        shapeMatrix diamondFormation diamondRef e = 1 := by
      ext i j; fin_cases e <;> fin_cases i <;> fin_cases j <;>
        simp [diamondFormation, diamondRef, Matrix.mul_apply, Fin.sum_univ_two, shapeMatrix_apply]
    have hbasis (e : Fin 4) : localStiffnessBasis diamondFormation diamondRef e =
        (simplexDiffMatrix 2)ᵀ * simplexDiffMatrix 2 := by
      rw [localStiffnessBasis_def, refMetricInv_def, hgram e,
        Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.mul_one]
    have hrow4 (j : Fin 5) : globalLaplacian diamondFormation diamondRef w.ofLp 4 j =
        ![(-2 : ℝ), -2, -2, -2, 8] j := by
      simp only [globalLaplacian_apply, elemLaplacian_apply, hbasis, Fin.sum_univ_succ,
        Fin.sum_univ_zero, Matrix.mul_apply, Matrix.transpose_apply, simplexDiffMatrix_apply_zero,
        simplexDiffMatrix_apply_succ]
      fin_cases j <;> norm_num [diamondFormation, w]
    refine ⟨?_, ?_, by norm_num⟩
    · have hzero : followerLaplacian diamondFormation diamondRef w.ofLp leaders -
          (8 : ℝ) • 1 = 0 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        obtain ⟨rfl, rfl⟩ : i = 4 ∧ j = 4 := ⟨by simpa [leaders] using hi,
          by simpa [leaders] using hj⟩
        rw [Matrix.sub_apply, followerLaplacian_apply, hrow4 4, Matrix.smul_apply,
          Matrix.one_apply, Matrix.zero_apply]; norm_num
      rw [hzero]; exact Matrix.PosSemidef.zero
    · intro i hi; obtain rfl : i = 4 := by simpa [leaders] using hi
      ext r; simp only [Fin.sum_univ_five, hrow4, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      fin_cases r <;> norm_num [diamondRef]

end Papers.arxiv_2604_04027

end
