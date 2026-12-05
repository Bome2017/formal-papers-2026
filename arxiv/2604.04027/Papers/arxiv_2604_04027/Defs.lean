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

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

/-!
# Core Definitions for Element-Based Formation Control (`arXiv:2604.04027v1`)

Simplicial formation complexes, dual adjacency graphs, non-degeneracy and connectivity assumptions,
discrete deformation gradients, invariant target manifolds, distortion energy densities and their
variational projection characterizations, first Piola--Kirchhoff stress tensors, and the distributed
gradient-based formation control law.

## Main declarations

- **Configurations and simplicial complexes**: `Config`, `SimplicialFormation`, `vertexSet`,
  `commGraph`, `dualGraph`, `NonDegenerateReference`, `DualGraphConnected`.
- **Shape matrices and deformation gradients**: `shapeMatrix`, `volumeWeight`, `deformationGrad`,
  `det_shapeMatrix_ne_zero`, `volumeWeight_pos`, `deformationGrad_mul_shapeMatrix`,
  `deformationGrad_toEuclideanLin_sub`, `deformationGrad_self`, `deformationGrad_affine`,
  `deformationGrad_left_mul`, `deformationGrad_translation`.
- **Target manifolds**: `manifoldT`, `manifoldTR`, `manifoldTS`, `manifoldTRS`.
- **Projections and distortion energies**: `projT`, `projTS`, `scaleTS`, `projTR`, `scaleTRS`,
  `projTRS`, `similarityCone`, `psiT`, `psiTR`, `psiTS`, `psiTRS`, `psiDE`, `totalEnergy`,
  `isLeast_psiT`, `isLeast_psiTS`, `isLeast_psiTR`, `psiTS_eq_frobenius_deviatoric`,
  `psiTRS_eq_sInf_similarity`, `psiTRS_nonneg`.
- **Stress tensors and distributed control law**: `stressT`, `stressTR`, `stressTS`, `stressTRS`,
  `stressDE`, `elemForce`, `controlField`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section II: `SimplicialFormation`, `commGraph`,
  `dualGraph`, `manifoldT`,
  `manifoldTR`, `manifoldTS`, `manifoldTRS`, `NonDegenerateReference`, `DualGraphConnected`.
- Section III: `shapeMatrix`, `deformationGrad`,
  `totalEnergy`, `volumeWeight`, `psiT`,
  `psiTR`, `psiTS`,
  `psiTRS`, `controlField`.
- Section IV: `psiDE`.
- Appendix: `projT`, `projTR`, `projTS`, `projTRS` and their variational
  minimization characterizations.

## Formalization Notes

- For `F` with `det F < 0` or rank-preserving reflections, the paper's SVD projection formula
  `U * Vᵀ ∈ SO(d)` (with positive singular values) fails `SO(d)` membership; `projTR` uses the
  Kabsch--Umeyama special orthogonal Procrustes maximizer from
  `PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes`, which agrees with `U * Vᵀ` and the
  polar factor whenever `0 < F.det`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Configuration Space, Simplicial Formation Complex, and Assumptions -/

section FormationComplex

/-- Euclidean multi-agent configuration space `(ℝ^d)^V` equipped with the standard `ℓ²` inner
product. -/
abbrev Config (V : Type*) (d : ℕ) := PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))

/-- A finite simplicial formation complex with vertex index type `V`, simplex index type `E`,
and ambient dimension `d`: each element `e : E` has an ordered `(d + 1)`-tuple of vertices and
every agent belongs to at least one element (tiling the formation). -/
@[ext]
structure SimplicialFormation (V E : Type*) (d : ℕ) where
  /-- Ordered `(d + 1)`-tuple of agent indices forming element `e`. -/
  verts : E → Fin (d + 1) → V
  /-- Every agent participates in at least one simplicial element. -/
  covers : ∀ v : V, ∃ e : E, v ∈ Set.range (verts e)

variable {V E : Type*} {d : ℕ}

/-- The finite set of vertex indices belonging to element `e`. -/
def SimplicialFormation.vertexSet (F : SimplicialFormation V E d) [DecidableEq V] (e : E) :
    Finset V :=
  Finset.univ.image (F.verts e)

theorem SimplicialFormation.vertexSet_def (F : SimplicialFormation V E d) [DecidableEq V] (e : E) :
    F.vertexSet e = Finset.univ.image (F.verts e) := by rfl

@[simp, grind =]
theorem SimplicialFormation.mem_vertexSet_iff (F : SimplicialFormation V E d) [DecidableEq V]
    {e : E} {v : V} : v ∈ F.vertexSet e ↔ v ∈ Set.range (F.verts e) := by
  simp [SimplicialFormation.vertexSet]

/-- The 1-skeleton communication/measurement graph `𝒢 = (𝒱, ℋ)` connecting every pair of
distinct agents belonging to a common simplicial element. -/
def SimplicialFormation.commGraph (F : SimplicialFormation V E d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, u ∈ Set.range (F.verts e) ∧ v ∈ Set.range (F.verts e)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim fun e he ↦ ⟨e, he.2, he.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem SimplicialFormation.commGraph_adj_iff (F : SimplicialFormation V E d) {u v : V} :
    F.commGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, u ∈ Set.range (F.verts e) ∧ v ∈ Set.range (F.verts e) := by
  exact Iff.rfl

/-- The dual graph `𝒢̂` on simplicial elements, joining two distinct elements whenever they share
at least `d` vertices (a `(d - 1)`-dimensional face). -/
def SimplicialFormation.dualGraph (F : SimplicialFormation V E d) [DecidableEq V] :
    SimpleGraph E where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ d ≤ (F.vertexSet e₁ ∩ F.vertexSet e₂).card
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem SimplicialFormation.dualGraph_adj_iff (F : SimplicialFormation V E d) [DecidableEq V]
    {e₁ e₂ : E} :
    F.dualGraph.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ d ≤ (F.vertexSet e₁ ∩ F.vertexSet e₂).card := by
  exact Iff.rfl

/-- **Assumption 1 (Non-degenerate Reference)**: for every simplex `e`, its reference vertices
`{q_{e_0}, ..., q_{e_d}}` are affinely independent in `ℝ^d`. -/
def NonDegenerateReference (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ e : E, AffineIndependent ℝ (fun k : Fin (d + 1) ↦ q (F.verts e k))

theorem nonDegenerateReference_def (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) :
    NonDegenerateReference F q =
      (∀ e : E, AffineIndependent ℝ (fun k : Fin (d + 1) ↦ q (F.verts e k))) := by rfl

@[simp, grind =]
theorem nonDegenerateReference_iff {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} :
    NonDegenerateReference F q ↔
      ∀ e : E, AffineIndependent ℝ (fun k : Fin (d + 1) ↦ q (F.verts e k)) := by exact Iff.rfl

/-- **Assumption 2 (Topology Connectivity)**: the dual graph `𝒢̂` on elements is connected. -/
def DualGraphConnected (F : SimplicialFormation V E d) [DecidableEq V] : Prop :=
  F.dualGraph.Connected

theorem dualGraphConnected_def (F : SimplicialFormation V E d) [DecidableEq V] :
    DualGraphConnected F = F.dualGraph.Connected := by rfl

@[simp, grind =]
theorem dualGraphConnected_iff {F : SimplicialFormation V E d} [DecidableEq V] :
    DualGraphConnected F ↔ F.dualGraph.Connected := by exact Iff.rfl

theorem NonDegenerateReference.verts_injective {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    Function.Injective (F.verts e) := by
  intro k₁ k₂ h
  exact (hq e).injective (congrArg q h)

theorem NonDegenerateReference.card_vertexSet {F : SimplicialFormation V E d} [DecidableEq V]
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    (F.vertexSet e).card = d + 1 := by
  rw [SimplicialFormation.vertexSet_def, Finset.card_image_of_injective _ (hq.verts_injective e),
    Finset.card_fin]

end FormationComplex

/-! ### 2. Shape Matrices and Discrete Deformation Gradient -/

section DeformationGradient

variable {V E : Type*} {d : ℕ}

/-- Local shape matrix `S_e(p) = [p_{e_1} - p_{e_0}, ..., p_{e_d} - p_{e_0}] ∈ ℝ^{d × d}`
whose `k`-th column is the relative edge vector from `e_0` to `e_{k+1}`. -/
def shapeMatrix (F : SimplicialFormation V E d) (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦ p (F.verts e k.succ) i - p (F.verts e 0) i

theorem shapeMatrix_def (F : SimplicialFormation V E d) (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F p e =
      Matrix.of fun i k ↦ p (F.verts e k.succ) i - p (F.verts e 0) i := by rfl

@[simp, grind =]
theorem shapeMatrix_apply (F : SimplicialFormation V E d) (p : V → EuclideanSpace ℝ (Fin d))
    (e : E) (i k : Fin d) :
    shapeMatrix F p e i k = p (F.verts e k.succ) i - p (F.verts e 0) i := by rfl

/-- Geometric reference simplex volume weight `w_e = |det(S_{e,ref})| / d!`. -/
def volumeWeight (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d)) (e : E) : ℝ :=
  |Matrix.det (shapeMatrix F q e)| / (Nat.factorial d : ℝ)

theorem volumeWeight_def (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d))
    (e : E) :
    volumeWeight F q e = |Matrix.det (shapeMatrix F q e)| / (Nat.factorial d : ℝ) := by rfl

/-- Discrete deformation gradient `F_e(p) = S_e(p) * S_{e,ref}⁻¹ ∈ ℝ^{d × d}`. -/
def deformationGrad (F : SimplicialFormation V E d) (q p : V → EuclideanSpace ℝ (Fin d))
    (e : E) : Matrix (Fin d) (Fin d) ℝ :=
  shapeMatrix F p e * (shapeMatrix F q e)⁻¹

theorem deformationGrad_def (F : SimplicialFormation V E d) (q p : V → EuclideanSpace ℝ (Fin d))
    (e : E) :
    deformationGrad F q p e = shapeMatrix F p e * (shapeMatrix F q e)⁻¹ := by rfl

@[simp]
theorem shapeMatrix_add (F : SimplicialFormation V E d)
    (p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F (p₁ + p₂) e = shapeMatrix F p₁ e + shapeMatrix F p₂ e := by
  ext i k; simp only [shapeMatrix_apply, Pi.add_apply, PiLp.add_apply, Matrix.add_apply]; ring

@[simp]
theorem shapeMatrix_smul (F : SimplicialFormation V E d) (c : ℝ)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F (c • p) e = c • shapeMatrix F p e := by
  ext i k; simp only [shapeMatrix_apply, Pi.smul_apply, PiLp.smul_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

@[simp]
theorem shapeMatrix_sub (F : SimplicialFormation V E d)
    (p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F (p₁ - p₂) e = shapeMatrix F p₁ e - shapeMatrix F p₂ e := by
  ext i k; simp only [shapeMatrix_apply, Pi.sub_apply, PiLp.sub_apply, Matrix.sub_apply]; ring

@[simp]
theorem shapeMatrix_translation (F : SimplicialFormation V E d)
    (p : V → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F (fun i ↦ p i + t) e = shapeMatrix F p e := by
  ext i k; simp [shapeMatrix_apply]

theorem shapeMatrix_left_mul (F : SimplicialFormation V E d) (A : Matrix (Fin d) (Fin d) ℝ)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    shapeMatrix F (fun i ↦ A.toEuclideanLin (p i)) e = A * shapeMatrix F p e := by
  ext i k
  simp only [shapeMatrix_apply, Matrix.mul_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec,
    dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem deformationGrad_add (F : SimplicialFormation V E d)
    (q p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q (p₁ + p₂) e = deformationGrad F q p₁ e + deformationGrad F q p₂ e := by
  simp only [deformationGrad_def, shapeMatrix_add, Matrix.add_mul]

@[simp]
theorem deformationGrad_smul (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q (c • p) e = c • deformationGrad F q p e := by
  simp only [deformationGrad_def, shapeMatrix_smul, Matrix.smul_mul]

@[simp]
theorem deformationGrad_sub (F : SimplicialFormation V E d)
    (q p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q (p₁ - p₂) e = deformationGrad F q p₁ e - deformationGrad F q p₂ e := by
  simp only [deformationGrad_def, shapeMatrix_sub, Matrix.sub_mul]

@[simp]
theorem deformationGrad_translation (F : SimplicialFormation V E d)
    (q p : V → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q (fun i ↦ p i + t) e = deformationGrad F q p e := by
  simp only [deformationGrad_def, shapeMatrix_translation]

theorem deformationGrad_left_mul (F : SimplicialFormation V E d)
    (A : Matrix (Fin d) (Fin d) ℝ) (q p : V → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q (fun i ↦ A.toEuclideanLin (p i) + t) e = A * deformationGrad F q p e := by
  rw [deformationGrad_def, shapeMatrix_translation, shapeMatrix_left_mul, Matrix.mul_assoc,
    ← deformationGrad_def]

theorem linearIndependent_cols_shapeMatrix {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    LinearIndependent ℝ (fun k : Fin d ↦ (shapeMatrix F q e).col k) := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
    (fun k : Fin (d + 1) ↦ q (F.verts e k)) 0).mp (hq e)
  let equivFun : Fin d → {k : Fin (d + 1) // k ≠ 0} :=
    fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
  have heqInj : Function.Injective equivFun :=
    fun _ _ h ↦ Fin.succ_inj.mp (congrArg Subtype.val h)
  have hli' : LinearIndependent ℝ
      (fun k : Fin d ↦ q (F.verts e k.succ) - q (F.verts e 0)) :=
    hli.comp equivFun heqInj
  let eBasis : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have heBasis (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      eBasis.toLinearMap x i = x.ofLp i := by rfl
  have hli'' := hli'.map' eBasis.toLinearMap (LinearMap.ker_eq_bot.mpr eBasis.injective)
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  refine Fintype.linearIndependent_iff.mp hli'' g ?_ k
  ext i
  have hi := congrFun hg i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Matrix.col_apply, shapeMatrix_apply, Pi.zero_apply, heBasis, PiLp.sub_apply] using hi

theorem det_shapeMatrix_ne_zero {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    (shapeMatrix F q e).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 := (Fintype.linearIndependent_iff.mp (linearIndependent_cols_shapeMatrix hq e)) v (by
    ext i
    have hi := congrFun hv i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using hi)
  exact hv_ne (funext h0)

theorem volumeWeight_pos {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    0 < volumeWeight F q e :=
  div_pos (abs_pos.mpr (det_shapeMatrix_ne_zero hq e)) (Nat.cast_pos.mpr (Nat.factorial_pos d))

theorem deformationGrad_mul_shapeMatrix {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    deformationGrad F q p e * shapeMatrix F q e = shapeMatrix F p e := by
  have hdet : IsUnit (shapeMatrix F q e).det :=
    isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  rw [deformationGrad_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

theorem deformationGrad_self {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q) (e : E) :
    deformationGrad F q q e = 1 := by
  have hdet : IsUnit (shapeMatrix F q e).det :=
    isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  rw [deformationGrad_def, Matrix.mul_nonsing_inv _ hdet]

theorem deformationGrad_toEuclideanLin_succ {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) (k : Fin d) :
    (deformationGrad F q p e).toEuclideanLin (q (F.verts e k.succ) - q (F.verts e 0)) =
      p (F.verts e k.succ) - p (F.verts e 0) := by
  ext i
  have h := congrFun (congrFun (deformationGrad_mul_shapeMatrix hq p e) i) k
  simpa only [Matrix.mul_apply, shapeMatrix_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec,
    dotProduct, PiLp.sub_apply] using h

theorem deformationGrad_toEuclideanLin_sub {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : E) {i j : V}
    (hi : i ∈ Set.range (F.verts e)) (hj : j ∈ Set.range (F.verts e)) :
    (deformationGrad F q p e).toEuclideanLin (q i - q j) = p i - p j := by
  obtain ⟨kᵢ, rfl⟩ := hi
  obtain ⟨kⱼ, rfl⟩ := hj
  have hbase (k : Fin (d + 1)) :
      (deformationGrad F q p e).toEuclideanLin (q (F.verts e k) - q (F.verts e 0)) =
        p (F.verts e k) - p (F.verts e 0) := by
    refine Fin.cases ?_ (fun m ↦ deformationGrad_toEuclideanLin_succ hq p e m) k
    simp only [sub_self, map_zero]
  have hsplit_q : q (F.verts e kᵢ) - q (F.verts e kⱼ) =
      (q (F.verts e kᵢ) - q (F.verts e 0)) - (q (F.verts e kⱼ) - q (F.verts e 0)) := by abel
  have hsplit_p : p (F.verts e kᵢ) - p (F.verts e kⱼ) =
      (p (F.verts e kᵢ) - p (F.verts e 0)) - (p (F.verts e kⱼ) - p (F.verts e 0)) := by abel
  rw [hsplit_q, map_sub, hbase kᵢ, hbase kⱼ, ← hsplit_p]

theorem deformationGrad_affine {F : SimplicialFormation V E d}
    {q : V → EuclideanSpace ℝ (Fin d)} (hq : NonDegenerateReference F q)
    {p : V → EuclideanSpace ℝ (Fin d)} {e : E} {A : Matrix (Fin d) (Fin d) ℝ}
    {t : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i ∈ Set.range (F.verts e), p i = A.toEuclideanLin (q i) + t) :
    deformationGrad F q p e = A := by
  have hdet : IsUnit (shapeMatrix F q e).det :=
    isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  have hS : shapeMatrix F p e = A * shapeMatrix F q e := by
    ext i k
    have hk1 := hp (F.verts e k.succ) ⟨k.succ, rfl⟩
    have hk0 := hp (F.verts e 0) ⟨0, rfl⟩
    simp only [shapeMatrix_apply, Matrix.mul_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec,
      dotProduct, hk1, hk0, PiLp.add_apply, add_sub_add_right_eq_sub]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [deformationGrad_def, hS, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Linear map sending a configuration `p` to the deformation gradient of element `e`. -/
def deformationGradLinearMap (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    Config V d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun p := deformationGrad F q p.ofLp e
  map_add' p₁ p₂ := deformationGrad_add F q p₁.ofLp p₂.ofLp e
  map_smul' c p := deformationGrad_smul F q c p.ofLp e

theorem deformationGradLinearMap_def (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    ⇑(deformationGradLinearMap F q e) =
      fun p : Config V d ↦ deformationGrad F q p.ofLp e := by rfl

@[simp, grind =]
theorem deformationGradLinearMap_apply (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (p : Config V d) :
    deformationGradLinearMap F q e p = deformationGrad F q p.ofLp e := by rfl

/-- Continuous linear map sending `p : Config V d` to `deformationGrad F q p.ofLp e`. -/
def deformationGradCLM (F : SimplicialFormation V E d) [Fintype V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    Config V d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (deformationGradLinearMap F q e).toContinuousLinearMap

theorem deformationGradCLM_def (F : SimplicialFormation V E d) [Fintype V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) :
    ⇑(deformationGradCLM F q e) = fun p : Config V d ↦ deformationGrad F q p.ofLp e := by rfl

@[simp, grind =]
theorem deformationGradCLM_apply (F : SimplicialFormation V E d) [Fintype V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (p : Config V d) :
    deformationGradCLM F q e p = deformationGrad F q p.ofLp e := by rfl

end DeformationGradient

/-! ### 3. Target Manifolds `ℳ_T`, `ℳ_TR`, `ℳ_TS`, `ℳ_TRS` -/

section TargetManifolds

variable {V : Type*} {d : ℕ}

/-- Translation-invariant target manifold `ℳ_T = {p | ∃ t, ∀ i, p_i = q_i + t}`. -/
def manifoldT (q : V → EuclideanSpace ℝ (Fin d)) : Set (Config V d) :=
  {p | ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = q i + t}

theorem manifoldT_def (q : V → EuclideanSpace ℝ (Fin d)) :
    manifoldT q = {p : Config V d | ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = q i + t} := by
  rfl

@[simp, grind =]
theorem mem_manifoldT_iff {q : V → EuclideanSpace ℝ (Fin d)} {p : Config V d} :
    p ∈ manifoldT q ↔ ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = q i + t := by
  exact Iff.rfl

/-- Rotation-invariant target manifold `ℳ_TR = {p | ∃ R ∈ SO(d), ∃ t, ∀ i, p_i = R q_i + t}`. -/
def manifoldTR (q : V → EuclideanSpace ℝ (Fin d)) : Set (Config V d) :=
  {p | ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ, ∃ t : EuclideanSpace ℝ (Fin d),
    ∀ i, p.ofLp i = R.toEuclideanLin (q i) + t}

theorem manifoldTR_def (q : V → EuclideanSpace ℝ (Fin d)) :
    manifoldTR q = {p : Config V d | ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ,
      ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = R.toEuclideanLin (q i) + t} := by
  rfl

@[simp, grind =]
theorem mem_manifoldTR_iff {q : V → EuclideanSpace ℝ (Fin d)} {p : Config V d} :
    p ∈ manifoldTR q ↔ ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ,
      ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = R.toEuclideanLin (q i) + t := by
  exact Iff.rfl

/-- Scaling-invariant target manifold `ℳ_TS = {p | ∃ s ∈ ℝ, ∃ t, ∀ i, p_i = s q_i + t}`. -/
def manifoldTS (q : V → EuclideanSpace ℝ (Fin d)) : Set (Config V d) :=
  {p | ∃ s : ℝ, ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = s • q i + t}

theorem manifoldTS_def (q : V → EuclideanSpace ℝ (Fin d)) :
    manifoldTS q =
      {p : Config V d | ∃ s : ℝ, ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = s • q i + t} := by
  rfl

@[simp, grind =]
theorem mem_manifoldTS_iff {q : V → EuclideanSpace ℝ (Fin d)} {p : Config V d} :
    p ∈ manifoldTS q ↔
      ∃ s : ℝ, ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = s • q i + t := by
  exact Iff.rfl

/-- Similarity-invariant target manifold
`ℳ_TRS = {p | ∃ s > 0, ∃ R ∈ SO(d), ∃ t, ∀ i, p_i = s R q_i + t}`. -/
def manifoldTRS (q : V → EuclideanSpace ℝ (Fin d)) : Set (Config V d) :=
  {p | ∃ s : ℝ, 0 < s ∧ ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ,
    ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = (s • R).toEuclideanLin (q i) + t}

theorem manifoldTRS_def (q : V → EuclideanSpace ℝ (Fin d)) :
    manifoldTRS q = {p : Config V d | ∃ s : ℝ, 0 < s ∧
      ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ, ∃ t : EuclideanSpace ℝ (Fin d),
        ∀ i, p.ofLp i = (s • R).toEuclideanLin (q i) + t} := by
  rfl

@[simp, grind =]
theorem mem_manifoldTRS_iff {q : V → EuclideanSpace ℝ (Fin d)} {p : Config V d} :
    p ∈ manifoldTRS q ↔ ∃ s : ℝ, 0 < s ∧ ∃ R ∈ specialOrthogonalGroup (Fin d) ℝ,
      ∃ t : EuclideanSpace ℝ (Fin d), ∀ i, p.ofLp i = (s • R).toEuclideanLin (q i) + t := by
  exact Iff.rfl

theorem toLp_mem_manifoldT_self (q : V → EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 q ∈ manifoldT q :=
  ⟨0, fun i ↦ by simp⟩

theorem toLp_mem_manifoldTR_self (q : V → EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 q ∈ manifoldTR q :=
  ⟨1, OneMemClass.one_mem _, 0, fun i ↦ by simp [Matrix.toLpLin_one]⟩

theorem toLp_mem_manifoldTS_self (q : V → EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 q ∈ manifoldTS q :=
  ⟨1, 0, fun i ↦ by simp⟩

theorem toLp_mem_manifoldTRS_self (q : V → EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 q ∈ manifoldTRS q :=
  ⟨1, zero_lt_one, 1, OneMemClass.one_mem _, 0, fun i ↦ by simp [Matrix.toLpLin_one]⟩

end TargetManifolds

/-! ### 4. Projections and Distortion Energy Densities -/

section ProjectionsAndEnergies

variable {d : ℕ}

/-- Projection operator onto `{I}` for translation-invariant distortion energy. -/
def projT (_F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := 1

theorem projT_def (F : Matrix (Fin d) (Fin d) ℝ) : projT F = 1 := by rfl

/-- Translation-invariant distortion energy density `Ψ_T(F) = ‖F - I‖_F^2`. -/
def psiT (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖F - 1‖ ^ 2

theorem psiT_def (F : Matrix (Fin d) (Fin d) ℝ) : psiT F = ‖F - 1‖ ^ 2 := by rfl

theorem psiT_nonneg (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ psiT F := sq_nonneg _

@[simp]
theorem psiT_one : psiT (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [psiT_def]

theorem psiT_eq_zero_iff {F : Matrix (Fin d) (Fin d) ℝ} : psiT F = 0 ↔ F = 1 := by
  rw [psiT_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

theorem isLeast_psiT (F : Matrix (Fin d) (Fin d) ℝ) :
    IsLeast ((fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - X‖ ^ 2) '' {1}) (psiT F) := by
  simp [psiT_def]

/-- Average isotropic scale factor `s_TS(F) = tr(F) / d` for scaling-invariant energy. -/
def scaleTS (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := F.trace / (d : ℝ)

theorem scaleTS_def (F : Matrix (Fin d) (Fin d) ℝ) : scaleTS F = F.trace / (d : ℝ) := by rfl

/-- Projection operator `Proj_TS(F) = (tr(F) / d) I` onto `{s I | s ∈ ℝ}`. -/
def projTS (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := scaleTS F • 1

theorem projTS_def (F : Matrix (Fin d) (Fin d) ℝ) : projTS F = scaleTS F • 1 := by rfl

/-- Scaling-invariant distortion energy density `Ψ_TS(F) = ‖F - (tr(F) / d) I‖_F^2`. -/
def psiTS (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖F - projTS F‖ ^ 2

theorem psiTS_def (F : Matrix (Fin d) (Fin d) ℝ) : psiTS F = ‖F - projTS F‖ ^ 2 := by rfl

theorem psiTS_nonneg (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ psiTS F := sq_nonneg _

theorem psiTS_eq_frobenius_deviatoric (F : Matrix (Fin d) (Fin d) ℝ) :
    psiTS F = ‖Elasticity.deviatoric F‖ ^ 2 := by
  rw [psiTS_def, projTS_def, scaleTS_def, Elasticity.deviatoric_def, smul_smul, Fintype.card_fin]
  congr 2
  rw [div_eq_inv_mul, mul_comm]

theorem psiTS_eq_zero_iff (F : Matrix (Fin d) (Fin d) ℝ) :
    psiTS F = 0 ↔ ∃ s : ℝ, F = s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [psiTS_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ⟨scaleTS F, by simpa [projTS_def] using h⟩, ?_⟩
  rintro ⟨s, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · rw [projTS_def, scaleTS_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [mul_div_cancel_right₀ s hd_ne]

theorem isLeast_psiTS [NeZero d] (F : Matrix (Fin d) (Fin d) ℝ) :
    IsLeast
      ((fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - X‖ ^ 2) ''
        {X | ∃ s : ℝ, X = s • (1 : Matrix (Fin d) (Fin d) ℝ)})
      (psiTS F) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨⟨projTS F, ⟨scaleTS F, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨X, ⟨s, rfl⟩, rfl⟩
  have hdiff : F - s • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Elasticity.deviatoric F + (scaleTS F - s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Elasticity.deviatoric_def, Fintype.card_fin, scaleTS_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
    ring
  have horth :
      ⟪Elasticity.deviatoric F, (scaleTS F - s) • (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      Elasticity.frobenius_inner_one_deviatoric, mul_zero]
  dsimp only
  rw [psiTS_eq_frobenius_deviatoric, hdiff, norm_add_sq_real, horth]
  linarith [sq_nonneg ‖(scaleTS F - s) • (1 : Matrix (Fin d) (Fin d) ℝ)‖]

/-- Kabsch--Umeyama special orthogonal Procrustes projection `Proj_TR(F) ∈ SO(d)` maximizing
`R ↦ tr(R * Fᵀ)` (equivalently minimizing `‖F - R‖_F^2`) over `SO(d)`. -/
def projTR (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Classical.choose (Matrix.exists_specialOrthogonal_maximizer_trace_mul_transpose F)).1

theorem projTR_def (F : Matrix (Fin d) (Fin d) ℝ) :
    projTR F =
      (Classical.choose (Matrix.exists_specialOrthogonal_maximizer_trace_mul_transpose F)).1 := by
  rfl

theorem projTR_mem_specialOrthogonalGroup (F : Matrix (Fin d) (Fin d) ℝ) :
    projTR F ∈ specialOrthogonalGroup (Fin d) ℝ := by
  exact (Classical.choose (Matrix.exists_specialOrthogonal_maximizer_trace_mul_transpose F)).2

theorem projTR_mem_orthogonalGroup (F : Matrix (Fin d) (Fin d) ℝ) :
    projTR F ∈ orthogonalGroup (Fin d) ℝ :=
  (mem_specialOrthogonalGroup_iff.mp (projTR_mem_specialOrthogonalGroup F)).1

theorem trace_mul_transpose_le_projTR (F : Matrix (Fin d) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin d) ℝ) :
    (R * Fᵀ).trace ≤ (projTR F * Fᵀ).trace := by
  exact Classical.choose_spec (Matrix.exists_specialOrthogonal_maximizer_trace_mul_transpose F)
    ⟨R, hR⟩

theorem trace_transpose_mul_le_projTR (F : Matrix (Fin d) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin d) ℝ) :
    (Rᵀ * F).trace ≤ ((projTR F)ᵀ * F).trace := by
  have h := trace_mul_transpose_le_projTR F hR
  have ht (A : Matrix (Fin d) (Fin d) ℝ) : (Aᵀ * F).trace = (A * Fᵀ).trace := by
    rw [← Matrix.trace_transpose (Aᵀ * F), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  rw [ht R, ht (projTR F)]
  exact h

/-- Rotation-invariant distortion energy density `Ψ_TR(F) = ‖F - Proj_TR(F)‖_F^2`. -/
def psiTR (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖F - projTR F‖ ^ 2

theorem psiTR_def (F : Matrix (Fin d) (Fin d) ℝ) : psiTR F = ‖F - projTR F‖ ^ 2 := by rfl

theorem psiTR_nonneg (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ psiTR F := sq_nonneg _

theorem frobenius_sub_smul_sq_of_mem_orthogonalGroup {F Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (s : ℝ) :
    ‖F - s • Q‖ ^ 2 = ‖F‖ ^ 2 - 2 * s * (Qᵀ * F).trace + s ^ 2 * (d : ℝ) := by
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hQ_sq : ‖Q‖ ^ 2 = (d : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hQtQ, Matrix.trace_one, Fintype.card_fin]
  have hinner : ⟪F, Q⟫_ℝ = (Qᵀ * F).trace := by
    rw [real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hQ_sq,
    real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm, hinner]
  ring

theorem psiTR_eq_trace_formula (F : Matrix (Fin d) (Fin d) ℝ) :
    psiTR F = ‖F‖ ^ 2 + (d : ℝ) - 2 * ((projTR F)ᵀ * F).trace := by
  rw [psiTR_def, ← one_smul ℝ (projTR F),
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup F) 1]
  simp only [one_smul]
  ring

theorem isLeast_psiTR (F : Matrix (Fin d) (Fin d) ℝ) :
    IsLeast
      ((fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - X‖ ^ 2) ''
        (specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)))
      (psiTR F) := by
  refine ⟨⟨projTR F, projTR_mem_specialOrthogonalGroup F, rfl⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  have hR_orth : R ∈ orthogonalGroup (Fin d) ℝ := (mem_specialOrthogonalGroup_iff.mp hR).1
  have hexp : ‖F - R‖ ^ 2 = ‖F‖ ^ 2 + (d : ℝ) - 2 * (Rᵀ * F).trace := by
    have h0 := frobenius_sub_smul_sq_of_mem_orthogonalGroup (F := F) hR_orth 1
    simp only [one_smul, one_pow, mul_one, one_mul] at h0
    linarith
  dsimp only
  rw [psiTR_eq_trace_formula, hexp]
  linarith [trace_transpose_mul_le_projTR F hR]

theorem psiTR_eq_zero_iff {F : Matrix (Fin d) (Fin d) ℝ} :
    psiTR F = 0 ↔ F ∈ specialOrthogonalGroup (Fin d) ℝ := by
  constructor
  · intro h
    rw [psiTR_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    rw [h]
    exact projTR_mem_specialOrthogonalGroup F
  · intro hF
    have hle := (isLeast_psiTR F).2 ⟨F, hF, rfl⟩
    dsimp only at hle
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    exact le_antisymm hle (psiTR_nonneg F)

/-- Optimal positive similarity scale factor `s_TRS(F) = tr(Proj_TR(F)ᵀ F) / d`. -/
def scaleTRS (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ((projTR F)ᵀ * F).trace / (d : ℝ)

theorem scaleTRS_def (F : Matrix (Fin d) (Fin d) ℝ) :
    scaleTRS F = ((projTR F)ᵀ * F).trace / (d : ℝ) := by rfl

/-- Projection `Proj_TRS(F) = s_TRS(F) * Proj_TR(F)` onto scaled special orthogonal matrices. -/
def projTRS (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := scaleTRS F • projTR F

theorem projTRS_def (F : Matrix (Fin d) (Fin d) ℝ) :
    projTRS F = scaleTRS F • projTR F := by rfl

/-- Similarity-invariant distortion energy density `Ψ_TRS(F) = ‖F - s_TRS(F) Proj_TR(F)‖_F^2`. -/
def psiTRS (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖F - projTRS F‖ ^ 2

theorem psiTRS_def (F : Matrix (Fin d) (Fin d) ℝ) : psiTRS F = ‖F - projTRS F‖ ^ 2 := by rfl

theorem psiTRS_nonneg (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ psiTRS F := sq_nonneg _

theorem psiTRS_eq_trace_formula [NeZero d] (F : Matrix (Fin d) (Fin d) ℝ) :
    psiTRS F = ‖F‖ ^ 2 - ((projTR F)ᵀ * F).trace ^ 2 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [psiTRS_def, projTRS_def,
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup F) (scaleTRS F),
    scaleTRS_def]
  field_simp [hd_ne]
  ring

theorem trace_projTR_transpose_mul_nonneg (hd : 2 ≤ d) (F : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ((projTR F)ᵀ * F).trace := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD F
  have h1 : (Matrix.kabschRotation D.U D.V * Fᵀ).trace ≤ (projTR F * Fᵀ).trace :=
    trace_mul_transpose_le_projTR F
      (Matrix.kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1)
  have htr : ((projTR F)ᵀ * F).trace = (projTR F * Fᵀ).trace := by
    rw [← Matrix.trace_transpose ((projTR F)ᵀ * F), Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [htr]
  refine le_trans ?_ h1
  rw [Matrix.trace_kabschRotation_mul_transpose_eq hD]
  have hd_pos : 0 < d := by omega
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩
  let prev : Fin d := ⟨d - 2, by omega⟩
  have hne : prev ≠ last := Fin.ne_of_lt (by simp [prev, last]; omega)
  have hs_nonneg : ∀ i : Fin d, 0 ≤ D.s (Fin.cast (min_self d).symm i) := fun _ ↦ hD.2.2.1 _
  have hs_anti : D.s (Fin.cast (min_self d).symm last) ≤
      D.s (Fin.cast (min_self d).symm prev) :=
    hD.2.2.2.1 (show Fin.cast (min_self d).symm prev ≤ Fin.cast (min_self d).symm last from by
      change d - 2 ≤ d - 1; omega)
  have hpair : 0 ≤ (if (prev : ℕ) + 1 = d then Matrix.kabschSign D.U D.V else 1) *
        D.s (Fin.cast (min_self d).symm prev) +
      (if (last : ℕ) + 1 = d then Matrix.kabschSign D.U D.V else 1) *
        D.s (Fin.cast (min_self d).symm last) := by
    have hp1 : (prev : ℕ) + 1 ≠ d := by simp [prev]; omega
    have hl1 : (last : ℕ) + 1 = d := by simp [last]; omega
    simp only [hp1, ↓reduceIte, one_mul, hl1]
    rcases Matrix.kabschSign_eq_one_or_neg_one D.U D.V with hs | hs <;> rw [hs]
    · linarith [hs_nonneg prev, hs_nonneg last]
    · linarith
  have hrest : ∀ i ∈ (Finset.univ.erase last).erase prev,
      0 ≤ (if (i : ℕ) + 1 = d then Matrix.kabschSign D.U D.V else 1) *
        D.s (Fin.cast (min_self d).symm i) := by
    intro i hi
    have hnl : i ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hnd : (i : ℕ) + 1 ≠ d := fun heq ↦ hnl (Fin.ext (by simp [last]; omega))
    simp only [hnd, ↓reduceIte, one_mul]
    exact hs_nonneg i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ prev⟩)]
  have := Finset.sum_nonneg hrest
  linarith

theorem scaleTRS_nonneg (hd : 2 ≤ d) (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ scaleTRS F :=
  div_nonneg (trace_projTR_transpose_mul_nonneg hd F) (Nat.cast_nonneg d)

/-- Target similarity cone `𝒬_TRS = {s * Q | s > 0, Q ∈ SO(d)}`. -/
def similarityCone (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {X | ∃ s : ℝ, 0 < s ∧ ∃ Q ∈ specialOrthogonalGroup (Fin d) ℝ, X = s • Q}

theorem similarityCone_def (d : ℕ) :
    similarityCone d =
      {X | ∃ s : ℝ, 0 < s ∧ ∃ Q ∈ specialOrthogonalGroup (Fin d) ℝ, X = s • Q} := by rfl

@[simp, grind =]
theorem mem_similarityCone_iff {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ similarityCone d ↔
      ∃ s : ℝ, 0 < s ∧ ∃ Q ∈ specialOrthogonalGroup (Fin d) ℝ, X = s • Q := by exact Iff.rfl

theorem psiTRS_eq_sInf_similarity (hd : 2 ≤ d) (F : Matrix (Fin d) (Fin d) ℝ) :
    psiTRS F = sInf ((fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - X‖ ^ 2) '' similarityCone d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have : NeZero d := ⟨by omega⟩
  set trMax := ((projTR F)ᵀ * F).trace
  have htrMax_nn : 0 ≤ trMax := trace_projTR_transpose_mul_nonneg hd F
  have hne : ((fun X ↦ ‖F - X‖ ^ 2) '' similarityCone d).Nonempty :=
    ⟨‖F - (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2,
      ⟨1, ⟨1, zero_lt_one, 1, OneMemClass.one_mem _, by simp⟩, rfl⟩⟩
  have hlb : psiTRS F ∈ lowerBounds ((fun X ↦ ‖F - X‖ ^ 2) '' similarityCone d) := by
    rintro _ ⟨X, ⟨s, hs, Q, hQ, rfl⟩, rfl⟩
    have hQ_orth : Q ∈ orthogonalGroup (Fin d) ℝ := (mem_specialOrthogonalGroup_iff.mp hQ).1
    dsimp only
    rw [frobenius_sub_smul_sq_of_mem_orthogonalGroup hQ_orth s, psiTRS_eq_trace_formula]
    have htr : (Qᵀ * F).trace ≤ trMax := trace_transpose_mul_le_projTR F hQ
    have hlin : -2 * s * trMax ≤ -2 * s * (Qᵀ * F).trace := by
      have : 2 * s * (Qᵀ * F).trace ≤ 2 * s * trMax :=
        mul_le_mul_of_nonneg_left htr (by positivity)
      linarith
    have hsq : 0 ≤ (d : ℝ) * (s - trMax / (d : ℝ)) ^ 2 := by positivity
    have hid : ‖F‖ ^ 2 - trMax ^ 2 / (d : ℝ) + (d : ℝ) * (s - trMax / (d : ℝ)) ^ 2 =
        ‖F‖ ^ 2 - 2 * s * trMax + s ^ 2 * (d : ℝ) := by
      field_simp [hd_ne]; ring
    linarith
  refine le_antisymm (le_csInf hne hlb) ?_
  rcases eq_or_lt_of_le htrMax_nn with h0 | hpos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 * (d : ℝ) < ε := by
      refine ⟨Real.sqrt (ε / (2 * (d : ℝ))),
        Real.sqrt_pos.mpr (div_pos hε (by positivity)), ?_⟩
      rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
      field_simp [hd_ne]; linarith
    have hmem : ‖F - δ • projTR F‖ ^ 2 ∈ (fun X ↦ ‖F - X‖ ^ 2) '' similarityCone d :=
      ⟨δ • projTR F, ⟨δ, hδ_pos, projTR F, projTR_mem_specialOrthogonalGroup F, rfl⟩, rfl⟩
    have hle := csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact sq_nonneg _⟩ hmem
    have hexp : ‖F - δ • projTR F‖ ^ 2 = ‖F‖ ^ 2 + δ ^ 2 * (d : ℝ) := by
      rw [frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup F) δ]
      change ‖F‖ ^ 2 - 2 * δ * trMax + δ ^ 2 * (d : ℝ) = _
      rw [← h0]; ring
    rw [psiTRS_eq_trace_formula]
    change _ ≤ ‖F‖ ^ 2 - trMax ^ 2 / (d : ℝ) + ε
    rw [← h0, zero_pow two_ne_zero, zero_div, sub_zero]
    linarith
  · have hs_pos : 0 < scaleTRS F := div_pos hpos hd_pos
    have hmem : psiTRS F ∈ (fun X ↦ ‖F - X‖ ^ 2) '' similarityCone d :=
      ⟨projTRS F, ⟨scaleTRS F, hs_pos, projTR F, projTR_mem_specialOrthogonalGroup F, rfl⟩, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact sq_nonneg _⟩ hmem

/-- Dirichlet energy density `Ψ_DE(F) = ‖F‖_F^2`. -/
def psiDE (F : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖F‖ ^ 2

theorem psiDE_def (F : Matrix (Fin d) (Fin d) ℝ) : psiDE F = ‖F‖ ^ 2 := by rfl

theorem psiDE_nonneg (F : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ psiDE F := sq_nonneg _

/-- Total weighted distortion energy `V(p) = ∑_{e ∈ ℰ} w_e * Ψ(F_e(p))`. -/
def totalEnergy {V E : Type*} [Fintype E] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (p : Config V d) : ℝ :=
  ∑ e : E, w e * Ψ (deformationGrad F q p.ofLp e)

theorem totalEnergy_def {V E : Type*} [Fintype E] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (p : Config V d) :
    totalEnergy F q w Ψ p = ∑ e : E, w e * Ψ (deformationGrad F q p.ofLp e) := by rfl

theorem totalEnergy_nonneg {V E : Type*} [Fintype E] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {Ψ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hΨ : ∀ M, 0 ≤ Ψ M) (p : Config V d) :
    0 ≤ totalEnergy F q w Ψ p :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (hΨ _)

theorem totalEnergy_eq_zero_iff_forall {V E : Type*} [Fintype E] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    {Ψ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hΨ : ∀ M, 0 ≤ Ψ M) (p : Config V d) :
    totalEnergy F q w Ψ p = 0 ↔ ∀ e : E, Ψ (deformationGrad F q p.ofLp e) = 0 := by
  rw [totalEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (hw e).le (hΨ _)]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ by rw [h e, mul_zero]⟩
  exact (mul_eq_zero.mp (h e (Finset.mem_univ e))).resolve_left (hw e).ne'

end ProjectionsAndEnergies

/-! ### 5. Stress Tensors and Distributed Control Law -/

section ControlLaw

variable {V E : Type*} {d : ℕ}

/-- First Piola--Kirchhoff stress tensor `P_T(F) = 2 (F - I)`. -/
def stressT (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (F - projT F)

theorem stressT_def (F : Matrix (Fin d) (Fin d) ℝ) : stressT F = (2 : ℝ) • (F - projT F) := by
  rfl

/-- First Piola--Kirchhoff stress tensor `P_TR(F) = 2 (F - Proj_TR(F))`. -/
def stressTR (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (F - projTR F)

theorem stressTR_def (F : Matrix (Fin d) (Fin d) ℝ) :
    stressTR F = (2 : ℝ) • (F - projTR F) := by rfl

/-- First Piola--Kirchhoff stress tensor `P_TS(F) = 2 (F - Proj_TS(F))`. -/
def stressTS (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (F - projTS F)

theorem stressTS_def (F : Matrix (Fin d) (Fin d) ℝ) :
    stressTS F = (2 : ℝ) • (F - projTS F) := by rfl

/-- First Piola--Kirchhoff stress tensor `P_TRS(F) = 2 (F - Proj_TRS(F))`. -/
def stressTRS (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (F - projTRS F)

theorem stressTRS_def (F : Matrix (Fin d) (Fin d) ℝ) :
    stressTRS F = (2 : ℝ) • (F - projTRS F) := by rfl

/-- First Piola--Kirchhoff stress tensor `P_DE(F) = 2 F`. -/
def stressDE (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • F

theorem stressDE_def (F : Matrix (Fin d) (Fin d) ℝ) : stressDE F = (2 : ℝ) • F := by rfl

/-- Elementwise Riesz gradient contribution `∇_p ⟪P, F_e(p)⟫` for a stress tensor `P`,
returning the vector with component `(P S_{e,ref}⁻¹ᵀ)_{:, k}` at `e_k` (`k = 1, ..., d`) and
`- (P S_{e,ref}⁻¹ᵀ) 1_d` at `e_0`. -/
def elemForce (F : SimplicialFormation V E d) [DecidableEq V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (P : Matrix (Fin d) (Fin d) ℝ) : Config V d :=
  let M := P * (shapeMatrix F q e)⁻¹ᵀ
  WithLp.toLp 2 fun i : V ↦
    WithLp.toLp 2 fun r : Fin d ↦
      (∑ k : Fin d, if F.verts e k.succ = i then M r k else 0) -
        (if F.verts e 0 = i then ∑ k : Fin d, M r k else 0)

theorem elemForce_def (F : SimplicialFormation V E d) [DecidableEq V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (P : Matrix (Fin d) (Fin d) ℝ) :
    elemForce F q e P =
      let M := P * (shapeMatrix F q e)⁻¹ᵀ
      WithLp.toLp 2 fun i : V ↦
        WithLp.toLp 2 fun r : Fin d ↦
          (∑ k : Fin d, if F.verts e k.succ = i then M r k else 0) -
            (if F.verts e 0 = i then ∑ k : Fin d, M r k else 0) := by rfl

@[simp]
theorem elemForce_apply (F : SimplicialFormation V E d) [DecidableEq V]
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (P : Matrix (Fin d) (Fin d) ℝ) (i : V) (r : Fin d) :
    (elemForce F q e P).ofLp i r =
      (∑ k : Fin d, if F.verts e k.succ = i then (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) -
        (if F.verts e 0 = i then ∑ k : Fin d, (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) := by rfl

theorem inner_elemForce_eq [Fintype V] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (e : E) (P : Matrix (Fin d) (Fin d) ℝ) (u : Config V d) :
    ⟪elemForce F q e P, u⟫_ℝ = ⟪P, deformationGrad F q u.ofLp e⟫_ℝ := by
  let M := P * (shapeMatrix F q e)⁻¹ᵀ
  have hlhs : ⟪elemForce F q e P, u⟫_ℝ =
      ∑ k : Fin d, ∑ r : Fin d,
        M r k * ((u.ofLp (F.verts e k.succ)).ofLp r - (u.ofLp (F.verts e 0)).ofLp r) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, elemForce_apply, mul_sub,
      Finset.sum_sub_distrib]
    have h1 : (∑ i : V, ∑ r : Fin d, (u.ofLp i).ofLp r *
        (∑ k : Fin d, if F.verts e k.succ = i then M r k else 0)) =
        ∑ k : Fin d, ∑ r : Fin d, M r k * (u.ofLp (F.verts e k.succ)).ofLp r := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      calc ∑ r : Fin d, ∑ i : V, ∑ k : Fin d,
              (if F.verts e k.succ = i then (u.ofLp i).ofLp r * M r k else 0)
          = ∑ r : Fin d, ∑ k : Fin d, ∑ i : V,
              (if F.verts e k.succ = i then (u.ofLp i).ofLp r * M r k else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin d, ∑ k : Fin d, (u.ofLp (F.verts e k.succ)).ofLp r * M r k := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ k : Fin d, ∑ r : Fin d, M r k * (u.ofLp (F.verts e k.succ)).ofLp r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ i : V, ∑ r : Fin d, (u.ofLp i).ofLp r *
        (if F.verts e 0 = i then ∑ k : Fin d, M r k else 0)) =
        ∑ k : Fin d, ∑ r : Fin d, M r k * (u.ofLp (F.verts e 0)).ofLp r := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_comm]
      calc ∑ r : Fin d, ∑ i : V,
              (if F.verts e 0 = i then (u.ofLp i).ofLp r * ∑ k : Fin d, M r k else 0)
          = ∑ r : Fin d, (u.ofLp (F.verts e 0)).ofLp r * ∑ k : Fin d, M r k := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ r : Fin d, ∑ k : Fin d, (u.ofLp (F.verts e 0)).ofLp r * M r k := by
              simp_rw [Finset.mul_sum]
        _ = ∑ k : Fin d, ∑ r : Fin d, M r k * (u.ofLp (F.verts e 0)).ofLp r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]
  have hrhs : ⟪P, deformationGrad F q u.ofLp e⟫_ℝ =
      ⟪M, shapeMatrix F u.ofLp e⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      deformationGrad_def]
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [hlhs, hrhs, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [shapeMatrix_apply]

/-- Distributed element-based control law `u(p) = - ∑_e w_e (∇_p ⟪P(F_e(p)), F_e(p)⟫)`
corresponding to stress field `P_fn`. -/
def controlField [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (P_fn : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (p : Config V d) : Config V d :=
  -∑ e : E, w e • elemForce F q e (P_fn (deformationGrad F q p.ofLp e))

theorem controlField_def [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (P_fn : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (p : Config V d) :
    controlField F q w P_fn p =
      -∑ e : E, w e • elemForce F q e (P_fn (deformationGrad F q p.ofLp e)) := by rfl

end ControlLaw

end Papers.arxiv_2604_04027

end
