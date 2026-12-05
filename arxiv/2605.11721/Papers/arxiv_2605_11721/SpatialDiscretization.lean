module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2605_11721.PolygonalFEM

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spatial Discretization, Variational-to-Matrix Equivalence, and Fully Discrete SAV Dissipation

Parametric finite-element nodal expansions, Galerkin matrix assembly, full-space and subspace
fully discrete dual-SAV algebraic step predicates, exact discrete energy-balance identities,
modified-energy dissipation, multi-step monotonicity, and concrete planar polygon benchmarks
(`arXiv:2605.11721v1`, Sections 6.1, 6.2, 6.3, 6.4, and 7.1).

## Main declarations
* `nodalExpansion`, `galerkinMatrix`, `galerkinLoadVec`, `normal_variational_iff_matrix_eq`,
  `tangent_variational_iff_matrix_eq`, `normal_variational_forall_iff_matrix_eq`,
  `tangent_variational_forall_iff_matrix_eq`.
* `existsUnique_mem_subspace_dotProduct_mulVec_eq`, `existsUnique_hMinusOne_subspace_response`,
  `IsFullyDiscreteDualSAVStep`, `IsFullyDiscreteSubspaceStep`,
  `isFullyDiscreteDualSAVStep_iff_subspace_top`.
* `fully_discrete_geom_energy_balance`, `fully_discrete_mesh_energy_balance`,
  `fully_discrete_modified_energy_dissipation`,
  `fully_discrete_subspace_modified_energy_dissipation`,
  `fully_discrete_hMinusOne_hybrid_dissipation`, `fully_discrete_multistep_energy_mono`,
  `meshQualityRatio_unitSquarePolygon`, `hasNondegenerateEdges_planarRectangleOneTwo`,
  `lumpedMassVec_planarRectangleOneTwo`, `one_lt_meshQualityRatio_planarRectangleOneTwo`,
  `isRegularPolygonCurve_planarRectangleOneTwo`, `exists_nondegenerate_step_planarRectangleOneTwo`.

## Source correspondence
* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Sections 6.1--6.2 (`\label{eq:fully_discrete_normal_variational}`, lines 1498--1835):
    `nodalExpansion`, `galerkinMatrix`,
    `galerkinLoadVec`, `normal_variational_iff_matrix_eq`, `tangent_variational_iff_matrix_eq`.
  - Section 6.3 (`\label{eq:fully_discrete_system}`, lines 1840--1925):
    `IsFullyDiscreteDualSAVStep`, `IsFullyDiscreteSubspaceStep`,
    `isFullyDiscreteDualSAVStep_iff_subspace_top`.
  - Section 6.4 (`\label{thm:fully_discrete_modified_energy_dissipation}`, lines 1929--2197):
    `fully_discrete_geom_energy_balance`, `fully_discrete_mesh_energy_balance`,
    `fully_discrete_modified_energy_dissipation`,
    `fully_discrete_subspace_modified_energy_dissipation`,
    `fully_discrete_hMinusOne_hybrid_dissipation`.
## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_11721

open Matrix
open scoped Real InnerProductSpace EuclideanGeometry

/-! ### 1. Finite-Element Nodal Basis Variational-to-Matrix Equivalence -/

section NodalExpansion

variable {Vh : Type*} [AddCommMonoid Vh] [Module ℝ Vh] {N : ℕ}

/-- Nodal basis expansion $u_h = \sum_{j=1}^N U_j\,\chi_j \in V_h$ associated with coefficient
vector $U \in \mathbb{R}^N$. -/
def nodalExpansion (χ : Fin N → Vh) (U : Fin N → ℝ) : Vh := ∑ j : Fin N, U j • χ j
theorem nodalExpansion_def (χ : Fin N → Vh) (U : Fin N → ℝ) :
    nodalExpansion χ U = ∑ j : Fin N, U j • χ j := by rfl
@[simp] theorem nodalExpansion_zero (χ : Fin N → Vh) : nodalExpansion χ 0 = 0 := by
  rw [nodalExpansion_def]; exact Finset.sum_eq_zero fun _ _ ↦ zero_smul ℝ _
/-- Additivity of `nodalExpansion` in the nodal coefficient vector. -/
theorem nodalExpansion_add (χ : Fin N → Vh) (U W : Fin N → ℝ) :
    nodalExpansion χ (U + W) = nodalExpansion χ U + nodalExpansion χ W := by
  simp_rw [nodalExpansion_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `nodalExpansion` in the nodal coefficient vector. -/
theorem nodalExpansion_smul (χ : Fin N → Vh) (c : ℝ) (U : Fin N → ℝ) :
    nodalExpansion χ (c • U) = c • nodalExpansion χ U := by
  simp_rw [nodalExpansion_def, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
end NodalExpansion

section VariationalToMatrix
variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh] {N K : ℕ}

/-- Galerkin matrix $[\mathbf{A}]_{kj} = B(\chi_j, \chi_k)$ of a real bilinear form `B` with respect
to nodal functions `χ`. -/
def galerkinMatrix (B : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j ↦ B (χ j) (χ k)
theorem galerkinMatrix_def (B : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh) :
    galerkinMatrix B χ = Matrix.of fun k j ↦ B (χ j) (χ k) := by rfl
@[simp] theorem galerkinMatrix_apply (B : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh)
    (k j : Fin N) : galerkinMatrix B χ k j = B (χ j) (χ k) := by rfl

/-- Componentwise Galerkin matrix-vector identity $(\mathbf{A} U)_k = B(\sum_j U_j \chi_j, \chi_k)$.
-/
theorem galerkinMatrix_mulVec_apply (B : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh)
    (U : Fin N → ℝ) (k : Fin N) :
    (galerkinMatrix B χ *ᵥ U) k = B (nodalExpansion χ U) (χ k) := by
  simp only [mulVec, dotProduct, galerkinMatrix_apply, nodalExpansion_def, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Bilinear Galerkin pairing identity $W^\top \mathbf{A} U = B(\sum_j U_j \chi_j, \sum_k W_k
\chi_k)$. -/
theorem dotProduct_galerkinMatrix_mulVec (B : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh)
    (W U : Fin N → ℝ) :
    dotProduct W (galerkinMatrix B χ *ᵥ U) = B (nodalExpansion χ U) (nodalExpansion χ W) := by
  simp only [dotProduct, galerkinMatrix_mulVec_apply, nodalExpansion_def, map_sum, map_smul,
    smul_eq_mul]

/-- Compatibility of `stabilizedSystemMatrix` with `galerkinMatrix`. -/
theorem galerkinMatrix_stabilized (G D : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh) (dt : ℝ) :
    stabilizedSystemMatrix (galerkinMatrix G χ) (galerkinMatrix D χ) dt =
      galerkinMatrix (G + dt • D) χ := by ext k j; simp [stabilizedSystemMatrix_def]

/-- A symmetric bilinear form on `Vh` induces a Hermitian Galerkin matrix. -/
theorem isHermitian_galerkinMatrix {B : LinearMap.BilinForm ℝ Vh} (hB : IsSymmOn B ⊤)
    (χ : Fin N → Vh) : (galerkinMatrix B χ).IsHermitian := by
  ext k j; simpa using isSymmOn_iff.mp hB (χ k) trivial (χ j) trivial

/-- A symmetric positive semi-definite bilinear form on `Vh` induces a positive semi-definite
Galerkin matrix. -/
theorem posSemidef_galerkinMatrix {B : LinearMap.BilinForm ℝ Vh} (hB : IsPosSemidefOn B ⊤)
    (χ : Fin N → Vh) : (galerkinMatrix B χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_galerkinMatrix hB.isSymmOn χ, fun U ↦ ?_⟩
  simpa [dotProduct_galerkinMatrix_mulVec] using hB.nonneg (u := nodalExpansion χ U) trivial

/-- On any finite-element basis `b`, `IsPosDefOn B ⊤` induces `(galerkinMatrix B b).PosDef`. -/
theorem posDef_galerkinMatrix {B : LinearMap.BilinForm ℝ Vh} (b : Module.Basis (Fin N) ℝ Vh)
    (hB : IsPosDefOn B ⊤) : (galerkinMatrix B b).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_galerkinMatrix hB.isSymmOn b) fun U hU ↦ ?_
  have hne : nodalExpansion b U ≠ 0 := by
    rw [nodalExpansion_def, ← b.equivFun_symm_apply]
    exact fun h0 ↦ hU (b.equivFun.symm.injective (h0.trans (map_zero _).symm))
  simpa [dotProduct_galerkinMatrix_mulVec] using hB.pos trivial hne

/-- Galerkin load vector $[\mathbf{F}]_k = (w, \chi_k)_h$ for pairing `innerH` and source `w`. -/
def galerkinLoadVec (innerH : LinearMap.BilinForm ℝ Vh) (w : Vh) (χ : Fin N → Vh) : Fin N → ℝ :=
  fun k ↦ innerH w (χ k)
theorem galerkinLoadVec_def (innerH : LinearMap.BilinForm ℝ Vh) (w : Vh) (χ : Fin N → Vh) :
    galerkinLoadVec innerH w χ = fun k ↦ innerH w (χ k) := by rfl
@[simp] theorem galerkinLoadVec_apply (innerH : LinearMap.BilinForm ℝ Vh) (w : Vh)
    (χ : Fin N → Vh) (k : Fin N) : galerkinLoadVec innerH w χ k = innerH w (χ k) := by rfl

/-- Euclidean dot product of `galerkinLoadVec` with `V` equals `innerH w (nodalExpansion χ V)`. -/
theorem dotProduct_galerkinLoadVec (innerH : LinearMap.BilinForm ℝ Vh) (w : Vh) (χ : Fin N → Vh)
    (V : Fin N → ℝ) :
    dotProduct (galerkinLoadVec innerH w χ) V = innerH w (nodalExpansion χ V) := by
  simp only [dotProduct, galerkinLoadVec_apply, nodalExpansion_def, map_sum, map_smul, smul_eq_mul,
    mul_comm]

/-- Equivalence between the nodal-tested normal velocity variational equation and the matrix normal
velocity equation. -/
theorem normal_variational_iff_matrix_eq (Gν Dν innerH : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh)
    (wg : Vh) (g : Fin K → Vh) (dt rg Sg : ℝ) (lam : Fin K → ℝ) (Vν : Fin N → ℝ) :
    (∀ k : Fin N, Gν (nodalExpansion χ Vν) (χ k) + dt * Dν (nodalExpansion χ Vν) (χ k) =
        -(rg / Sg) * innerH wg (χ k) - ∑ i : Fin K, lam i * innerH (g i) (χ k)) ↔
      (galerkinMatrix Gν χ + dt • galerkinMatrix Dν χ) *ᵥ Vν =
        -(rg / Sg) • galerkinLoadVec innerH wg χ -
          ∑ i : Fin K, lam i • galerkinLoadVec innerH (g i) χ := by
  rw [funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, galerkinMatrix_mulVec_apply, galerkinLoadVec_apply, neg_mul]

/-- Equivalence between the nodal-tested tangential velocity variational equation and the matrix
tangential velocity equation. -/
theorem tangent_variational_iff_matrix_eq (Gτ Dτ innerH : LinearMap.BilinForm ℝ Vh) (χ : Fin N → Vh)
    (wm : Vh) (dt rm Sm : ℝ) (Vτ : Fin N → ℝ) :
    (∀ k : Fin N, Gτ (nodalExpansion χ Vτ) (χ k) + dt * Dτ (nodalExpansion χ Vτ) (χ k) =
        -(rm / Sm) * innerH wm (χ k)) ↔
      (galerkinMatrix Gτ χ + dt • galerkinMatrix Dτ χ) *ᵥ Vτ =
        -(rm / Sm) • galerkinLoadVec innerH wm χ := by
  rw [funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    galerkinMatrix_mulVec_apply, galerkinLoadVec_apply, neg_mul]

/-- On a basis `b` of `Vh`, testing the normal variational equation against all `ψ ∈ Vh` is
equivalent to the matrix normal velocity equation. -/
theorem normal_variational_forall_iff_matrix_eq (b : Module.Basis (Fin N) ℝ Vh)
    (Gν Dν innerH : LinearMap.BilinForm ℝ Vh) (wg : Vh) (g : Fin K → Vh) (dt rg Sg : ℝ)
    (lam : Fin K → ℝ) (Vν : Fin N → ℝ) :
    (∀ ψ : Vh, Gν (nodalExpansion b Vν) ψ + dt * Dν (nodalExpansion b Vν) ψ =
        -(rg / Sg) * innerH wg ψ - ∑ i : Fin K, lam i * innerH (g i) ψ) ↔
      (galerkinMatrix Gν b + dt • galerkinMatrix Dν b) *ᵥ Vν =
        -(rg / Sg) • galerkinLoadVec innerH wg b -
          ∑ i : Fin K, lam i • galerkinLoadVec innerH (g i) b := by
  rw [← normal_variational_iff_matrix_eq]
  let lhs : Vh →ₗ[ℝ] ℝ := Gν (nodalExpansion b Vν) + dt • Dν (nodalExpansion b Vν)
  let rhs : Vh →ₗ[ℝ] ℝ := -(rg / Sg) • innerH wg - ∑ i : Fin K, lam i • innerH (g i)
  have heq : ∀ ψ : Vh, (Gν (nodalExpansion b Vν) ψ + dt * Dν (nodalExpansion b Vν) ψ =
      -(rg / Sg) * innerH wg ψ - ∑ i : Fin K, lam i * innerH (g i) ψ) ↔ lhs ψ = rhs ψ :=
    fun ψ ↦ by simp [lhs, rhs, smul_eq_mul]
  simp_rw [heq]; exact ⟨fun h k ↦ h (b k), fun h ψ ↦ DFunLike.congr_fun (b.ext h) ψ⟩

/-- On a basis `b` of `Vh`, testing the tangential variational equation against all `ψ ∈ Vh` is
equivalent to the matrix tangential velocity equation. -/
theorem tangent_variational_forall_iff_matrix_eq (b : Module.Basis (Fin N) ℝ Vh)
    (Gτ Dτ innerH : LinearMap.BilinForm ℝ Vh) (wm : Vh) (dt rm Sm : ℝ) (Vτ : Fin N → ℝ) :
    (∀ ψ : Vh, Gτ (nodalExpansion b Vτ) ψ + dt * Dτ (nodalExpansion b Vτ) ψ =
        -(rm / Sm) * innerH wm ψ) ↔
      (galerkinMatrix Gτ b + dt • galerkinMatrix Dτ b) *ᵥ Vτ =
        -(rm / Sm) • galerkinLoadVec innerH wm b := by
  rw [← tangent_variational_iff_matrix_eq]
  let lhs : Vh →ₗ[ℝ] ℝ := Gτ (nodalExpansion b Vτ) + dt • Dτ (nodalExpansion b Vτ)
  let rhs : Vh →ₗ[ℝ] ℝ := -(rm / Sm) • innerH wm
  have heq : ∀ ψ : Vh, (Gτ (nodalExpansion b Vτ) ψ + dt * Dτ (nodalExpansion b Vτ) ψ =
      -(rm / Sm) * innerH wm ψ) ↔ lhs ψ = rhs ψ :=
    fun ψ ↦ by simp [lhs, rhs, smul_eq_mul]
  simp_rw [heq]; exact ⟨fun h k ↦ h (b k), fun h ψ ↦ DFunLike.congr_fun (b.ext h) ψ⟩

end VariationalToMatrix

/-! ### 2. Subspace Galerkin Solvability and Fully Discrete Dual-SAV System -/

section FullyDiscreteSystem

/-- Unique solvability of the finite-dimensional subspace Galerkin equation
$w^\top \mathbf{M} v = w^\top b$ ($\forall w \in W$) whenever $\mathbf{M}$ is strictly coercive on
the subspace $W \le \mathbb{R}^N$. -/
theorem existsUnique_mem_subspace_dotProduct_mulVec_eq {N : ℕ}
    (W : Submodule ℝ (Fin N → ℝ)) {M : Matrix (Fin N) (Fin N) ℝ}
    (hpos : ∀ u ∈ W, u ≠ 0 → 0 < dotProduct u (M *ᵥ u)) (b : Fin N → ℝ) :
    ∃! v : Fin N → ℝ, v ∈ W ∧ ∀ w ∈ W, dotProduct w (M *ᵥ v) = dotProduct w b := by
  let T : W →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun v ↦
        { toFun := fun w ↦ dotProduct w.1 (M *ᵥ v.1)
          map_add' := fun w₁ w₂ ↦ by simp [add_dotProduct]
          map_smul' := fun c w ↦ by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ ↦ by ext w; simp [mulVec_add, dotProduct_add]
      map_smul' := fun c v ↦ by ext w; simp [mulVec_smul, dotProduct_smul] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; by_contra hv0
    have hvv : dotProduct v.1 (M *ᵥ v.1) = 0 := congrArg (fun f : Module.Dual ℝ W ↦ f v) hv
    exact (hpos v.1 v.2 (Subtype.coe_ne_coe.mpr hv0)).ne' hvv
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj
  let L : Module.Dual ℝ W :=
    { toFun := fun w ↦ dotProduct w.1 b
      map_add' := fun w₁ w₂ ↦ by simp [add_dotProduct]
      map_smul' := fun c w ↦ by simp [smul_dotProduct] }
  obtain ⟨v₀, hv₀⟩ := hsurj L
  refine ⟨v₀.1, ⟨v₀.2, fun w hw ↦ congrArg (fun f : Module.Dual ℝ W ↦ f ⟨w, hw⟩) hv₀⟩, ?_⟩
  rintro v ⟨hvW, hv_eq⟩
  have hTeq : T ⟨v, hvW⟩ = T v₀ := LinearMap.ext fun w ↦
    (hv_eq w.1 w.2).trans (congrArg (fun f : Module.Dual ℝ W ↦ f w) hv₀).symm
  exact congrArg Subtype.val (hinj hTeq)

/-- Unique solvability of the stabilized discrete $H^{-1}$ response problem on
`discreteZeroMeanSubspace m` for any right-hand side `b`. -/
theorem existsUnique_hMinusOne_subspace_response {N : ℕ} {m : Fin N → ℝ}
    {M_L K D : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (hm : ∀ j : Fin N, 0 < m j)
    (hM_L : M_L = Matrix.diagonal m) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c)
    (hD : D.PosSemidef) (hdt : 0 ≤ dt) (b : Fin N → ℝ) :
    ∃! v : Fin N → ℝ, v ∈ discreteZeroMeanSubspace m ∧
      ∀ w ∈ discreteZeroMeanSubspace m,
        dotProduct w (stabilizedSystemMatrix (discreteHMinusOneMatrix M_L K) D dt *ᵥ v) =
          dotProduct w b :=
  existsUnique_mem_subspace_dotProduct_mulVec_eq (discreteZeroMeanSubspace m)
    (fun _ hu hne ↦ dotProduct_stabilizedHMinusOne_pos hm hM_L hK hker hD hdt hu hne) b

/-- Full-space fully discrete stabilized dual-SAV algebraic system at one time step. -/
def IsFullyDiscreteDualSAVStep {N K : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
    (Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ) (Fg Fm : Fin N → ℝ) (G : Fin K → Fin N → ℝ)
    (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (Sg Sm rgn rmn dt : ℝ)
    (Vν Vτ : Fin N → ℝ) (rg rm : ℝ) (lam : Fin K → ℝ)
    (polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N) : Prop :=
  (Aν + dt • Dν) *ᵥ Vν = -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i ∧
    (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm ∧
    (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
      ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν ∧
    (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ ∧
    polyNext = polygonalUpdate poly ν τ dt Vν Vτ ∧ ∀ i : Fin K, C i polyNext = 0

/-- Subspace-posed fully discrete stabilized dual-SAV algebraic step on a normal velocity subspace
`Wν : Submodule ℝ (Fin N → ℝ)`. -/
def IsFullyDiscreteSubspaceStep {N K : ℕ} (Wν : Submodule ℝ (Fin N → ℝ))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
    (Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ) (Fg Fm : Fin N → ℝ) (G : Fin K → Fin N → ℝ)
    (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (Sg Sm rgn rmn dt : ℝ)
    (Vν Vτ : Fin N → ℝ) (rg rm : ℝ) (lam : Fin K → ℝ)
    (polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N) : Prop :=
  Vν ∈ Wν ∧
    (∀ w ∈ Wν, dotProduct w ((Aν + dt • Dν) *ᵥ Vν) =
      -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i)) ∧
    (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm ∧
    (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
      ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν ∧
    (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ ∧
    polyNext = polygonalUpdate poly ν τ dt Vν Vτ ∧ ∀ i : Fin K, C i polyNext = 0

section StepProjections
variable {N K : ℕ} {Wν : Submodule ℝ (Fin N → ℝ)}
  {poly polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N}
  {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)} {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ}
  {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
  {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ}
  {Sg Sm rgn rmn dt rg rm : ℝ} {Vν Vτ : Fin N → ℝ} {lam : Fin K → ℝ}

@[simp] theorem isFullyDiscreteDualSAVStep_iff :
    IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext ↔
      (Aν + dt • Dν) *ᵥ Vν = -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i ∧
        (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm ∧
        (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
          ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν ∧
        (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ ∧
        polyNext = polygonalUpdate poly ν τ dt Vν Vτ ∧ ∀ i : Fin K, C i polyNext = 0 := by rfl

/-- Normal velocity matrix equation of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.normal_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    (Aν + dt • Dν) *ᵥ Vν = -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i := h.1
/-- Tangential velocity matrix equation of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.tangent_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm := h.2.1
/-- Geometric SAV evolution equation of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.rg_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
      ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν := h.2.2.1
/-- Mesh SAV evolution equation of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.rm_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ := h.2.2.2.1
/-- Nodal polygon update equation of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.update_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : polyNext = polygonalUpdate poly ν τ dt Vν Vτ := h.2.2.2.2.1
/-- Exact constraint satisfaction at `polyNext` of `IsFullyDiscreteDualSAVStep`. -/
theorem IsFullyDiscreteDualSAVStep.constraints_eq
    (h : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : ∀ i : Fin K, C i polyNext = 0 := h.2.2.2.2.2

@[simp] theorem isFullyDiscreteSubspaceStep_iff :
    IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext ↔
      Vν ∈ Wν ∧
        (∀ w ∈ Wν, dotProduct w ((Aν + dt • Dν) *ᵥ Vν) =
          -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i)) ∧
        (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm ∧
        (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
          ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν ∧
        (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ ∧
        polyNext = polygonalUpdate poly ν τ dt Vν Vτ ∧
        ∀ i : Fin K, C i polyNext = 0 := by rfl

/-- Normal velocity subspace membership of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.mem_subspace
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : Vν ∈ Wν := h.1
/-- Subspace normal velocity Galerkin equation of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.normal_subspace_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    ∀ w ∈ Wν, dotProduct w ((Aν + dt • Dν) *ᵥ Vν) =
      -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i) := h.2.1
/-- Tangential velocity matrix equation of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.tangent_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm := h.2.2.1
/-- Geometric SAV evolution equation of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.rg_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    (rg - rgn) / dt = (1 / (2 * Sg)) * dotProduct Fg Vν +
      ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν := h.2.2.2.1
/-- Mesh SAV evolution equation of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.rm_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ := h.2.2.2.2.1
/-- Nodal polygon update equation of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.update_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : polyNext = polygonalUpdate poly ν τ dt Vν Vτ := h.2.2.2.2.2.1
/-- Exact constraint satisfaction at `polyNext` of `IsFullyDiscreteSubspaceStep`. -/
theorem IsFullyDiscreteSubspaceStep.constraints_eq
    (h : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : ∀ i : Fin K, C i polyNext = 0 := h.2.2.2.2.2.2

end StepProjections

/-- Full-space `IsFullyDiscreteDualSAVStep` coincides with `IsFullyDiscreteSubspaceStep` at
`Wν = ⊤`. -/
theorem isFullyDiscreteDualSAVStep_iff_subspace_top {N K : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
    (Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ) (Fg Fm : Fin N → ℝ) (G : Fin K → Fin N → ℝ)
    (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (Sg Sm rgn rmn dt : ℝ)
    (Vν Vτ : Fin N → ℝ) (rg rm : ℝ) (lam : Fin K → ℝ)
    (polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext ↔
      IsFullyDiscreteSubspaceStep ⊤ poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext := by
  simp only [isFullyDiscreteDualSAVStep_iff, isFullyDiscreteSubspaceStep_iff, Submodule.mem_top,
    true_and, forall_const]
  refine and_congr_left' ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · rw [h, dotProduct_sub, dotProduct_smul, dotProduct_sum]
    simp [dotProduct_smul, smul_eq_mul]
  · set rhs : Fin N → ℝ := -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i
    set d : Fin N → ℝ := (Aν + dt • Dν) *ᵥ Vν - rhs
    have hd : dotProduct d d = 0 := by
      have h1 := h d
      have h2 : dotProduct d rhs = -(rg / Sg) * dotProduct d Fg -
          ∑ i : Fin K, lam i * dotProduct d (G i) := by
        simp [rhs, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul]
      change dotProduct d ((Aν + dt • Dν) *ᵥ Vν - rhs) = 0
      rw [dotProduct_sub, h1, h2, sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd)

end FullyDiscreteSystem

/-! ### 3. Exact Energy Balance, Fully Discrete SAV Dissipation, and Multi-Step Monotonicity -/

section EnergyDissipation

variable {N K : ℕ} {Wν : Submodule ℝ (Fin N → ℝ)}
  {poly polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N}
  {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)} {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ}
  {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
  {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ}
  {Sg Sm rgn rmn dt rg rm : ℝ} {Vν Vτ : Fin N → ℝ} {lam : Fin K → ℝ}

/-- Exact algebraic geometric SAV energy-balance identity cancelling the frozen geometric driving
force and all $K$ Lagrange multiplier terms. -/
theorem fully_discrete_geom_energy_balance (hdt : dt ≠ 0) (hrg : rg ≠ 0) (hmem : Vν ∈ Wν)
    (hnorm : ∀ w ∈ Wν, dotProduct w ((Aν + dt • Dν) *ᵥ Vν) =
      -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i))
    (hrg_eq : (rg - rgn) / dt =
      (1 / (2 * Sg)) * dotProduct Fg Vν +
        ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν) :
    (rg ^ 2 - rgn ^ 2) / dt + (rg - rgn) ^ 2 / dt +
        dotProduct Vν (Aν *ᵥ Vν) + dt * dotProduct Vν (Dν *ᵥ Vν) = 0 := by
  have htest := hnorm Vν hmem
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm Vν Fg] at htest
  have hsum_comm : ∑ i : Fin K, lam i * dotProduct Vν (G i) =
      ∑ i : Fin K, lam i * dotProduct (G i) Vν :=
    Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm]
  rw [hsum_comm] at htest
  have h2rg : 2 * rg * ((rg - rgn) / dt) = (rg ^ 2 - rgn ^ 2) / dt + (rg - rgn) ^ 2 / dt := by
    field_simp [hdt]; ring
  have hfg : 2 * rg * ((1 / (2 * Sg)) * dotProduct Fg Vν) = (rg / Sg) * dotProduct Fg Vν := by
    calc 2 * rg * ((1 / (2 * Sg)) * dotProduct Fg Vν)
        = ((2 * rg) / (2 * Sg)) * dotProduct Fg Vν := by ring
      _ = (rg / Sg) * dotProduct Fg Vν := by rw [mul_div_mul_left rg Sg two_ne_zero]
  have hlam : 2 * rg * ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν =
      ∑ i : Fin K, lam i * dotProduct (G i) Vν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ (lam i) (mul_ne_zero two_ne_zero hrg)]
  have hmul := congrArg (2 * rg * ·) hrg_eq
  rw [h2rg, mul_add, hfg, hlam] at hmul
  linarith [htest, hmul]

/-- Exact algebraic mesh SAV energy-balance identity cancelling the frozen tangential mesh force. -/
theorem fully_discrete_mesh_energy_balance (hdt : dt ≠ 0)
    (htan : (Aτ + dt • Dτ) *ᵥ Vτ = -(rm / Sm) • Fm)
    (hrm_eq : (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm Vτ) :
    (rm ^ 2 - rmn ^ 2) / dt + (rm - rmn) ^ 2 / dt +
        dotProduct Vτ (Aτ *ᵥ Vτ) + dt * dotProduct Vτ (Dτ *ᵥ Vτ) = 0 := by
  have htest : dotProduct Vτ ((Aτ + dt • Dτ) *ᵥ Vτ) = -(rm / Sm) * dotProduct Fm Vτ := by
    rw [htan, dotProduct_smul, smul_eq_mul, dotProduct_comm Vτ Fm]
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at htest
  have h2rm : 2 * rm * ((rm - rmn) / dt) = (rm ^ 2 - rmn ^ 2) / dt + (rm - rmn) ^ 2 / dt := by
    field_simp [hdt]; ring
  have hfm : 2 * rm * ((1 / (2 * Sm)) * dotProduct Fm Vτ) = (rm / Sm) * dotProduct Fm Vτ := by
    calc 2 * rm * ((1 / (2 * Sm)) * dotProduct Fm Vτ)
        = ((2 * rm) / (2 * Sm)) * dotProduct Fm Vτ := by ring
      _ = (rm / Sm) * dotProduct Fm Vτ := by rw [mul_div_mul_left rm Sm two_ne_zero]
  have hmul := congrArg (2 * rm * ·) hrm_eq
  rw [h2rm, hfm] at hmul
  linarith [htest, hmul]

/-- **Subspace fully discrete modified-energy dissipation**: for any step of
`IsFullyDiscreteSubspaceStep` on `Wν` with coercive normal metric on `Wν`, positive semi-definite
stabilizations, positive-definite tangential metric, $\Delta t > 0$, and $r_{\mathrm{g}} \neq 0$,
both modified SAV energies dissipate and are nonincreasing. -/
theorem fully_discrete_subspace_modified_energy_dissipation
    (hAν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Aν *ᵥ u))
    (hDν : Dν.PosSemidef) (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef) (hdt : 0 < dt) (hrg : rg ≠ 0)
    (hstep : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    ((rg ^ 2 - rgn ^ 2) / dt ≤ -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ∧
        -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ∧
        -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ≤ 0) ∧
      rg ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 := by
  have hbal_g := fully_discrete_geom_energy_balance hdt.ne' hrg hstep.mem_subspace
    hstep.normal_subspace_eq hstep.rg_eq
  have hbal_m := fully_discrete_mesh_energy_balance hdt.ne' hstep.tangent_eq hstep.rm_eq
  have hAν_nn : 0 ≤ dotProduct Vν (Aν *ᵥ Vν) := by
    by_cases h0 : Vν = 0
    · simp [h0]
    · exact (hAν Vν hstep.mem_subspace h0).le
  have hDν_nn : 0 ≤ dotProduct Vν (Dν *ᵥ Vν) := by simpa using hDν.dotProduct_mulVec_nonneg Vν
  have hAτ_nn : 0 ≤ dotProduct Vτ (Aτ *ᵥ Vτ) := by
    simpa using hAτ.posSemidef.dotProduct_mulVec_nonneg Vτ
  have hDτ_nn : 0 ≤ dotProduct Vτ (Dτ *ᵥ Vτ) := by simpa using hDτ.dotProduct_mulVec_nonneg Vτ
  have hnum_g : 0 ≤ (rg - rgn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hnum_m : 0 ≤ (rm - rmn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hg1 : (rg ^ 2 - rgn ^ 2) / dt ≤ -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) :=
    by linarith
  have hg2 : -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ≤ 0 :=
    by linarith [mul_nonneg hdt.le hDν_nn]
  have hm1 : (rm ^ 2 - rmn ^ 2) / dt ≤ -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) :=
    by linarith
  have hm2 : -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ≤ 0 :=
    by linarith [mul_nonneg hdt.le hDτ_nn]
  refine ⟨⟨hg1, hg2⟩, ⟨hm1, hm2⟩, ?_, ?_⟩
  · by_contra hgt; exact (hg1.trans hg2).not_gt (div_pos (by linarith) hdt)
  · by_contra hgt; exact (hm1.trans hm2).not_gt (div_pos (by linarith) hdt)

/-- **Fully discrete modified-energy dissipation**: under `Aν.PosDef`, `Dν.PosSemidef`, `Aτ.PosDef`,
`Dτ.PosSemidef`, `0 < dt`, and `rg ≠ 0`, any solution of `IsFullyDiscreteDualSAVStep` satisfies the
exact dissipation bounds and $r_{\mathrm{g}}^2 \le (r_{\mathrm{g}}^n)^2$, $r_{\mathrm{m}}^2 \le
(r_{\mathrm{m}}^n)^2$. -/
theorem fully_discrete_modified_energy_dissipation
    (hAν : Aν.PosDef) (hDν : Dν.PosSemidef) (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef)
    (hdt : 0 < dt) (hrg : rg ≠ 0)
    (hstep : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) :
    ((rg ^ 2 - rgn ^ 2) / dt ≤ -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ∧
        -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ∧
        -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ≤ 0) ∧
      rg ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 :=
  fully_discrete_subspace_modified_energy_dissipation
    (fun _ _ hu ↦ by simpa using hAν.dotProduct_mulVec_pos hu) hDν hAτ hDτ hdt hrg
    ((isFullyDiscreteDualSAVStep_iff_subspace_top poly ν τ Aν Dν Aτ Dτ Fg Fm G C
      Sg Sm rgn rmn dt Vν Vτ rg rm lam polyNext).mp hstep)

/-- Strict decay $r_{\mathrm{g}}^2 < (r_{\mathrm{g}}^n)^2$ whenever $V_\nu \neq 0$. -/
theorem fully_discrete_geom_energy_strict_lt
    (hAν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Aν *ᵥ u)) (hDν : Dν.PosSemidef)
    (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef) (hdt : 0 < dt) (hrg : rg ≠ 0) (hVν : Vν ≠ 0)
    (hstep : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : rg ^ 2 < rgn ^ 2 := by
  have hdiss := fully_discrete_subspace_modified_energy_dissipation hAν hDν hAτ hDτ hdt hrg hstep
  have hpos : 0 < dotProduct Vν (Aν *ᵥ Vν) := hAν Vν hstep.mem_subspace hVν
  have hDnn : 0 ≤ dt * dotProduct Vν (Dν *ᵥ Vν) :=
    mul_nonneg hdt.le (by simpa using hDν.dotProduct_mulVec_nonneg Vν)
  have hlt : (rg ^ 2 - rgn ^ 2) / dt < 0 := by linarith [hdiss.1.1]
  by_contra hge; exact hlt.not_ge (div_nonneg (by linarith) hdt.le)

/-- Strict decay $r_{\mathrm{m}}^2 < (r_{\mathrm{m}}^n)^2$ whenever $V_\tau \neq 0$. -/
theorem fully_discrete_mesh_energy_strict_lt
    (hAν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Aν *ᵥ u)) (hDν : Dν.PosSemidef)
    (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef) (hdt : 0 < dt) (hrg : rg ≠ 0) (hVτ : Vτ ≠ 0)
    (hstep : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ rg rm lam polyNext) : rm ^ 2 < rmn ^ 2 := by
  have hdiss := fully_discrete_subspace_modified_energy_dissipation hAν hDν hAτ hDτ hdt hrg hstep
  have hpos : 0 < dotProduct Vτ (Aτ *ᵥ Vτ) := by simpa using hAτ.dotProduct_mulVec_pos hVτ
  have hDnn : 0 ≤ dt * dotProduct Vτ (Dτ *ᵥ Vτ) :=
    mul_nonneg hdt.le (by simpa using hDτ.dotProduct_mulVec_nonneg Vτ)
  have hlt : (rm ^ 2 - rmn ^ 2) / dt < 0 := by linarith [hdiss.2.1.1]
  by_contra hge; exact hlt.not_ge (div_nonneg (by linarith) hdt.le)

/-- End-to-end modified-energy dissipation for fourth-order nonlocal $H^{-1}$ geometric flows with
`discreteHMinusOneMatrix` and `hybridStabMatrix` on `discreteZeroMeanSubspace (lumpedMassVec poly)`
over any polygon with nondegenerate edges. -/
theorem fully_discrete_hMinusOne_hybrid_dissipation {β₄ β₂ : ℝ}
    (hnd : poly.HasNondegenerateEdges) (hβ₄ : 0 ≤ β₄) (hβ₂ : 0 ≤ β₂)
    (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef) (hdt : 0 < dt) (hrg : rg ≠ 0)
    (hstep : IsFullyDiscreteSubspaceStep (discreteZeroMeanSubspace (lumpedMassVec poly)) poly ν τ
      (discreteHMinusOneMatrix (lumpedMassMatrix poly) (stiffnessMatrix poly))
      (hybridStabMatrix β₄ β₂ (lumpedMassMatrix poly) (stiffnessMatrix poly))
      Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt Vν Vτ rg rm lam polyNext) :
    rg ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 := by
  have hcoerc : ∀ u ∈ discreteZeroMeanSubspace (lumpedMassVec poly), u ≠ 0 →
      0 < dotProduct u
        (discreteHMinusOneMatrix (lumpedMassMatrix poly) (stiffnessMatrix poly) *ᵥ u) :=
    fun _ hu hne ↦ dotProduct_discreteHMinusOneMatrix_pos (lumpedMassVec_pos hnd)
      (lumpedMassMatrix_def poly) (posSemidef_stiffnessMatrix poly)
      (stiffnessMatrix_mulVec_eq_zero_iff hnd) hu hne
  have hhyb := posSemidef_hybridStabMatrix hβ₄ hβ₂ (posDef_lumpedMassMatrix hnd)
    (posSemidef_stiffnessMatrix poly)
  exact (fully_discrete_subspace_modified_energy_dissipation hcoerc hhyb hAτ hDτ hdt hrg
    hstep).2.2

/-- Multi-step monotonicity of the geometric and mesh modified SAV energies across $M$ steps. -/
theorem fully_discrete_multistep_energy_mono {rgSeq rmSeq : ℕ → ℝ} (M : ℕ)
    (hstep : ∀ n < M, rgSeq (n + 1) ^ 2 ≤ rgSeq n ^ 2 ∧ rmSeq (n + 1) ^ 2 ≤ rmSeq n ^ 2) :
    rgSeq M ^ 2 ≤ rgSeq 0 ^ 2 ∧ rmSeq M ^ 2 ≤ rmSeq 0 ^ 2 := by
  induction M with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨hg_m, hm_m⟩ := ih fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn)
    obtain ⟨hg_last, hm_last⟩ := hstep m (Nat.lt_succ_self m)
    exact ⟨hg_last.trans hg_m, hm_last.trans hm_m⟩

end EnergyDissipation

/-! ### 4. Concrete Planar Polygon Benchmarks and Non-Vacuity Instantiation -/

section ConcretePolygons
private lemma finRotate_four_symm_eq (j : Fin 4) : (finRotate 4).symm j = ![3, 0, 1, 2] j := by
  fin_cases j <;> decide

@[simp] theorem polygonalEnclosedArea_unitSquarePolygon :
    polygonalEnclosedArea Polygon.unitSquarePolygon = 1 := by
  rw [polygonalEnclosedArea_def]; exact Polygon.signedArea_unitSquarePolygon

/-- `Polygon.unitSquarePolygon` is equilateral with unit edge lengths. -/
theorem isEquilateral_unitSquarePolygon : Polygon.unitSquarePolygon.IsEquilateral := by
  have hel : ∀ i : Fin 4, Polygon.unitSquarePolygon.edgeLength i = 1 := fun i ↦ by
    refine (sq_eq_sq₀ (Polygon.unitSquarePolygon.edgeLength_nonneg i) zero_le_one).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, Polygon.unitSquarePolygon_zero, Polygon.unitSquarePolygon_one,
        Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  exact Polygon.isEquilateral_iff.mpr fun i j ↦ (hel i).trans (hel j).symm

@[simp] theorem meshQualityRatio_unitSquarePolygon :
    meshQualityRatio Polygon.unitSquarePolygon = 1 :=
  (meshQualityRatio_eq_one_iff_isEquilateral
    Polygon.hasNondegenerateEdges_unitSquarePolygon).mpr isEquilateral_unitSquarePolygon

/-- Every edge of `Polygon.planarRectangleOneTwo` has strictly positive length (`2` or `4`). -/
theorem hasNondegenerateEdges_planarRectangleOneTwo :
    Polygon.planarRectangleOneTwo.HasNondegenerateEdges := by
  rw [Polygon.hasNondegenerateEdges_iff_edgeLength_pos]
  intro i; rw [Polygon.edgeLength_planarRectangleOneTwo]; fin_cases i <;> norm_num

@[simp] theorem polygonalEnclosedArea_planarRectangleOneTwo :
    polygonalEnclosedArea Polygon.planarRectangleOneTwo = 8 := by
  rw [polygonalEnclosedArea_def, Polygon.signedArea_four_eq_diag]; simp; norm_num
@[simp] theorem lumpedMassVec_planarRectangleOneTwo (j : Fin 4) :
    lumpedMassVec Polygon.planarRectangleOneTwo j = 3 := by
  rw [lumpedMassVec_def, finRotate_four_symm_eq]
  fin_cases j <;> simp [Polygon.edgeLength_planarRectangleOneTwo] <;> norm_num

/-- Strict inequality $1 < Q_{\mathrm{mesh}}$ on `Polygon.planarRectangleOneTwo`. -/
theorem one_lt_meshQualityRatio_planarRectangleOneTwo :
    1 < meshQualityRatio Polygon.planarRectangleOneTwo := by
  refine lt_of_le_of_ne (one_le_meshQualityRatio hasNondegenerateEdges_planarRectangleOneTwo)
    fun h1 ↦ Polygon.not_isEquilateral_planarRectangleOneTwo ?_
  exact (meshQualityRatio_eq_one_iff_isEquilateral
    hasNondegenerateEdges_planarRectangleOneTwo).mp h1.symm

/-- `Polygon.planarRectangleOneTwo` satisfies `IsRegularPolygonCurve`. -/
theorem isRegularPolygonCurve_planarRectangleOneTwo :
    IsRegularPolygonCurve Polygon.planarRectangleOneTwo := by
  rw [isRegularPolygonCurve_iff]
  refine ⟨hasNondegenerateEdges_planarRectangleOneTwo, fun j hj ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hj
  rw [polygonalTangentSum_def, PiLp.add_apply, finRotate_four_symm_eq] at h0
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, polygonalEdgeTangent_def, Polygon.edgeLength_planarRectangleOneTwo,
      Polygon.edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, Polygon.planarRectangleOneTwo_zero,
      Polygon.planarRectangleOneTwo_one, Polygon.planarRectangleOneTwo_two,
      Polygon.planarRectangleOneTwo_three] at h0; norm_num at h0)

/-- Concrete non-degenerate constrained dual-SAV step on `Polygon.planarRectangleOneTwo` ($N = 4$,
$K = 1$) using its periodic $P^1$ `lumpedMassMatrix` and `stiffnessMatrix`, non-vanishing zero-mean
velocity modes $V_\nu \neq 0$, $V_\tau \neq 0$, active multiplier $\lambda_0 = 1$, and strict
modified-energy decay $r_{\mathrm{g}}^2 < (r_{\mathrm{g}}^n)^2$ and $r_{\mathrm{m}}^2 <
(r_{\mathrm{m}}^n)^2$. -/
theorem exists_nondegenerate_step_planarRectangleOneTwo :
    ∃ (Fg Fm : Fin 4 → ℝ) (G : Fin 1 → Fin 4 → ℝ)
      (C : Fin 1 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 → ℝ)
      (Vν Vτ : Fin 4 → ℝ) (rg rm rgn rmn : ℝ) (lam : Fin 1 → ℝ)
      (polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) 4),
      Vν ∈ discreteZeroMeanSubspace (lumpedMassVec Polygon.planarRectangleOneTwo) ∧
        Vν ≠ 0 ∧ Vτ ≠ 0 ∧ lam 0 ≠ 0 ∧
        IsFullyDiscreteDualSAVStep Polygon.planarRectangleOneTwo
          (polygonalNodalNormal Polygon.planarRectangleOneTwo)
          (polygonalNodalTangent Polygon.planarRectangleOneTwo)
          (lumpedMassMatrix Polygon.planarRectangleOneTwo)
          (stiffnessMatrix Polygon.planarRectangleOneTwo)
          (lumpedMassMatrix Polygon.planarRectangleOneTwo)
          (stiffnessMatrix Polygon.planarRectangleOneTwo)
          Fg Fm G C 1 1 rgn rmn 1 Vν Vτ rg rm lam polyNext ∧
        rg ^ 2 < rgn ^ 2 ∧ rm ^ 2 < rmn ^ 2 := by
  let alt : Fin 4 → ℝ := ![1, -1, 1, -1]
  have halt_ne : alt ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [alt] at h0
  have halt_zm : alt ∈ discreteZeroMeanSubspace (lumpedMassVec Polygon.planarRectangleOneTwo) := by
    rw [mem_discreteZeroMeanSubspace_iff]; simp [dotProduct, Fin.sum_univ_four, alt]
  have hM_alt : lumpedMassMatrix Polygon.planarRectangleOneTwo *ᵥ alt = ![3, -3, 3, -3] := by
    ext j; rw [lumpedMassMatrix_def, mulVec_diagonal, lumpedMassVec_planarRectangleOneTwo]
    fin_cases j <;> norm_num [alt]
  have hD_alt : periodicDiffMatrix 4 *ᵥ alt = ![-2, 2, -2, 2] := by
    ext j; rw [periodicDiffMatrix_mulVec]
    fin_cases j <;> simp [finRotate_apply, Fin.reduceAdd, alt] <;> norm_num
  have hK_alt : stiffnessMatrix Polygon.planarRectangleOneTwo *ᵥ alt =
      ![(3 / 2 : ℝ), -(3 / 2), 3 / 2, -(3 / 2)] := by
    rw [stiffnessMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hD_alt]
    ext j; simp only [mulVec, dotProduct, transpose_apply, periodicDiffMatrix_apply,
      Polygon.edgeLength_planarRectangleOneTwo, Fin.sum_univ_four]
    fin_cases j <;> simp [finRotate_apply, Fin.reduceAdd] <;> norm_num
  let Fg : Fin 4 → ℝ := ![-(7 / 2 : ℝ), 7 / 2, -(7 / 2), 7 / 2]
  let Fm : Fin 4 → ℝ := ![-(9 / 2 : ℝ), 9 / 2, -(9 / 2), 9 / 2]
  let G : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![-1, 1, -1, 1]
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let polyNext := polygonalUpdate Polygon.planarRectangleOneTwo
    (polygonalNodalNormal Polygon.planarRectangleOneTwo)
    (polygonalNodalTangent Polygon.planarRectangleOneTwo) 1 alt alt
  let C : Fin 1 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 → ℝ :=
    fun _ p ↦ polygonalEnclosedArea p - polygonalEnclosedArea polyNext
  have hstep : IsFullyDiscreteDualSAVStep Polygon.planarRectangleOneTwo
      (polygonalNodalNormal Polygon.planarRectangleOneTwo)
      (polygonalNodalTangent Polygon.planarRectangleOneTwo)
      (lumpedMassMatrix Polygon.planarRectangleOneTwo)
      (stiffnessMatrix Polygon.planarRectangleOneTwo)
      (lumpedMassMatrix Polygon.planarRectangleOneTwo)
      (stiffnessMatrix Polygon.planarRectangleOneTwo)
      Fg Fm G C 1 1 10 10 1 alt alt 1 1 lam polyNext := by
    rw [isFullyDiscreteDualSAVStep_iff]; refine ⟨?_, ?_, ?_, ?_, rfl, fun _ ↦ sub_self _⟩
    · rw [add_mulVec, one_smul, hM_alt, hK_alt]
      ext j; fin_cases j <;> simp [Fg, G, lam] <;> norm_num
    · rw [add_mulVec, one_smul, hM_alt, hK_alt]; ext j; fin_cases j <;> simp [Fm] <;> norm_num
    · simp [dotProduct, Fin.sum_univ_four, Fg, G, lam, alt]; norm_num
    · simp [dotProduct, Fin.sum_univ_four, Fm, alt]; norm_num
  have hsub := (isFullyDiscreteDualSAVStep_iff_subspace_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _).mp hstep
  have hMpos := posDef_lumpedMassMatrix hasNondegenerateEdges_planarRectangleOneTwo
  have hKpsd := posSemidef_stiffnessMatrix Polygon.planarRectangleOneTwo
  have hcoerc : ∀ u ∈ (⊤ : Submodule ℝ (Fin 4 → ℝ)), u ≠ 0 →
      0 < dotProduct u (lumpedMassMatrix Polygon.planarRectangleOneTwo *ᵥ u) :=
    fun _ _ hu ↦ by simpa using hMpos.dotProduct_mulVec_pos hu
  exact ⟨Fg, Fm, G, C, alt, alt, 1, 1, 10, 10, lam, polyNext, halt_zm, halt_ne, halt_ne,
    one_ne_zero, hstep,
    fully_discrete_geom_energy_strict_lt hcoerc hKpsd hMpos hKpsd zero_lt_one one_ne_zero halt_ne
      hsub,
    fully_discrete_mesh_energy_strict_lt hcoerc hKpsd hMpos hKpsd zero_lt_one one_ne_zero halt_ne
      hsub⟩

end ConcretePolygons

end Papers.arxiv_2605_11721
