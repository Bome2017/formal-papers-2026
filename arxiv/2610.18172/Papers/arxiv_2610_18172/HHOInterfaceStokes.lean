module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.HybridHighOrder.LocalOperator
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import PaperLib.NumericalAnalysis.HybridHighOrder.StaticCondensation
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hybrid High-Order Discretization of the Interface Stokes Problem

Discrete Hybrid High-Order (HHO) formulation of the two-dimensional incompressible Stokes flow
coupled to a polygonal membrane interface $\Gamma$, from Section 3.2 of Di Pietro, Mendez, and
Spadotto (`arXiv:2610.18172v1`, lines 521-625;
`\label{eq:stokes.discrete}`, line 615):

* **Interface-compatible meshes**: `InterfaceCompatibleMesh` (`internalCells`, `externalCells`,
  `interfaceEdges_disjoint_boundaryFaces`, `sum_orient_interfaceEdge_eq_zero`) and canonical
  two-cell witness `twoCellInterfaceMesh`.
* **Discrete HHO velocity & pressure spaces**: `HHOVelocitySpace` ($\underline{U}_h^k$),
  `LocalVelocitySpace` ($\underline{U}_T^k$), `localVelocityRestrict`, `IsZeroBoundaryVelocity` /
  `zeroBoundaryVelocitySubmodule` ($\underline{U}_{h,0}^k$), and `IsZeroMeanPressure` /
  `zeroMeanPressureSubmodule` ($P_{0,h}^k$).
* **Local velocity reconstruction $r_T^{k+1}$**: `localVelocityRecon` via
  `HybridHighOrder.localPotentialRecon`, existence & uniqueness (`existsUnique_localVelocityRecon`),
  and polynomial exactness (`localVelocityRecon_proj_eq`).
* **Discrete Stokes saddle-point problem**: `hhoStokesBilinA` ($a_h$), `hhoStokesBilinB` ($b_h$),
  coercivity (`hhoStokesBilinA_coercive_of_kernel_control`), pressure-constant compatibility
  (`hhoStokesBilinB_eq_zero_of_const_pressure`), zero-mean pressure test equivalence
  (`forall_hhoStokesBilinB_eq_zero_iff_zeroMean`), `IsDiscreteInterfaceStokesSol`, discrete energy
  identity (`discrete_stokes_energy_identity`), uniqueness (`discrete_stokes_unique`), static
  condensation (`static_condensation_velocity_iff`), and the $k = 0$ jump-stabilization remark
  (`k0_unpenalized_stokesBilinA_not_coercive`, `jumpPenalizedStokesBilinA_coercive`).

## Source correspondence

* `capsHHO.tex`, Section 3.2 (`\label{subsec:hho-stokes}`,
  lines 521-625; `\label{eq:stokes.discrete}`, line 615).

## Formalization Notes

1. **Interface edge inclusion (line 565)**: `capsHHO.tex` prints `\mathcal{E}_\Gamma \in`
   `\mathcal{E}_h` for the set $\mathcal{E}_\Gamma$ of discrete membrane edges; since
   $\mathcal{E}_\Gamma$ is a subset of interior mesh edges,
   `InterfaceCompatibleMesh.interfaceEdges_subset_interior` records
   `interfaceEdges ⊆ mesh.interiorFaces`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2610_18172

/-! ### 1. Interface-Compatible Polygonal Mesh -/

/-- A polygonal mesh compatible with a closed polygonal membrane interface $\Gamma$: each cell
belongs either to the internal domain $\Omega_{\mathrm{int}}$ (`isInternalCell T = true`) or the
external domain $\Omega_{\mathrm{ext}}$ (`false`), the interface edges $\mathcal{E}_\Gamma$ form a
subset of the interior mesh edges $\mathcal{E}_h$, and each cell-edge pair carries a relative
normal orientation $\omega_{TE} \in \{-1, 1\}$ summing to zero across shared interior edges. -/
@[ext]
structure InterfaceCompatibleMesh (Cell Edge : Type*)
    [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge] where
  /-- Underlying finite polytopal mesh $(\mathcal{T}_h, \mathcal{E}_h)$. -/
  mesh : HybridHighOrder.PolytopalMesh Cell Edge
  /-- Indicator partitioning $\mathcal{T}_h$ into internal (`true`) and external (`false`) cells. -/
  isInternalCell : Cell → Bool
  /-- Finite set $\mathcal{E}_\Gamma$ of mesh edges lying on the discrete membrane $\Gamma$. -/
  interfaceEdges : Finset Edge
  /-- Compatibility $\mathcal{E}_\Gamma \subseteq \mathcal{E}_h$ (interface edges are interior). -/
  interfaceEdges_subset_interior : interfaceEdges ⊆ mesh.interiorFaces
  /-- Relative orientation $\omega_{TE} \in \{-1, 1\}$ pointing outward from $T$. -/
  orient : Cell → Edge → ℝ
  /-- Each incident cell-edge orientation satisfies $\omega_{TE}^2 = 1$. -/
  orient_sq : ∀ T, ∀ E ∈ mesh.cellFaces T, orient T E ^ 2 = 1
  /-- Opposite outward normals on shared interior edges: $\sum_{T \ni E} \omega_{TE} = 0$. -/
  orient_interior_opp : ∀ E ∈ mesh.interiorFaces,
    ∑ T : Cell, (if E ∈ mesh.cellFaces T then orient T E else 0) = 0

namespace InterfaceCompatibleMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge]
  (M : InterfaceCompatibleMesh Cell Edge)

/-- The finite set of internal cells $\Omega_{\mathrm{int}}$ of `M`. -/
@[expose] def internalCells : Finset Cell :=
  Finset.univ.filter fun T ↦ M.isInternalCell T = true

theorem internalCells_def :
    M.internalCells = Finset.univ.filter fun T ↦ M.isInternalCell T = true := rfl

@[simp, grind =]
theorem mem_internalCells_iff {T : Cell} : T ∈ M.internalCells ↔ M.isInternalCell T = true := by
  simp [internalCells]

/-- The finite set of external cells $\Omega_{\mathrm{ext}}$ of `M`. -/
@[expose] def externalCells : Finset Cell :=
  Finset.univ.filter fun T ↦ M.isInternalCell T = false

theorem externalCells_def :
    M.externalCells = Finset.univ.filter fun T ↦ M.isInternalCell T = false := rfl

@[simp, grind =]
theorem mem_externalCells_iff {T : Cell} : T ∈ M.externalCells ↔ M.isInternalCell T = false := by
  simp [externalCells]

/-- Internal and external cells are disjoint. -/
theorem disjoint_internalCells_externalCells : Disjoint M.internalCells M.externalCells := by
  rw [Finset.disjoint_left]; intro T hInt hExt
  rw [mem_internalCells_iff] at hInt; rw [mem_externalCells_iff] at hExt
  rw [hInt] at hExt; exact Bool.noConfusion hExt

/-- Internal and external cells partition all mesh cells. -/
@[simp]
theorem internalCells_union_externalCells : M.internalCells ∪ M.externalCells = Finset.univ := by
  ext T; simp only [Finset.mem_union, mem_internalCells_iff, mem_externalCells_iff,
    Finset.mem_univ, iff_true]; cases M.isInternalCell T <;> simp

/-- Interface edges $\mathcal{E}_\Gamma$ are disjoint from the outer boundary edges. -/
theorem interfaceEdges_disjoint_boundaryFaces : Disjoint M.interfaceEdges M.mesh.boundaryFaces :=
  Disjoint.mono_left M.interfaceEdges_subset_interior M.mesh.disjoint_interiorFaces_boundaryFaces

/-- Relative orientations sum to zero across every interface edge $E \in \mathcal{E}_\Gamma$. -/
theorem sum_orient_interfaceEdge_eq_zero {E : Edge} (hE : E ∈ M.interfaceEdges) :
    ∑ T : Cell, (if E ∈ M.mesh.cellFaces T then M.orient T E else 0) = 0 :=
  M.orient_interior_opp E (M.interfaceEdges_subset_interior hE)

/-- Every incident cell-edge orientation takes values in $\{-1, 1\}$. -/
theorem orient_eq_one_or_neg_one {T : Cell} {E : Edge} (hE : E ∈ M.mesh.cellFaces T) :
    M.orient T E = 1 ∨ M.orient T E = -1 := sq_eq_one_iff.mp (M.orient_sq T E hE)

end InterfaceCompatibleMesh

/-- Canonical two-cell interface-compatible mesh on `Fin 2` cells and `Fin 3` edges, where cell `0`
is internal, cell `1` is external, and edge `1` is the single interface edge separating them. -/
noncomputable def twoCellInterfaceMesh : InterfaceCompatibleMesh (Fin 2) (Fin 3) where
  mesh := HybridHighOrder.uniformIntervalMesh 2 (by norm_num)
  isInternalCell T := decide (T = 0)
  interfaceEdges := {1}
  interfaceEdges_subset_interior := by
    intro E hE
    fin_cases E <;> simp [HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff] at hE ⊢
  orient T E := if E = T.castSucc then -1 else 1
  orient_sq T E _ := by split_ifs <;> norm_num
  orient_interior_opp E hE := by
    fin_cases E <;> simp [HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff,
      HybridHighOrder.cellFaces_uniformIntervalMesh] at hE ⊢

/-! ### 2. Discrete HHO Velocity and Pressure Spaces -/

section DiscreteSpaces

variable {Cell Edge : Type*}

/-- Global HHO discrete velocity space
$\underline{U}_h^k = \prod_{T \in \mathcal{T}_h} \underline{U}_{T,c}^k \times
\prod_{E \in \mathcal{E}_h} \underline{U}_{E,f}^k$ pairing cell and edge degrees of freedom. -/
abbrev HHOVelocitySpace (V_T : Cell → Type*) (V_E : Edge → Type*) :=
  (∀ T, V_T T) × (∀ E, V_E E)

/-- Local HHO velocity space $\underline{U}_T^k$ attached to cell $T$ and its boundary edges
$\mathcal{E}_T$. -/
abbrev LocalVelocitySpace [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge]
    (M : InterfaceCompatibleMesh Cell Edge) (V_T : Cell → Type*) (V_E : Edge → Type*)
    (T : Cell) := V_T T × (∀ e : M.mesh.cellFaces T, V_E e.1)

section VelocitySpaces

variable [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge]
  {V_T : Cell → Type*} {V_E : Edge → Type*} (M : InterfaceCompatibleMesh Cell Edge)

/-- Local restriction $\underline{w}_T = (w_T, (w_E)_{E \in \mathcal{E}_T})$ of a global discrete
velocity field $\underline{w}_h \in \underline{U}_h^k$ to cell $T$ and its incident edges. -/
@[expose] def localVelocityRestrict (T : Cell) (u : HHOVelocitySpace V_T V_E) :
    LocalVelocitySpace M V_T V_E T := (u.1 T, fun e ↦ u.2 e.1)

theorem localVelocityRestrict_def (T : Cell) (u : HHOVelocitySpace V_T V_E) :
    localVelocityRestrict M T u = (u.1 T, fun e : M.mesh.cellFaces T ↦ u.2 e.1) := rfl

@[simp, grind =]
theorem localVelocityRestrict_fst (T : Cell) (u : HHOVelocitySpace V_T V_E) :
    (localVelocityRestrict M T u).1 = u.1 T := rfl

@[simp, grind =]
theorem localVelocityRestrict_snd (T : Cell) (u : HHOVelocitySpace V_T V_E)
    (e : M.mesh.cellFaces T) : (localVelocityRestrict M T u).2 e = u.2 e.1 := rfl

/-- Linear map packaging `localVelocityRestrict M T` on real vector spaces. -/
@[expose] def localVelocityRestrictLM [∀ T, AddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
    [∀ E, AddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)] (T : Cell) :
    HHOVelocitySpace V_T V_E →ₗ[ℝ] LocalVelocitySpace M V_T V_E T where
  toFun := localVelocityRestrict M T; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =]
theorem localVelocityRestrictLM_apply [∀ T, AddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
    [∀ E, AddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)]
    (T : Cell) (u : HHOVelocitySpace V_T V_E) :
    localVelocityRestrictLM M T u = localVelocityRestrict M T u := rfl

/-- Homogeneous Dirichlet boundary predicate defining the subspace
$\underline{U}_{h,0}^k = \{\underline{v}_h \in \underline{U}_h^k : v_E = 0 \ \forall E \subset
\partial\Omega\}$. -/
@[expose] def IsZeroBoundaryVelocity [∀ E, Zero (V_E E)] (u : HHOVelocitySpace V_T V_E) : Prop :=
  ∀ E ∈ M.mesh.boundaryFaces, u.2 E = 0

theorem isZeroBoundaryVelocity_def [∀ E, Zero (V_E E)] (u : HHOVelocitySpace V_T V_E) :
    IsZeroBoundaryVelocity M u = (∀ E ∈ M.mesh.boundaryFaces, u.2 E = 0) := rfl

@[simp, grind =]
theorem isZeroBoundaryVelocity_iff [∀ E, Zero (V_E E)] {u : HHOVelocitySpace V_T V_E} :
    IsZeroBoundaryVelocity M u ↔ ∀ E ∈ M.mesh.boundaryFaces, u.2 E = 0 := Iff.rfl

/-- Submodule $\underline{U}_{h,0}^k \le \underline{U}_h^k$ of discrete velocity fields vanishing
on boundary edges. -/
def zeroBoundaryVelocitySubmodule (V_T : Cell → Type*) (V_E : Edge → Type*)
    [∀ T, AddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
    [∀ E, AddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)] :
    Submodule ℝ (HHOVelocitySpace V_T V_E) where
  carrier := {u | IsZeroBoundaryVelocity M u}
  zero_mem' _ _ := rfl
  add_mem' hu hw E hE := by simp [hu E hE, hw E hE]
  smul_mem' _ _ hu E hE := by simp [hu E hE]

@[simp, grind =]
theorem mem_zeroBoundaryVelocitySubmodule_iff
    [∀ T, AddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
    [∀ E, AddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)] {u : HHOVelocitySpace V_T V_E} :
    u ∈ zeroBoundaryVelocitySubmodule M V_T V_E ↔ IsZeroBoundaryVelocity M u := Iff.rfl

end VelocitySpaces

section PressureSpaces

variable [Fintype Cell] {P_T : Cell → Type*}

/-- Zero-mean predicate defining the discrete pressure subspace
$P_{0,h}^k = \{q_h \in P_h^k : \int_\Omega q_h = 0\}$. -/
@[expose] def IsZeroMeanPressure (cellMean : ∀ T, P_T T → ℝ) (p : ∀ T, P_T T) : Prop :=
  ∑ T : Cell, cellMean T (p T) = 0

theorem isZeroMeanPressure_def (cellMean : ∀ T, P_T T → ℝ) (p : ∀ T, P_T T) :
    IsZeroMeanPressure cellMean p = (∑ T : Cell, cellMean T (p T) = 0) := rfl

@[simp, grind =]
theorem isZeroMeanPressure_iff (cellMean : ∀ T, P_T T → ℝ) {p : ∀ T, P_T T} :
    IsZeroMeanPressure cellMean p ↔ ∑ T : Cell, cellMean T (p T) = 0 := Iff.rfl

/-- Submodule $P_{0,h}^k \le \prod_{T \in \mathcal{T}_h} P_T$ of zero-mean discrete pressures. -/
def zeroMeanPressureSubmodule [∀ T, AddCommGroup (P_T T)] [∀ T, Module ℝ (P_T T)]
    (cellMean : ∀ T, P_T T →ₗ[ℝ] ℝ) : Submodule ℝ (∀ T, P_T T) where
  carrier := {p | IsZeroMeanPressure (fun T q ↦ cellMean T q) p}
  zero_mem' := by simp [IsZeroMeanPressure]
  add_mem' hp hq := by
    simp only [Set.mem_ofPred_eq, IsZeroMeanPressure, Pi.add_apply, map_add,
      Finset.sum_add_distrib] at hp hq ⊢; linarith
  smul_mem' _ _ hp := by
    simp only [Set.mem_ofPred_eq, IsZeroMeanPressure, Pi.smul_apply, map_smul, smul_eq_mul,
      ← Finset.mul_sum] at hp ⊢; rw [hp, mul_zero]

@[simp, grind =]
theorem mem_zeroMeanPressureSubmodule_iff
    [∀ T, AddCommGroup (P_T T)] [∀ T, Module ℝ (P_T T)]
    (cellMean : ∀ T, P_T T →ₗ[ℝ] ℝ) {p : ∀ T, P_T T} :
    p ∈ zeroMeanPressureSubmodule cellMean ↔
      IsZeroMeanPressure (fun T q ↦ cellMean T q) p := Iff.rfl

end PressureSpaces

end DiscreteSpaces

/-! ### 3. Local Velocity Reconstruction Operator $r_T^{k+1}$ -/

section LocalVelocityReconstruction

variable {U_loc P_rec : Type*} [AddCommGroup U_loc] [Module ℝ U_loc]
  [NormedAddCommGroup P_rec] [InnerProductSpace ℝ P_rec] [FiniteDimensional ℝ P_rec]

private abbrev constVecSubmodule (e_x e_y : P_rec) : Submodule ℝ P_rec :=
  Submodule.span ℝ {e_x, e_y}

private abbrev velSliceSpace (e_x e_y : P_rec) := WithLp 2 ((constVecSubmodule e_x e_y)ᗮ × ℝ)

private noncomputable def velSliceGradForm (gradInner : P_rec →ₗ[ℝ] P_rec →ₗ[ℝ] ℝ)
    (e_x e_y : P_rec) : velSliceSpace e_x e_y →ₗ[ℝ] velSliceSpace e_x e_y →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ gradInner (WithLp.ofLp u).1.1 (WithLp.ofLp v).1.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private noncomputable def velSliceConstSubmodule (e_x e_y : P_rec) :
    Submodule ℝ (velSliceSpace e_x e_y) := ℝ ∙ WithLp.toLp 2 (0, (1 : ℝ))

private def velSliceMean (e_x e_y : P_rec) : velSliceSpace e_x e_y →ₗ[ℝ] ℝ where
  toFun u := (WithLp.ofLp u).2; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [FiniteDimensional ℝ P_rec] in
private lemma isGradForm_velSliceGradForm {gradInner : P_rec →ₗ[ℝ] P_rec →ₗ[ℝ] ℝ}
    {e_x e_y : P_rec} (hGrad : HybridHighOrder.IsGradForm gradInner (constVecSubmodule e_x e_y)) :
    HybridHighOrder.IsGradForm (velSliceGradForm gradInner e_x e_y)
      (velSliceConstSubmodule e_x e_y) := by
  rcases HybridHighOrder.isGradForm_iff.mp hGrad with ⟨hSymm, ⟨M, hBnd⟩, _, ⟨γ, hγ, hCoer⟩⟩
  rw [HybridHighOrder.isGradForm_iff]
  refine ⟨fun u v ↦ hSymm _ _, ⟨max M 0, fun u v ↦ ?_⟩, ?_, ⟨γ, hγ, fun u hu ↦ ?_⟩⟩
  · have hu1 : ‖(WithLp.ofLp u).1.1‖ ≤ ‖u‖ := by
      have hsq : ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 u
      change ‖(WithLp.ofLp u).1‖ ≤ ‖u‖
      nlinarith [norm_nonneg u, norm_nonneg (WithLp.ofLp u).1, sq_nonneg ‖(WithLp.ofLp u).2‖]
    have hv1 : ‖(WithLp.ofLp v).1.1‖ ≤ ‖v‖ := by
      have hsq : ‖v‖ ^ 2 = ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 v
      change ‖(WithLp.ofLp v).1‖ ≤ ‖v‖
      nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).1, sq_nonneg ‖(WithLp.ofLp v).2‖]
    calc |velSliceGradForm gradInner e_x e_y u v|
        ≤ M * ‖(WithLp.ofLp u).1.1‖ * ‖(WithLp.ofLp v).1.1‖ := hBnd _ _
      _ ≤ max M 0 * ‖(WithLp.ofLp u).1.1‖ * ‖(WithLp.ofLp v).1.1‖ := by
          gcongr; exact le_max_left M 0
      _ ≤ max M 0 * ‖u‖ * ‖v‖ := by gcongr
  · intro c hc _; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc; simp [velSliceGradForm]
  · have hu2 : (WithLp.ofLp u).2 = 0 := by
      have h0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self
          (WithLp.toLp 2 ((0 : (constVecSubmodule e_x e_y)ᗮ), (1 : ℝ)))) hu
      simpa [WithLp.prod_inner_apply] using h0
    have hnu : ‖u‖ = ‖(WithLp.ofLp u).1‖ := by
      have hsq : ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2
        rw [hu2]; simp
      nlinarith [norm_nonneg u, norm_nonneg (WithLp.ofLp u).1]
    simpa [velSliceGradForm, hnu] using hCoer (WithLp.ofLp u).1.1 (WithLp.ofLp u).1.2

private noncomputable def velSliceRhs (e_x e_y : P_rec) (rhs : U_loc →ₗ[ℝ] StrongDual ℝ P_rec) :
    (U_loc × Unit) →ₗ[ℝ] StrongDual ℝ (velSliceSpace e_x e_y) where
  toFun v :=
    { toFun := fun w ↦ rhs v.1 (WithLp.ofLp w).1.1
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      cont := (rhs v.1).continuous.comp
        (Submodule.subtypeL _ |>.continuous.comp
          ((ContinuousLinearMap.fst ℝ (constVecSubmodule e_x e_y)ᗮ ℝ).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ
              (constVecSubmodule e_x e_y)ᗮ ℝ).toContinuousLinearMap).continuous) }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Mean-zero component of the local velocity reconstruction in `(span {e_x, e_y})ᗮ`, constructed
directly via `HybridHighOrder.localPotentialRecon`. -/
noncomputable def localVelocityReconMeanZero
    {gradInner : P_rec →ₗ[ℝ] P_rec →ₗ[ℝ] ℝ} {e_x e_y : P_rec}
    (hGrad : HybridHighOrder.IsGradForm gradInner (Submodule.span ℝ {e_x, e_y}))
    (rhs : U_loc →ₗ[ℝ] StrongDual ℝ P_rec) : U_loc →ₗ[ℝ] (Submodule.span ℝ {e_x, e_y})ᗮ where
  toFun u_T :=
    (WithLp.ofLp (HybridHighOrder.localPotentialRecon (isGradForm_velSliceGradForm hGrad)
      (velSliceMean e_x e_y) (WithLp.toLp 2 (0, (1 : ℝ)))
      (0 : U_loc →ₗ[ℝ] ℝ) (velSliceRhs e_x e_y rhs) (u_T, ()))).1
  map_add' u v := congrArg (fun z ↦ (WithLp.ofLp z).1)
    (map_add (HybridHighOrder.localPotentialRecon (isGradForm_velSliceGradForm hGrad)
      (velSliceMean e_x e_y) (WithLp.toLp 2 (0, (1 : ℝ)))
      (0 : U_loc →ₗ[ℝ] ℝ) (velSliceRhs e_x e_y rhs)) (u, ()) (v, ()))
  map_smul' c u := congrArg (fun z ↦ (WithLp.ofLp z).1)
    (map_smul (HybridHighOrder.localPotentialRecon (isGradForm_velSliceGradForm hGrad)
      (velSliceMean e_x e_y) (WithLp.toLp 2 (0, (1 : ℝ)))
      (0 : U_loc →ₗ[ℝ] ℝ) (velSliceRhs e_x e_y rhs)) c (u, ()))

section ReconAPI

variable {gradInner : P_rec →ₗ[ℝ] P_rec →ₗ[ℝ] ℝ} {e_x e_y : P_rec}
  (hGrad : HybridHighOrder.IsGradForm gradInner (Submodule.span ℝ {e_x, e_y}))
  (mean : P_rec →ₗ[ℝ] ℝ × ℝ) (cellMean : U_loc →ₗ[ℝ] ℝ × ℝ)
  (rhs : U_loc →ₗ[ℝ] StrongDual ℝ P_rec)

/-- **Local HHO velocity reconstruction operator**
$r_T^{k+1} : \underline{U}_T^k \to \mathcal{P}^{k+1}(T, \mathbb{R}^2)$, combining the unique
mean-zero variational reconstruction in $(\mathrm{span}\{e_x, e_y\})^\perp$ (via
`HybridHighOrder.localPotentialRecon`) with the two-component cell mean closure
$\frac{1}{|T|}\int_T r_T^{k+1}(\underline{u}_T) = \frac{1}{|T|}\int_T u_T$. -/
@[expose] noncomputable def localVelocityRecon : U_loc →ₗ[ℝ] P_rec where
  toFun u_T :=
    let u0 := (localVelocityReconMeanZero hGrad rhs u_T : P_rec)
    u0 + ((cellMean u_T).1 - (mean u0).1) • e_x + ((cellMean u_T).2 - (mean u0).2) • e_y
  map_add' u v := by simp only [map_add, Submodule.coe_add, Prod.fst_add, Prod.snd_add]; module
  map_smul' c u := by
    simp only [map_smul, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply]; module

theorem localVelocityRecon_def (u_T : U_loc) :
    localVelocityRecon hGrad mean cellMean rhs u_T =
      (localVelocityReconMeanZero hGrad rhs u_T : P_rec) +
        ((cellMean u_T).1 - (mean (localVelocityReconMeanZero hGrad rhs u_T : P_rec)).1) • e_x +
        ((cellMean u_T).2 - (mean (localVelocityReconMeanZero hGrad rhs u_T : P_rec)).2) • e_y :=
  rfl

/-- Mean preservation: `mean (localVelocityRecon ... u_T) = cellMean u_T`. -/
@[simp, grind =]
theorem mean_localVelocityRecon (hex : mean e_x = (1, 0)) (hey : mean e_y = (0, 1))
    (u_T : U_loc) : mean (localVelocityRecon hGrad mean cellMean rhs u_T) = cellMean u_T := by
  rw [localVelocityRecon_def]
  simp only [map_add, map_smul, hex, hey, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
  ext <;> simp

/-- Variational identity on the mean-zero subspace `(span {e_x, e_y})ᗮ`. -/
theorem gradInner_localVelocityRecon_mem_orthogonal (u_T : U_loc)
    {w : P_rec} (hw : w ∈ (Submodule.span ℝ {e_x, e_y})ᗮ) :
    gradInner (localVelocityRecon hGrad mean cellMean rhs u_T) w = rhs u_T w := by
  have hexMem : e_x ∈ Submodule.span ℝ ({e_x, e_y} : Set P_rec) := Submodule.subset_span (by simp)
  have heyMem : e_y ∈ Submodule.span ℝ ({e_x, e_y} : Set P_rec) := Submodule.subset_span (by simp)
  rw [localVelocityRecon_def, map_add, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    hGrad.apply_left_eq_zero hexMem w, hGrad.apply_left_eq_zero heyMem w,
    smul_zero, smul_zero, add_zero, add_zero]
  have hslice := HybridHighOrder.gradForm_localPotentialRecon
    (isGradForm_velSliceGradForm hGrad) (velSliceMean e_x e_y) rfl
    (0 : U_loc →ₗ[ℝ] ℝ) (velSliceRhs e_x e_y rhs)
    (fun _ c hc ↦ by obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc; simp [velSliceRhs])
    (u_T, ()) (WithLp.toLp 2 (⟨w, hw⟩, 0))
  simpa [velSliceGradForm, velSliceRhs, localVelocityReconMeanZero] using hslice

include hGrad in
/-- **Existence and uniqueness** of the local velocity reconstruction $r_T^{k+1}(\underline{u}_T)$
solving the discrete gradient problem on `P_rec0 = (span {e_x, e_y})ᗮ` with cell-mean closure. -/
theorem existsUnique_localVelocityRecon (hex : mean e_x = (1, 0)) (hey : mean e_y = (0, 1))
    (u_T : U_loc) :
    ∃! r : P_rec,
      (∀ w ∈ (Submodule.span ℝ ({e_x, e_y} : Set P_rec))ᗮ, gradInner r w = rhs u_T w) ∧
        mean r = cellMean u_T := by
  refine ⟨localVelocityRecon hGrad mean cellMean rhs u_T,
    ⟨fun w hw ↦ gradInner_localVelocityRecon_mem_orthogonal hGrad mean cellMean rhs u_T hw,
      mean_localVelocityRecon hGrad mean cellMean rhs hex hey u_T⟩,
    fun q ⟨hqGrad, hqMean⟩ ↦ ?_⟩
  set r := localVelocityRecon hGrad mean cellMean rhs u_T
  set C := Submodule.span ℝ ({e_x, e_y} : Set P_rec)
  have hAll (w : P_rec) : gradInner (q - r) w = 0 := by
    have hwC : C.starProjection w ∈ C := Submodule.starProjection_apply_mem C w
    have hwO : w - C.starProjection w ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal w
    nth_rw 1 [show w = C.starProjection w + (w - C.starProjection w) by simp]
    rw [map_add, hGrad.apply_right_eq_zero _ hwC, zero_add,
      map_sub gradInner q r, LinearMap.sub_apply, hqGrad _ hwO,
      gradInner_localVelocityRecon_mem_orthogonal hGrad mean cellMean rhs u_T hwO, sub_self]
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hGrad.mem_of_forall_eq_zero hAll)
  have hm0 : mean (q - r) = 0 := by
    rw [map_sub, hqMean, mean_localVelocityRecon hGrad mean cellMean rhs hex hey u_T, sub_self]
  rw [← hab, map_add, map_smul, map_smul, hex, hey] at hm0
  have ha : a = 0 := by simpa using congrArg Prod.fst hm0
  have hb : b = 0 := by simpa using congrArg Prod.snd hm0
  rw [ha, hb, zero_smul, zero_smul, add_zero] at hab; exact sub_eq_zero.mp hab.symm

/-- **Polynomial consistency / exactness**: $r_T^{k+1}(\underline{I}_T^k w) = w$ for every
$w \in \mathcal{P}^{k+1}(T, \mathbb{R}^2)$ when `rhs (I_T w) w' = gradInner w w'` and
`cellMean (I_T w) = mean w`. -/
theorem localVelocityRecon_proj_eq (hex : mean e_x = (1, 0)) (hey : mean e_y = (0, 1))
    (I_T : P_rec →ₗ[ℝ] U_loc)
    (hRhs : ∀ w w' : P_rec, rhs (I_T w) w' = gradInner w w')
    (hMean : ∀ w : P_rec, cellMean (I_T w) = mean w) (w : P_rec) :
    localVelocityRecon hGrad mean cellMean rhs (I_T w) = w :=
  (existsUnique_localVelocityRecon hGrad mean cellMean rhs hex hey (I_T w)).unique
    ⟨fun _ hw' ↦ gradInner_localVelocityRecon_mem_orthogonal hGrad mean cellMean rhs (I_T w) hw',
      mean_localVelocityRecon hGrad mean cellMean rhs hex hey (I_T w)⟩
    ⟨fun w' _ ↦ (hRhs w w').symm, (hMean w).symm⟩

end ReconAPI

end LocalVelocityReconstruction

/-! ### 4. Discrete Interface Stokes Bilinear Forms $a_h, b_h$ & Saddle-Point System -/

section DiscreteStokesSystem

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge]
  {V_T : Cell → Type*} {V_E : Edge → Type*} {P_T P_rec : Cell → Type*}
  [∀ T, AddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
  [∀ E, AddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)]
  [∀ T, AddCommGroup (P_T T)] [∀ T, Module ℝ (P_T T)]
  [∀ T, AddCommGroup (P_rec T)] [∀ T, Module ℝ (P_rec T)]

section BilinearForms

variable (M : InterfaceCompatibleMesh Cell Edge) (μ : Cell → ℝ)
  (gradSymmInner : ∀ T, P_rec T →ₗ[ℝ] P_rec T →ₗ[ℝ] ℝ)
  (r_T : ∀ T, LocalVelocitySpace M V_T V_E T →ₗ[ℝ] P_rec T)
  (s_T : ∀ T, LocalVelocitySpace M V_T V_E T →ₗ[ℝ] LocalVelocitySpace M V_T V_E T →ₗ[ℝ] ℝ)

/-- Discrete viscous bilinear form
$a_h : \underline{U}_h^k \times \underline{U}_h^k \to \mathbb{R}$ summing cellwise
$(\mu_T \nabla_s r_T^{k+1}(\underline{u}_T), \nabla_s r_T^{k+1}(\underline{w}_T))_T +
s_T(\underline{u}_T, \underline{w}_T)$. -/
@[expose] def hhoStokesBilinA :
    HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ ∑ T : Cell,
      (μ T * gradSymmInner T (r_T T (localVelocityRestrict M T u))
          (r_T T (localVelocityRestrict M T w)) +
        s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T w)))
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [← localVelocityRestrictLM_apply, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [← localVelocityRestrictLM_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [← localVelocityRestrictLM_apply, map_add]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [← localVelocityRestrictLM_apply, map_smul, smul_eq_mul]; ring)

theorem hhoStokesBilinA_def (u w : HHOVelocitySpace V_T V_E) :
    hhoStokesBilinA M μ gradSymmInner r_T s_T u w =
      ∑ T : Cell,
        (μ T * gradSymmInner T (r_T T (localVelocityRestrict M T u))
            (r_T T (localVelocityRestrict M T w)) +
          s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T w)) := rfl

@[simp, grind =]
theorem hhoStokesBilinA_apply (u w : HHOVelocitySpace V_T V_E) :
    hhoStokesBilinA M μ gradSymmInner r_T s_T u w =
      ∑ T : Cell,
        (μ T * gradSymmInner T (r_T T (localVelocityRestrict M T u))
            (r_T T (localVelocityRestrict M T w)) +
          s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T w)) := rfl

/-- Symmetry of `hhoStokesBilinA` when `gradSymmInner` and `s_T` are symmetric. -/
theorem hhoStokesBilinA_symm
    (hGradSymm : ∀ T (p q : P_rec T), gradSymmInner T p q = gradSymmInner T q p)
    (hStabSymm : ∀ T v w, s_T T v w = s_T T w v) (u w : HHOVelocitySpace V_T V_E) :
    hhoStokesBilinA M μ gradSymmInner r_T s_T u w =
      hhoStokesBilinA M μ gradSymmInner r_T s_T w u := by
  rw [hhoStokesBilinA_def, hhoStokesBilinA_def]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [hGradSymm T, hStabSymm T]

/-- Positive semidefiniteness of `hhoStokesBilinA` for nonnegative viscosity and PSD local forms. -/
theorem hhoStokesBilinA_self_nonneg
    (hμ : ∀ T, 0 ≤ μ T) (hGradNonneg : ∀ T (p : P_rec T), 0 ≤ gradSymmInner T p p)
    (hStabNonneg : ∀ T v, 0 ≤ s_T T v v) (u : HHOVelocitySpace V_T V_E) :
    0 ≤ hhoStokesBilinA M μ gradSymmInner r_T s_T u u := by
  rw [hhoStokesBilinA_def]
  exact Finset.sum_nonneg fun T _ ↦
    add_nonneg (mul_nonneg (hμ T) (hGradNonneg T _)) (hStabNonneg T _)

end BilinearForms

section CouplingAndSaddlePoint

variable (M : InterfaceCompatibleMesh Cell Edge)
  (cellDivPairing : ∀ T, V_T T →ₗ[ℝ] P_T T →ₗ[ℝ] ℝ)
  (edgeFluxPairing : ∀ T E, V_E E →ₗ[ℝ] P_T T →ₗ[ℝ] ℝ)

/-- Discrete velocity-pressure coupling bilinear form
$b_h : \underline{U}_h^k \times P_h^k \to \mathbb{R}$ summing
$-\{ (w_T, \nabla q_T)_T - \sum_{E \in \mathcal{E}_T} \omega_{TE} (w_E \cdot n_{TE}, q_T)_E \}$. -/
@[expose] def hhoStokesBilinB :
    HHOVelocitySpace V_T V_E →ₗ[ℝ] (∀ T, P_T T) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun w q ↦ ∑ T : Cell,
      -(cellDivPairing T (w.1 T) (q T) -
        ∑ E ∈ M.mesh.cellFaces T, M.orient T E * edgeFluxPairing T E (w.2 E) (q T)))
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply,
        mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_left_comm]
      rw [← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun T _ ↦ ?_
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
      rw [← Finset.mul_sum]; ring)

theorem hhoStokesBilinB_def (w : HHOVelocitySpace V_T V_E) (q : ∀ T, P_T T) :
    hhoStokesBilinB M cellDivPairing edgeFluxPairing w q =
      ∑ T : Cell,
        -(cellDivPairing T (w.1 T) (q T) -
          ∑ E ∈ M.mesh.cellFaces T, M.orient T E * edgeFluxPairing T E (w.2 E) (q T)) := rfl

@[simp, grind =]
theorem hhoStokesBilinB_apply (w : HHOVelocitySpace V_T V_E) (q : ∀ T, P_T T) :
    hhoStokesBilinB M cellDivPairing edgeFluxPairing w q =
      ∑ T : Cell,
        -(cellDivPairing T (w.1 T) (q T) -
          ∑ E ∈ M.mesh.cellFaces T, M.orient T E * edgeFluxPairing T E (w.2 E) (q T)) := rfl

/-- **Pressure-constant compatibility**: if `q_h` is globally constant and
`w_h ∈ \underline{U}_{h,0}^k`, then $b_h(\underline{w}_h, q_h) = 0$ by interior-edge orientation
cancellation. -/
theorem hhoStokesBilinB_eq_zero_of_const_pressure
    {w : HHOVelocitySpace V_T V_E} (hw : IsZeroBoundaryVelocity M w)
    {q : ∀ T, P_T T} (hGradZero : ∀ T, cellDivPairing T (w.1 T) (q T) = 0)
    {edgeConstFlux : ∀ E, V_E E → ℝ}
    (hEdgeConst : ∀ T, ∀ E ∈ M.mesh.cellFaces T,
      edgeFluxPairing T E (w.2 E) (q T) = edgeConstFlux E (w.2 E)) :
    hhoStokesBilinB M cellDivPairing edgeFluxPairing w q = 0 := by
  rw [hhoStokesBilinB_def]
  have hcell (T : Cell) :
      -(cellDivPairing T (w.1 T) (q T) -
        ∑ E ∈ M.mesh.cellFaces T, M.orient T E * edgeFluxPairing T E (w.2 E) (q T)) =
      ∑ E : Edge,
        (if E ∈ M.mesh.cellFaces T then M.orient T E else 0) * edgeConstFlux E (w.2 E) := by
    rw [hGradZero T, zero_sub, neg_neg]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter (s := Finset.univ),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr (Eq.refl (M.mesh.cellFaces T)) fun E hE ↦ by rw [hEdgeConst T E hE]
  simp_rw [hcell]
  rw [Finset.sum_comm, ← M.mesh.interiorFaces_union_boundaryFaces,
    Finset.sum_union M.mesh.disjoint_interiorFaces_boundaryFaces]
  have hInt : ∑ E ∈ M.mesh.interiorFaces,
      ∑ T : Cell,
        (if E ∈ M.mesh.cellFaces T then M.orient T E else 0) * edgeConstFlux E (w.2 E) = 0 := by
    refine Finset.sum_eq_zero fun E hE ↦ ?_
    rw [← Finset.sum_mul, M.orient_interior_opp E hE, zero_mul]
  have hBdry : ∑ E ∈ M.mesh.boundaryFaces,
      ∑ T : Cell,
        (if E ∈ M.mesh.cellFaces T then M.orient T E else 0) * edgeConstFlux E (w.2 E) = 0 := by
    refine Finset.sum_eq_zero fun E hE ↦ Finset.sum_eq_zero fun T _ ↦ ?_
    split_ifs with hTE
    · rw [← hEdgeConst T E hTE, hw E hE, map_zero, LinearMap.zero_apply, mul_zero]
    · exact zero_mul _
  rw [hInt, hBdry, add_zero]

/-- **Zero-mean pressure test equivalence**: for any $\underline{v}_h \in \underline{U}_{h,0}^k$,
$b_h(\underline{v}_h, q_h) = 0$ for all $q_h \in P_h^k$ if and only if
$b_h(\underline{v}_h, q_h) = 0$ for all $q_h \in P_{0,h}^k$. -/
theorem forall_hhoStokesBilinB_eq_zero_iff_zeroMean
    (cellMean : ∀ T, P_T T →ₗ[ℝ] ℝ) (oneP : ∀ T, P_T T)
    (hTotalMeasure : ∑ T : Cell, cellMean T (oneP T) ≠ 0)
    (hOneDiv : ∀ T (u : V_T T), cellDivPairing T u (oneP T) = 0)
    (edgeConstFlux : ∀ E, V_E E →ₗ[ℝ] ℝ)
    (hOneEdge : ∀ T E (u_E : V_E E), edgeFluxPairing T E u_E (oneP T) = edgeConstFlux E u_E)
    {v : HHOVelocitySpace V_T V_E} (hv : IsZeroBoundaryVelocity M v) :
    (∀ q : ∀ T, P_T T, hhoStokesBilinB M cellDivPairing edgeFluxPairing v q = 0) ↔
      (∀ q : ∀ T, P_T T, IsZeroMeanPressure (fun T p ↦ cellMean T p) q →
        hhoStokesBilinB M cellDivPairing edgeFluxPairing v q = 0) := by
  refine ⟨fun h q _ ↦ h q, fun h0 q ↦ ?_⟩
  let qBar : ℝ := (∑ T : Cell, cellMean T (q T)) / (∑ T : Cell, cellMean T (oneP T))
  let qConst : ∀ T, P_T T := fun T ↦ qBar • oneP T
  let q0 : ∀ T, P_T T := q - qConst
  have hq0Mean : IsZeroMeanPressure (fun T p ↦ cellMean T p) q0 := by
    rw [isZeroMeanPressure_iff]
    simp only [q0, qConst, Pi.sub_apply, map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, qBar]
    rw [div_mul_cancel₀ _ hTotalMeasure, sub_self]
  have hConstB : hhoStokesBilinB M cellDivPairing edgeFluxPairing v qConst = 0 :=
    hhoStokesBilinB_eq_zero_of_const_pressure M cellDivPairing edgeFluxPairing hv
      (fun T ↦ by simp [qConst, hOneDiv T])
      (edgeConstFlux := fun E u_E ↦ qBar * edgeConstFlux E u_E)
      (fun T E _ ↦ by simp [qConst, hOneEdge T E])
  rw [(sub_add_cancel q qConst).symm, map_add, h0 q0 hq0Mean, hConstB, add_zero]

end CouplingAndSaddlePoint

section SaddlePointSolutions

variable {F_E : Edge → Type*} [∀ E, AddCommGroup (F_E E)] [∀ E, Module ℝ (F_E E)]
  (M : InterfaceCompatibleMesh Cell Edge) (cellMean : ∀ T, P_T T → ℝ)
  (a_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ)
  (b_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] (∀ T, P_T T) →ₗ[ℝ] ℝ)
  (edgeForcePairing : ∀ E, F_E E →ₗ[ℝ] V_E E →ₗ[ℝ] ℝ) (f_Γ : ∀ E, F_E E)

/-- Discrete interface Stokes saddle-point solution predicate:
$(\underline{v}_h, p_h) \in \underline{U}_{h,0}^k \times P_{0,h}^k$ satisfies
$a_h(\underline{v}_h, \underline{w}_h) + b_h(\underline{w}_h, p_h) =
-\sum_{E \in \mathcal{E}_\Gamma} (f_\Gamma, w_E)_E$
for all $\underline{w}_h \in \underline{U}_{h,0}^k$ and $b_h(\underline{v}_h, q_h) = 0$ for all
$q_h \in P_h^k$. -/
@[expose] def IsDiscreteInterfaceStokesSol
    (v_h : HHOVelocitySpace V_T V_E) (p_h : ∀ T, P_T T) : Prop :=
  IsZeroBoundaryVelocity M v_h ∧ IsZeroMeanPressure cellMean p_h ∧
    (∀ w_h : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M w_h →
      a_h v_h w_h + b_h w_h p_h =
        -∑ E ∈ M.interfaceEdges, edgeForcePairing E (f_Γ E) (w_h.2 E)) ∧
    (∀ q_h : ∀ T, P_T T, b_h v_h q_h = 0)

theorem isDiscreteInterfaceStokesSol_def
    (v_h : HHOVelocitySpace V_T V_E) (p_h : ∀ T, P_T T) :
    IsDiscreteInterfaceStokesSol M cellMean a_h b_h edgeForcePairing f_Γ v_h p_h =
      (IsZeroBoundaryVelocity M v_h ∧ IsZeroMeanPressure cellMean p_h ∧
        (∀ w_h : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M w_h →
          a_h v_h w_h + b_h w_h p_h =
            -∑ E ∈ M.interfaceEdges, edgeForcePairing E (f_Γ E) (w_h.2 E)) ∧
        (∀ q_h : ∀ T, P_T T, b_h v_h q_h = 0)) := rfl

@[simp, grind =]
theorem isDiscreteInterfaceStokesSol_iff
    {v_h : HHOVelocitySpace V_T V_E} {p_h : ∀ T, P_T T} :
    IsDiscreteInterfaceStokesSol M cellMean a_h b_h edgeForcePairing f_Γ v_h p_h ↔
      IsZeroBoundaryVelocity M v_h ∧ IsZeroMeanPressure cellMean p_h ∧
        (∀ w_h : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M w_h →
          a_h v_h w_h + b_h w_h p_h =
            -∑ E ∈ M.interfaceEdges, edgeForcePairing E (f_Γ E) (w_h.2 E)) ∧
        (∀ q_h : ∀ T, P_T T, b_h v_h q_h = 0) := Iff.rfl

/-- **Discrete energy identity**: any discrete interface Stokes solution $(\underline{v}_h, p_h)$
satisfies
$a_h(\underline{v}_h, \underline{v}_h) = -\sum_{E \in \mathcal{E}_\Gamma} (f_\Gamma, v_E)_E$. -/
theorem discrete_stokes_energy_identity
    {v_h : HHOVelocitySpace V_T V_E} {p_h : ∀ T, P_T T}
    (hSol : IsDiscreteInterfaceStokesSol M cellMean a_h b_h edgeForcePairing f_Γ v_h p_h) :
    a_h v_h v_h = -∑ E ∈ M.interfaceEdges, edgeForcePairing E (f_Γ E) (v_h.2 E) := by
  have hmom := hSol.2.2.1 v_h hSol.1; rw [hSol.2.2.2 p_h, add_zero] at hmom; exact hmom

end SaddlePointSolutions

section JumpPenaltyDef

variable {J_E : Edge → Type*} [∀ E, SeminormedAddCommGroup (J_E E)]
  [∀ E, InnerProductSpace ℝ (J_E E)]
  (M : InterfaceCompatibleMesh Cell Edge)
  (a_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ)
  (jumpOp : ∀ E, HHOVelocitySpace V_T V_E →ₗ[ℝ] J_E E) (γ : ℝ)

/-- Symmetric interior-edge jump-penalized bilinear form
$a_{h,\gamma}(\underline{u}_h, \underline{w}_h) = a_h(\underline{u}_h, \underline{w}_h) +
\gamma \sum_{E \in \mathcal{E}_h} \langle [\![r(\underline{u}_h)]\!]_E,
[\![r(\underline{w}_h)]\!]_E \rangle_E$ used to stabilize the lowest-order $k = 0$ scheme. -/
@[expose] def jumpPenalizedStokesBilinA :
    HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ :=
  a_h + γ • LinearMap.mk₂ ℝ
    (fun u w ↦ ∑ E ∈ M.mesh.interiorFaces, ⟪jumpOp E u, jumpOp E w⟫_ℝ)
    (fun _ _ _ ↦ by simp [inner_add_left, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [real_inner_smul_left, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [inner_add_right, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [real_inner_smul_right, Finset.mul_sum])

theorem jumpPenalizedStokesBilinA_def (u w : HHOVelocitySpace V_T V_E) :
    jumpPenalizedStokesBilinA M a_h jumpOp γ u w =
      a_h u w + γ * ∑ E ∈ M.mesh.interiorFaces, ⟪jumpOp E u, jumpOp E w⟫_ℝ := rfl

@[simp, grind =]
theorem jumpPenalizedStokesBilinA_apply (u w : HHOVelocitySpace V_T V_E) :
    jumpPenalizedStokesBilinA M a_h jumpOp γ u w =
      a_h u w + γ * ∑ E ∈ M.mesh.interiorFaces, ⟪jumpOp E u, jumpOp E w⟫_ℝ := rfl

end JumpPenaltyDef

end DiscreteStokesSystem

/-! ### 5. Coercivity, Uniqueness, Static Condensation & $k = 0$ Jump Stabilization -/

section NormedStokes

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] [DecidableEq Cell] [DecidableEq Edge]
  {V_T : Cell → Type*} {V_E : Edge → Type*} {P_T P_rec : Cell → Type*}
  [∀ T, NormedAddCommGroup (V_T T)] [∀ T, Module ℝ (V_T T)]
  [∀ E, NormedAddCommGroup (V_E E)] [∀ E, Module ℝ (V_E E)]
  [∀ T, NormedAddCommGroup (P_T T)] [∀ T, Module ℝ (P_T T)]
  [∀ T, AddCommGroup (P_rec T)] [∀ T, Module ℝ (P_rec T)]

/-- Coercivity of `hhoStokesBilinA` on $\underline{U}_{h,0}^k$ from strictly positive cell
viscosities $\mu_T > 0$, positive-semidefinite local forms, and discrete Korn/Poincaré kernel
control. -/
theorem hhoStokesBilinA_coercive_of_kernel_control [Nonempty Cell]
    (M : InterfaceCompatibleMesh Cell Edge) (μ : Cell → ℝ)
    (gradSymmInner : ∀ T, P_rec T →ₗ[ℝ] P_rec T →ₗ[ℝ] ℝ)
    (r_T : ∀ T, LocalVelocitySpace M V_T V_E T →ₗ[ℝ] P_rec T)
    (s_T : ∀ T, LocalVelocitySpace M V_T V_E T →ₗ[ℝ] LocalVelocitySpace M V_T V_E T →ₗ[ℝ] ℝ)
    (hμ : ∀ T, 0 < μ T) (hGradNonneg : ∀ T (p : P_rec T), 0 ≤ gradSymmInner T p p)
    (hStabNonneg : ∀ T v, 0 ≤ s_T T v v) {c : ℝ} (hc : 0 < c)
    (hKernel : ∀ u : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M u →
      c * ‖u‖ ^ 2 ≤ ∑ T : Cell,
        (gradSymmInner T (r_T T (localVelocityRestrict M T u))
            (r_T T (localVelocityRestrict M T u)) +
          s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T u))) :
    ∃ α > 0, ∀ u : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M u →
      α * ‖u‖ ^ 2 ≤ hhoStokesBilinA M μ gradSymmInner r_T s_T u u := by
  set μMin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμMin : 0 < μMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun T _ ↦ hμ T
  set κ : ℝ := min 1 μMin
  refine ⟨κ * c, mul_pos (lt_min zero_lt_one hμMin) hc, fun u hu ↦ ?_⟩
  have hterm (T : Cell) :
      κ * (gradSymmInner T (r_T T (localVelocityRestrict M T u))
            (r_T T (localVelocityRestrict M T u)) +
          s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T u)) ≤
        μ T * gradSymmInner T (r_T T (localVelocityRestrict M T u))
            (r_T T (localVelocityRestrict M T u)) +
          s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T u) := by
    have hκμ : κ ≤ μ T := (min_le_right 1 μMin).trans (Finset.inf'_le μ (Finset.mem_univ T))
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hκμ (hGradNonneg T _))
      (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 μMin) (hStabNonneg T _))
  calc κ * c * ‖u‖ ^ 2 = κ * (c * ‖u‖ ^ 2) := by ring
    _ ≤ κ * ∑ T : Cell,
          (gradSymmInner T (r_T T (localVelocityRestrict M T u))
              (r_T T (localVelocityRestrict M T u)) +
            s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T u)) :=
        mul_le_mul_of_nonneg_left (hKernel u hu) (lt_min zero_lt_one hμMin).le
    _ = ∑ T : Cell, κ *
          (gradSymmInner T (r_T T (localVelocityRestrict M T u))
              (r_T T (localVelocityRestrict M T u)) +
            s_T T (localVelocityRestrict M T u) (localVelocityRestrict M T u)) :=
        Finset.mul_sum _ _ _
    _ ≤ hhoStokesBilinA M μ gradSymmInner r_T s_T u u := by
        rw [hhoStokesBilinA_def]; exact Finset.sum_le_sum fun T _ ↦ hterm T

/-- **Uniqueness of the discrete interface Stokes solution**: under coercivity of $a_h$ on the
discretely divergence-free velocity subspace and the discrete inf-sup condition on
$\underline{U}_{h,0}^k \times P_{0,h}^k$, the saddle-point solution
$(\underline{v}_h, p_h) \in \underline{U}_{h,0}^k \times P_{0,h}^k$ is unique. -/
theorem discrete_stokes_unique
    {F_E : Edge → Type*} [∀ E, AddCommGroup (F_E E)] [∀ E, Module ℝ (F_E E)]
    (M : InterfaceCompatibleMesh Cell Edge) (cellMeanLin : ∀ T, P_T T →ₗ[ℝ] ℝ)
    (a_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ)
    (b_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] (∀ T, P_T T) →ₗ[ℝ] ℝ)
    (edgeForcePairing : ∀ E, F_E E →ₗ[ℝ] V_E E →ₗ[ℝ] ℝ) (f_Γ : ∀ E, F_E E)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hCoer : ∀ u : HHOVelocitySpace V_T V_E,
      IsZeroBoundaryVelocity M u → (∀ q_h, b_h u q_h = 0) → α * ‖u‖ ^ 2 ≤ a_h u u)
    (hInfSup : ∀ q_h : ∀ T, P_T T,
      IsZeroMeanPressure (fun T q ↦ cellMeanLin T q) q_h →
        ∃ w_h : HHOVelocitySpace V_T V_E,
          IsZeroBoundaryVelocity M w_h ∧ ‖w_h‖ ≤ 1 ∧ β * ‖q_h‖ ≤ b_h w_h q_h)
    {v₁ v₂ : HHOVelocitySpace V_T V_E} {p₁ p₂ : ∀ T, P_T T}
    (hSol₁ : IsDiscreteInterfaceStokesSol M (fun T q ↦ cellMeanLin T q)
      a_h b_h edgeForcePairing f_Γ v₁ p₁)
    (hSol₂ : IsDiscreteInterfaceStokesSol M (fun T q ↦ cellMeanLin T q)
      a_h b_h edgeForcePairing f_Γ v₂ p₂) :
    v₁ = v₂ ∧ p₁ = p₂ := by
  set dv := v₁ - v₂; set dp := p₁ - p₂
  have hdvBdry : IsZeroBoundaryVelocity M dv := fun E hE ↦ by
    simp [dv, hSol₁.1 E hE, hSol₂.1 E hE]
  have h1m : ∑ T : Cell, cellMeanLin T (p₁ T) = 0 := hSol₁.2.1
  have h2m : ∑ T : Cell, cellMeanLin T (p₂ T) = 0 := hSol₂.2.1
  have hdpMean : IsZeroMeanPressure (fun T q ↦ cellMeanLin T q) dp := by
    rw [isZeroMeanPressure_iff]
    simp only [dp, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]; linarith
  have hmomDiff (w_h : HHOVelocitySpace V_T V_E) (hw : IsZeroBoundaryVelocity M w_h) :
      a_h dv w_h + b_h w_h dp = 0 := by
    have h1 := hSol₁.2.2.1 w_h hw; have h2 := hSol₂.2.2.1 w_h hw
    simp only [dv, dp, map_sub, LinearMap.sub_apply]; linarith
  have hdivDiff (q_h : ∀ T, P_T T) : b_h dv q_h = 0 := by
    simp [dv, map_sub, LinearMap.sub_apply, hSol₁.2.2.2 q_h, hSol₂.2.2.2 q_h]
  have ha0 : a_h dv dv = 0 := by
    have h := hmomDiff dv hdvBdry; rw [hdivDiff dp, add_zero] at h; exact h
  have hdv0 : dv = 0 := norm_eq_zero.mp <| by
    by_contra hne
    have hpos : 0 < ‖dv‖ := lt_of_le_of_ne (norm_nonneg dv) (Ne.symm hne)
    have hle : α * ‖dv‖ ^ 2 ≤ 0 := ha0 ▸ hCoer dv hdvBdry hdivDiff
    linarith [mul_pos hα (sq_pos_of_pos hpos)]
  have hb0 (w_h : HHOVelocitySpace V_T V_E) (hw : IsZeroBoundaryVelocity M w_h) :
      b_h w_h dp = 0 := by
    have h := hmomDiff w_h hw; rw [hdv0, map_zero, LinearMap.zero_apply, zero_add] at h; exact h
  obtain ⟨w_h, hwBdry, _, hSup⟩ := hInfSup dp hdpMean
  rw [hb0 w_h hwBdry] at hSup
  have hdp0 : dp = 0 := norm_eq_zero.mp <| by
    by_contra hne
    have hpos : 0 < ‖dp‖ := lt_of_le_of_ne (norm_nonneg dp) (Ne.symm hne)
    linarith [mul_pos hβ hpos]
  exact ⟨sub_eq_zero.mp hdv0, sub_eq_zero.mp hdp0⟩

/-- **Remark on $k = 0$ instability without jump stabilization**: when $k = 0$ so local
reconstructed gradients vanish (`gradSymmInner = 0`) and local stabilization vanishes (`s_T = 0`),
`hhoStokesBilinA` vanishes identically and fails coercivity on any nonzero velocity field. -/
theorem k0_unpenalized_stokesBilinA_not_coercive
    (M : InterfaceCompatibleMesh Cell Edge) (μ : Cell → ℝ)
    (r_T : ∀ T, LocalVelocitySpace M V_T V_E T →ₗ[ℝ] P_rec T)
    {v : HHOVelocitySpace V_T V_E} (hvBdry : IsZeroBoundaryVelocity M v) (hvNe : v ≠ 0) :
    ¬ ∃ α > 0, ∀ u : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M u →
      α * ‖u‖ ^ 2 ≤ hhoStokesBilinA M μ 0 r_T 0 u u := by
  rintro ⟨α, hα, hCoer⟩
  have hle := hCoer v hvBdry
  have h0 : hhoStokesBilinA M μ 0 r_T 0 v v = 0 := by
    rw [hhoStokesBilinA_apply]; exact Finset.sum_eq_zero fun T _ ↦ by simp
  rw [h0] at hle
  linarith [mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hvNe))]

/-- **Remark on $k = 0$ jump stabilization**: adding a positive interior-edge jump penalty
$\gamma > 0$ (`jumpPenalizedStokesBilinA`) restores coercivity on $\underline{U}_{h,0}^k$
whenever $a_h$ is positive semidefinite and the interior-edge jump seminorm controls the velocity
norm on $\underline{U}_{h,0}^k$. -/
theorem jumpPenalizedStokesBilinA_coercive
    {J_E : Edge → Type*} [∀ E, SeminormedAddCommGroup (J_E E)]
    [∀ E, InnerProductSpace ℝ (J_E E)]
    (M : InterfaceCompatibleMesh Cell Edge)
    {a_h : HHOVelocitySpace V_T V_E →ₗ[ℝ] HHOVelocitySpace V_T V_E →ₗ[ℝ] ℝ}
    (haNonneg : ∀ u, 0 ≤ a_h u u)
    (jumpOp : ∀ E, HHOVelocitySpace V_T V_E →ₗ[ℝ] J_E E)
    {γ c_J : ℝ} (hγ : 0 < γ) (hcJ : 0 < c_J)
    (hJumpCoer : ∀ u : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M u →
      c_J * ‖u‖ ^ 2 ≤ ∑ E ∈ M.mesh.interiorFaces, ‖jumpOp E u‖ ^ 2) :
    ∃ α > 0, ∀ u : HHOVelocitySpace V_T V_E, IsZeroBoundaryVelocity M u →
      α * ‖u‖ ^ 2 ≤ jumpPenalizedStokesBilinA M a_h jumpOp γ u u := by
  refine ⟨γ * c_J, mul_pos hγ hcJ, fun u hu ↦ ?_⟩
  rw [jumpPenalizedStokesBilinA_apply]
  have hsq : ∑ E ∈ M.mesh.interiorFaces, ⟪jumpOp E u, jumpOp E u⟫_ℝ =
      ∑ E ∈ M.mesh.interiorFaces, ‖jumpOp E u‖ ^ 2 :=
    Finset.sum_congr rfl fun E _ ↦ real_inner_self_eq_norm_sq (jumpOp E u)
  rw [hsq]
  have h1 : γ * c_J * ‖u‖ ^ 2 ≤ γ * ∑ E ∈ M.mesh.interiorFaces, ‖jumpOp E u‖ ^ 2 := by
    calc γ * c_J * ‖u‖ ^ 2 = γ * (c_J * ‖u‖ ^ 2) := by ring
      _ ≤ γ * ∑ E ∈ M.mesh.interiorFaces, ‖jumpOp E u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hJumpCoer u hu) hγ.le
  linarith [haNonneg u]

end NormedStokes

/-- **Static condensation of cell velocity unknowns**: given a coercive continuous velocity form
`a_hat` on `U_E0 × U_T` (edge unknowns `U_E0` first, cell unknowns `U_T` second) and a particular
cell response `u_T_part` to the pressure gradient `b_h`, eliminating cell unknowns reduces the
coupled momentum equation equivalently to `u_T = HybridHighOrder.faceLift hCoer u_E + u_T_part`
together with the condensed edge-unknown system governed by
`HybridHighOrder.condensedBilinForm hCoer`. -/
theorem static_condensation_velocity_iff
    {U_E0 U_T : Type*}
    [NormedAddCommGroup U_E0] [InnerProductSpace ℝ U_E0]
    [NormedAddCommGroup U_T] [InnerProductSpace ℝ U_T] [CompleteSpace U_T]
    {a_hat : (U_E0 × U_T) →L[ℝ] (U_E0 × U_T) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat)
    (b_cell : U_T → ℝ) (b_edge : U_E0 → ℝ) (rhs_edge : U_E0 → ℝ)
    {u_T_part : U_T}
    (hPart : ∀ w_T : U_T, a_hat (0, u_T_part) (0, w_T) + b_cell w_T = 0)
    (u_E : U_E0) (u_T : U_T) :
    (∀ w_E : U_E0, ∀ w_T : U_T,
        a_hat (u_E, u_T) (w_E, w_T) + b_edge w_E + b_cell w_T = rhs_edge w_E) ↔
      u_T = HybridHighOrder.faceLift hCoer u_E + u_T_part ∧
        ∀ w_E : U_E0,
          HybridHighOrder.condensedBilinForm hCoer u_E w_E +
              a_hat (0, u_T_part) (HybridHighOrder.liftHybrid hCoer w_E) +
              b_edge w_E + b_cell (HybridHighOrder.faceLift hCoer w_E) = rhs_edge w_E := by
  constructor
  · intro hAll
    have huT : u_T - u_T_part = HybridHighOrder.faceLift hCoer u_E := by
      refine HybridHighOrder.eq_faceLift hCoer fun w_T ↦ ?_
      have h0 := hAll 0 w_T; have h00 := hAll 0 0; have hpart0 := hPart 0
      have hz1 : a_hat (0, u_T_part) (0, 0) = 0 := map_zero _
      have hz2 : a_hat (u_E, u_T) (0, 0) = 0 := map_zero _
      have hsub : a_hat (u_E, u_T - u_T_part) (0, w_T) =
          a_hat (u_E, u_T) (0, w_T) - a_hat (0, u_T_part) (0, w_T) := by
        have hsplit : (u_E, u_T - u_T_part) = (u_E, u_T) - ((0 : U_E0), u_T_part) := by
          ext <;> simp
        rw [hsplit, map_sub]; rfl
      rw [hsub]; linarith [hPart w_T]
    have huTEq : u_T = HybridHighOrder.faceLift hCoer u_E + u_T_part := sub_eq_iff_eq_add.mp huT
    refine ⟨huTEq, fun w_E ↦ ?_⟩
    have hL := hAll w_E (HybridHighOrder.faceLift hCoer w_E)
    have hadd : a_hat (u_E, u_T) (w_E, HybridHighOrder.faceLift hCoer w_E) =
        a_hat (HybridHighOrder.liftHybrid hCoer u_E) (w_E, HybridHighOrder.faceLift hCoer w_E) +
          a_hat (0, u_T_part) (w_E, HybridHighOrder.faceLift hCoer w_E) := by
      have hsplit : (u_E, u_T) = HybridHighOrder.liftHybrid hCoer u_E + ((0 : U_E0), u_T_part) := by
        ext <;> simp [huTEq]
      rw [hsplit, map_add]; rfl
    rw [hadd, ← HybridHighOrder.liftHybrid_apply hCoer w_E] at hL
    rw [HybridHighOrder.condensedBilinForm_apply, ← HybridHighOrder.liftHybrid_apply,
      ← HybridHighOrder.liftHybrid_apply]
    exact hL
  · rintro ⟨huTEq, hCond⟩ w_E w_T
    have hsplitU : (u_E, u_T) = HybridHighOrder.liftHybrid hCoer u_E + ((0 : U_E0), u_T_part) := by
      ext <;> simp [huTEq]
    have hsplitW : (w_E, w_T) = HybridHighOrder.liftHybrid hCoer w_E +
        ((0 : U_E0), w_T - HybridHighOrder.faceLift hCoer w_E) := by ext <;> simp
    have hadd1 : a_hat (u_E, u_T) (w_E, w_T) =
        a_hat (HybridHighOrder.liftHybrid hCoer u_E) (w_E, w_T) +
          a_hat (0, u_T_part) (w_E, w_T) := by rw [hsplitU, map_add]; rfl
    have hadd2 : a_hat (HybridHighOrder.liftHybrid hCoer u_E) (w_E, w_T) =
        a_hat (HybridHighOrder.liftHybrid hCoer u_E) (HybridHighOrder.liftHybrid hCoer w_E) +
          a_hat (HybridHighOrder.liftHybrid hCoer u_E)
            (0, w_T - HybridHighOrder.faceLift hCoer w_E) := by rw [hsplitW]; exact map_add _ _ _
    have hadd3 : a_hat (0, u_T_part) (w_E, w_T) =
        a_hat (0, u_T_part) (HybridHighOrder.liftHybrid hCoer w_E) +
          a_hat (0, u_T_part) (0, w_T - HybridHighOrder.faceLift hCoer w_E) := by
      rw [hsplitW]; exact map_add _ _ _
    have hOrth : a_hat (HybridHighOrder.liftHybrid hCoer u_E)
        (0, w_T - HybridHighOrder.faceLift hCoer w_E) = 0 := by
      rw [HybridHighOrder.liftHybrid_apply]; exact HybridHighOrder.a_hat_faceLift hCoer u_E _
    have hPartDiff := hPart (w_T - HybridHighOrder.faceLift hCoer w_E)
    have hPartW := hPart w_T; have hPartF := hPart (HybridHighOrder.faceLift hCoer w_E)
    have hmap : a_hat (0, u_T_part) (0, w_T - HybridHighOrder.faceLift hCoer w_E) =
        a_hat (0, u_T_part) (0, w_T) -
          a_hat (0, u_T_part) (0, HybridHighOrder.faceLift hCoer w_E) := by
      have h0vec : ((0 : U_E0), w_T - HybridHighOrder.faceLift hCoer w_E) =
          ((0 : U_E0), w_T) - ((0 : U_E0), HybridHighOrder.faceLift hCoer w_E) := by
        ext <;> simp
      rw [h0vec, map_sub]
    have hCondW := hCond w_E
    rw [HybridHighOrder.condensedBilinForm_apply, ← HybridHighOrder.liftHybrid_apply,
      ← HybridHighOrder.liftHybrid_apply] at hCondW
    linarith

end Papers.arxiv_2610_18172

end
