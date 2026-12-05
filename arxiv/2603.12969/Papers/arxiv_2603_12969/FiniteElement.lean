module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Jacopo Bonari, Max von
   Danwitz, Alexander Popp, "Rapid Identification of Moving Contaminant Sources Through
   Physics-Based Modelling", arXiv:2603.12969, https://arxiv.org/abs/2603.12969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2603_12969.ContinuousModel
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Spatial Finite Element Discretization, SUPG Stabilization, and Mass-Matrix Projection

This module formalizes the spatial finite element discretization, Streamline-Upwind/Petrov-Galerkin
(SUPG) stabilization, advection-matrix boundary behavior, and mass-matrix `L²` source projection of
`arXiv:2603.12969v1` under standard Lean axioms on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2603_12969.IsNodalLagrangeBasis`, `feEval`, `ansatzSubmodule`: continuous
  square-integrable nodal Lagrange basis predicate on `Ω ⊆ EuclideanSpace ℝ (Fin d)`, finite element
  expansion map, and spanned ansatz space `𝒱_h`, together with nodal interpolation, linear
  independence, node injectivity, dimension identity, and explicit `C^∞` compactly-supported
  inhabitation on arbitrary open domains (`exists_isNodalLagrangeBasis`,
  `exists_isNodalLagrangeBasis_of_infinite`, `exists_isNodalLagrangeBasis_of_nonempty`).
* `Papers.arxiv_2603_12969.massMatrix`, `stiffnessMatrix`, `advectionMatrix`, `supgMatrix`,
  `elementDiam`, `supgTau`, `pecletNumber`: Galerkin mass, stiffness, advection, and SUPG
  stabilization matrices together with the element-diameter and Péclet-number formulas, proving
  strict positive definiteness and invertibility of the mass matrix (`massMatrix_posDef`,
  `isUnit_massMatrix`), positive semidefiniteness of the stiffness matrix and of the harmonic/affine
  streamline-diffusion SUPG matrix, and diffusive vs. advective Péclet regime identities for `τ`.
* `Papers.arxiv_2603_12969.advectionMatrix_transpose_eq_neg`, `unitBoxOutflowBasis2D`,
  `advectionMatrix_unitBoxOutflowBasis2D_apply`,
  `advectionMatrix_unitBoxOutflowBasis2D_not_skewSymm`,
  `advectionMatrix_unitBoxOutflowBasis2D_quadForm_nonneg`: skew-symmetry of `advectionMatrix` for
  divergence-free wind fields on compactly-supported trial functions in arbitrary dimension `d`,
  paired with the two-dimensional outflow counterexample on `unitBox2D = (0, 1)²` demonstrating
  failure of skew-symmetry and preservation of accretivity under homogeneous Neumann outflow.
* `Papers.arxiv_2603_12969.massNormSq`, `l2ProjRhs`, `l2ProjCoeff`, `l2ProjFun`,
  `ansatzSourceDiscrete`, `discreteTransientParam`: mass-matrix quadratic norm, discrete `L²`
  projection onto `𝒱_h`, Galerkin normal equation and orthogonality, exact `L²` Pythagorean
  identity, and unique global minimization specialized to `ansatzSourceDiscrete`.

## Source correspondence

* Section 2.2, nodal Lagrange basis `{φ_1, ..., φ_{n_dof}}`, nodes `{p_1, ..., p_{n_dof}}`, and
  ansatz space `𝒱_h = span{φ_1, ..., φ_{n_dof}}`: `IsNodalLagrangeBasis`, `feEval`,
  `ansatzSubmodule`, `nodalLinearIndependent`, `exists_isNodalLagrangeBasis`.
* Section 2.2 and Equations `\label{eq:forward_equation_d}`, finite element
  matrices `M`, `K`, `V`, `S` and stabilization parameter `τ = min(h_E² / (2κ), h_E / ‖v‖)`:
  `massMatrix`, `stiffnessMatrix`, `advectionMatrix`, `supgMatrix`, `elementDiam`, `supgTau`,
  `pecletNumber`.
* Section 2.2, mass-matrix `L²`-projection `𝒮^h(x_s, r, ·)` and discrete transient source vector
  `m^n = γ_λ(t_n) 𝒮^h(γ_{x_s}(t_n), r)`: `massNormSq`, `l2ProjRhs`, `l2ProjCoeff`,
  `ansatzSourceDiscrete`, `discreteTransientParam`, `l2_pythagorean_l2ProjCoeff`,
  `isMinOn_l2ProjCoeff`, `eq_l2ProjCoeff_of_forall_le`.

## Formalization Notes

* Section 2.2 refers to `V_{ij} = ∫_Ω φ_i ⟨∇φ_j, v⟩ dΩ` unconditionally as the "skew-symmetric
  advection matrix". Integration by parts under `div v = 0` gives
  `V_{ij} + V_{ji} = ∫_{∂Ω} φ_i φ_j (v · n) dS`, which vanishes when the basis functions have
  compact support in `Ω` (`advectionMatrix_transpose_eq_neg`) or vanish on `Γ_+`, whereas Equation
  `\label{eq:forward_equation}` imposes homogeneous Dirichlet conditions only on `Γ_-` and leaves
  `Γ_+` free (homogeneous Neumann). On `unitBox2D = (0, 1)²` with constant divergence-free wind
  `v = (1, 0)` and linear trial function `φ_0(x) = x_0` vanishing on `Γ_-`, `V_{00} = 1 / 2`, so
  `Vᵀ ≠ -V` (`advectionMatrix_unitBoxOutflowBasis2D_not_skewSymm`), while `c ⬝ᵥ (V *ᵥ c) ≥ 0`
  continues to hold (`advectionMatrix_unitBoxOutflowBasis2D_quadForm_nonneg`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_12969

open Matrix MeasureTheory Metric Set
open scoped Gradient InnerProductSpace Laplacian Topology

/-! ### 1. Continuous Nodal Lagrange Basis and Finite Element Ansatz Space -/

section NodalLagrangeBasis

variable {d ndof : ℕ}

/-- Predicate for a continuous square-integrable nodal Lagrange basis `φ` associated with nodes
`nodes : Fin ndof → EuclideanSpace ℝ (Fin d)` in a domain `Ω`: every node lies in `Ω`, each basis
function is continuous on `Ω` and in `L²(Ω)`, and `φ i (nodes j) = δ_{ij}`. -/
def IsNodalLagrangeBasis (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (nodes : Fin ndof → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, nodes i ∈ Ω) ∧
    (∀ i, ContinuousOn (φ i) Ω) ∧
    (∀ i, MemLp (φ i) 2 (volume.restrict Ω)) ∧
    ∀ i j, φ i (nodes j) = if i = j then 1 else 0

theorem isNodalLagrangeBasis_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (nodes : Fin ndof → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNodalLagrangeBasis Ω nodes φ =
      ((∀ i, nodes i ∈ Ω) ∧
        (∀ i, ContinuousOn (φ i) Ω) ∧
        (∀ i, MemLp (φ i) 2 (volume.restrict Ω)) ∧
        ∀ i j, φ i (nodes j) = if i = j then 1 else 0) := by rfl

@[simp, grind =]
theorem isNodalLagrangeBasis_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNodalLagrangeBasis Ω nodes φ ↔
      (∀ i, nodes i ∈ Ω) ∧
        (∀ i, ContinuousOn (φ i) Ω) ∧
        (∀ i, MemLp (φ i) 2 (volume.restrict Ω)) ∧
        ∀ i j, φ i (nodes j) = if i = j then 1 else 0 := by rfl

/-- Finite element expansion `feEval φ c x = ∑ i, c i * φ i x` mapping a degree-of-freedom vector
`c : Fin ndof → ℝ` to the corresponding function on `EuclideanSpace ℝ (Fin d)`. -/
def feEval (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin ndof, c i * φ i x

theorem feEval_def (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ c x = ∑ i : Fin ndof, c i * φ i x := by rfl

@[simp, grind =]
theorem feEval_apply (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ c x = ∑ i : Fin ndof, c i * φ i x := by rfl

/-- Zero coefficient vector evaluates to the zero function. -/
theorem feEval_zero (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : feEval φ 0 x = 0 := by simp

/-- Additivity of `feEval φ` in the coefficient vector. -/
theorem feEval_add (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (c₁ c₂ : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ (c₁ + c₂) x = feEval φ c₁ x + feEval φ c₂ x := by
  simp [add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `feEval φ` in the coefficient vector. -/
theorem feEval_sub (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (c₁ c₂ : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ (c₁ - c₂) x = feEval φ c₁ x - feEval φ c₂ x := by
  simp [sub_mul, Finset.sum_sub_distrib]

/-- Homogeneity of `feEval φ` in the coefficient vector. -/
theorem feEval_smul (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (c : Fin ndof → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ (a • c) x = a * feEval φ c x := by
  simp [mul_assoc, Finset.mul_sum]

/-- Evaluating `feEval φ` on a standard unit coordinate vector `Pi.single i 1` recovers `φ i`. -/
theorem feEval_single (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin ndof)
    (x : EuclideanSpace ℝ (Fin d)) :
    feEval φ (Pi.single i 1) x = φ i x := by simp [Pi.single_apply]

/-- Continuity of `feEval φ c` on `Ω` whenever every `φ i` is continuous on `Ω`. -/
theorem continuousOn_feEval {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContinuousOn (φ i) Ω)
    (c : Fin ndof → ℝ) : ContinuousOn (feEval φ c) Ω :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul (hφ i)

/-- `L²(Ω)` membership of `feEval φ c` whenever every `φ i` belongs to `L²(Ω)`. -/
theorem memLp_feEval {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, MemLp (φ i) 2 (volume.restrict Ω)) (c : Fin ndof → ℝ) :
    MemLp (feEval φ c) 2 (volume.restrict Ω) :=
  memLp_finsetSum Finset.univ fun i _ ↦ (hφ i).const_mul (c i)

/-- Finite element ansatz subspace
`𝒱_h = \mathrm{span}_{\mathbb{R}}\{φ_1, \dots, φ_{n_{\mathrm{dof}}}\}` as a real submodule of
`EuclideanSpace ℝ (Fin d) → ℝ`. -/
def ansatzSubmodule (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range φ)

theorem ansatzSubmodule_def (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    ansatzSubmodule φ = Submodule.span ℝ (Set.range φ) := by rfl

/-- Every basis function `φ i` belongs to `ansatzSubmodule φ`. -/
theorem mem_ansatzSubmodule_self (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin ndof) :
    φ i ∈ ansatzSubmodule φ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Every finite element expansion `feEval φ c` belongs to `ansatzSubmodule φ`. -/
theorem feEval_mem_ansatzSubmodule (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin ndof → ℝ) : feEval φ c ∈ ansatzSubmodule φ := by
  have hfn : feEval φ c = ∑ i : Fin ndof, c i • φ i := by funext x; simp
  rw [hfn]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (mem_ansatzSubmodule_self φ i)

/-- Characterization of `ansatzSubmodule φ` as the range of `feEval φ`. -/
theorem mem_ansatzSubmodule_iff {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ ansatzSubmodule φ ↔ ∃ c : Fin ndof → ℝ, feEval φ c = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ feEval_mem_ansatzSubmodule φ c⟩
  rw [ansatzSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨c, by funext x; simp⟩

/-- Nodal interpolation identity: for a nodal Lagrange basis, evaluating `feEval φ c` at `nodes j`
recovers the `j`-th degree of freedom `c j`. -/
theorem feEval_nodes_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasis : IsNodalLagrangeBasis Ω nodes φ) (c : Fin ndof → ℝ) (j : Fin ndof) :
    feEval φ c (nodes j) = c j := by
  rw [feEval_def]
  simp [hbasis.2.2.2, mul_ite]

/-- Any nodal Lagrange basis is linearly independent over `ℝ` and has injective node locations. -/
theorem nodalLinearIndependent {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasis : IsNodalLagrangeBasis Ω nodes φ) :
    LinearIndependent ℝ φ ∧ Function.Injective nodes := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_, fun i j hij ↦ ?_⟩
  · have heval := congrFun hc (nodes j)
    have hsum : (∑ i : Fin ndof, c i • φ i) (nodes j) = feEval φ c (nodes j) := by simp
    rw [hsum, feEval_nodes_eq hbasis] at heval
    simpa using heval
  · have h1 : φ i (nodes i) = 1 := by simp [hbasis.2.2.2]
    rw [hij, hbasis.2.2.2] at h1
    split_ifs at h1 with h
    · exact h
    · norm_num at h1

/-- Extract node injectivity directly from `IsNodalLagrangeBasis`. -/
theorem nodal_nodes_injective {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasis : IsNodalLagrangeBasis Ω nodes φ) : Function.Injective nodes :=
  (nodalLinearIndependent hbasis).2

/-- The dimension of `ansatzSubmodule φ` equals `ndof` for any nodal Lagrange basis. -/
theorem finrank_ansatzSubmodule_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasis : IsNodalLagrangeBasis Ω nodes φ) :
    Module.finrank ℝ (ansatzSubmodule φ) = ndof := by
  rw [ansatzSubmodule_def, finrank_span_eq_card (nodalLinearIndependent hbasis).1,
    Fintype.card_fin]

/-- General inhabitation theorem for `IsNodalLagrangeBasis`: for every open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` and every injective tuple of nodes `nodes : Fin ndof → ...` in `Ω`,
there exist explicit `C^∞`, compactly-supported basis functions `φ` with `tsupport (φ i) ⊆ Ω`
forming a nodal Lagrange basis on `Ω`. -/
theorem exists_isNodalLagrangeBasis {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective nodes)
    (hmem : ∀ i, nodes i ∈ Ω) :
    ∃ φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ,
      IsNodalLagrangeBasis Ω nodes φ ∧
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
        (∀ i, HasCompactSupport (φ i)) ∧
        ∀ i, tsupport (φ i) ⊆ Ω := by
  classical
  have hex_rad : ∀ i : Fin ndof, ∃ r : ℝ, 0 < r ∧ Metric.ball (nodes i) r ⊆ Ω :=
    fun i ↦ Metric.isOpen_iff.mp hΩ (nodes i) (hmem i)
  choose rad hrad_pos hrad_sub using hex_rad
  let radSet : Finset ℝ := Finset.univ.image fun i : Fin ndof ↦ rad i / 2
  let pairSet : Finset (Fin ndof × Fin ndof) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  let sepSet : Finset ℝ := pairSet.image fun p ↦ dist (nodes p.1) (nodes p.2) / 2
  let candSet : Finset ℝ := insert 1 (radSet ∪ sepSet)
  have hcand_ne : candSet.Nonempty := Finset.insert_nonempty 1 _
  let δ : ℝ := candSet.min' hcand_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [candSet, radSet, sepSet, pairSet, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · exact zero_lt_one
    · exact half_pos (hrad_pos i)
    · exact half_pos (dist_pos.mpr (hinj.ne hij))
  have hδ_lt_rad : ∀ i : Fin ndof, δ < rad i := fun i ↦ by
    have hle : δ ≤ rad i / 2 := Finset.min'_le _ _ <|
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact hle.trans_lt (half_lt_self (hrad_pos i))
  have hδ_lt_dist : ∀ {i j : Fin ndof}, i ≠ j → δ < dist (nodes j) (nodes i) := by
    intro i j hij
    have hmem_sep : dist (nodes i) (nodes j) / 2 ∈ candSet :=
      Finset.mem_insert_of_mem <| Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩, rfl⟩
    rw [dist_comm]
    exact (Finset.min'_le _ _ hmem_sep).trans_lt (half_lt_self (dist_pos.mpr (hinj.ne hij)))
  obtain ⟨η, hη⟩ := exists_isSensorBump (EuclideanSpace ℝ (Fin d))
    (σ := 1 / 2) (by norm_num) (by norm_num)
  rw [isSensorBump_iff] at hη
  rcases hη with ⟨hη_smooth, -, hη_one, hη_tsupp, -⟩
  let φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ η (δ⁻¹ • (x - nodes i))
  have hφ_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) := fun i ↦
    hη_smooth.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  have hφ_zero_out : ∀ i x, x ∉ Metric.ball (nodes i) δ → φ i x = 0 := by
    intro i x hx
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hx
    have hnorm : 1 ≤ ‖δ⁻¹ • (x - nodes i)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le),
        ← div_eq_inv_mul, one_le_div hδ_pos]
      exact hx
    have hnot_ball : δ⁻¹ • (x - nodes i) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact hnorm
    change η (δ⁻¹ • (x - nodes i)) = 0
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_ball (hη_tsupp hts)
  have hφ_supp_sub : ∀ i, Function.support (φ i) ⊆ Metric.closedBall (nodes i) δ := fun i x hx ↦ by
    apply Metric.ball_subset_closedBall
    by_contra hnot
    exact hx (hφ_zero_out i x hnot)
  have hφ_csupp : ∀ i, HasCompactSupport (φ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall (nodes i) δ) (hφ_supp_sub i)
  have hφ_tsupp : ∀ i, tsupport (φ i) ⊆ Ω := fun i ↦
    (closure_minimal (hφ_supp_sub i) Metric.isClosed_closedBall).trans <|
      (Metric.closedBall_subset_ball (hδ_lt_rad i)).trans (hrad_sub i)
  refine ⟨φ, ?_, hφ_smooth, hφ_csupp, hφ_tsupp⟩
  rw [isNodalLagrangeBasis_iff]
  refine ⟨hmem, fun i ↦ (hφ_smooth i).continuous.continuousOn,
    fun i ↦ ((hφ_smooth i).continuous.memLp_of_hasCompactSupport (hφ_csupp i)).restrict Ω,
    fun i j ↦ ?_⟩
  split_ifs with hij
  · subst hij
    change η (δ⁻¹ • (nodes i - nodes i)) = 1
    rw [sub_self, smul_zero]
    exact hη_one 0 (Metric.mem_ball_self (by norm_num))
  · exact hφ_zero_out i (nodes j) (by rw [Metric.mem_ball, not_lt]; exact (hδ_lt_dist hij).le)

/-- Every infinite open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` admits a `C^∞` compactly-supported nodal
Lagrange basis of arbitrary finite dimension `ndof`. -/
theorem exists_isNodalLagrangeBasis_of_infinite {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hinf : Ω.Infinite) (ndof : ℕ) :
    ∃ (nodes : Fin ndof → EuclideanSpace ℝ (Fin d))
      (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ),
      IsNodalLagrangeBasis Ω nodes φ ∧
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
        (∀ i, HasCompactSupport (φ i)) ∧
        ∀ i, tsupport (φ i) ⊆ Ω := by
  let emb := hinf.natEmbedding
  let nodes : Fin ndof → EuclideanSpace ℝ (Fin d) := fun i ↦ (emb i.val).1
  have hinj : Function.Injective nodes := fun i j hij ↦
    Fin.ext (emb.injective (Subtype.ext hij))
  have hmem : ∀ i, nodes i ∈ Ω := fun i ↦ (emb i.val).2
  obtain ⟨φ, hbasis, hsmooth, hcsupp, htsupp⟩ := exists_isNodalLagrangeBasis hΩ hinj hmem
  exact ⟨nodes, φ, hbasis, hsmooth, hcsupp, htsupp⟩

/-- In positive spatial dimension `[NeZero d]`, every nonempty open domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` admits a `C^∞` compactly-supported nodal Lagrange basis for every
`ndof : ℕ`. -/
theorem exists_isNodalLagrangeBasis_of_nonempty [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (ndof : ℕ) :
    ∃ (nodes : Fin ndof → EuclideanSpace ℝ (Fin d))
      (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ),
      IsNodalLagrangeBasis Ω nodes φ ∧
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
        (∀ i, HasCompactSupport (φ i)) ∧
        ∀ i, tsupport (φ i) ⊆ Ω := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let idx0 : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let step : ℝ := (r / 2) / ((ndof : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos (half_pos hr_pos) (by positivity)
  let nodes : Fin ndof → EuclideanSpace ℝ (Fin d) := fun k ↦ x₀ + ((k : ℝ) * step) • e₀
  have hinj : Function.Injective nodes := by
    intro i j hij
    have hinner : ⟪e₀, nodes i - x₀⟫_ℝ = ⟪e₀, nodes j - x₀⟫_ℝ := by rw [hij]
    simp only [nodes, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he₀_norm, one_pow, mul_one] at hinner
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hstep_pos.ne' hinner))
  have hmem : ∀ k : Fin ndof, nodes k ∈ Ω := by
    intro k
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hk_lt : (k : ℝ) < (ndof : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt k.isLt
    have hk_step : (k : ℝ) * step < r / 2 := by
      have heq : (k : ℝ) * step = ((k : ℝ) / ((ndof : ℝ) + 1)) * (r / 2) := by
        dsimp [step]; ring
      rw [heq]
      exact mul_lt_of_lt_one_left (half_pos hr_pos) ((div_lt_one (by positivity)).mpr hk_lt)
    have hnonneg : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_pos.le
    calc
      ‖nodes k - x₀‖ = ‖((k : ℝ) * step) • e₀‖ := by simp [nodes]
      _ = (k : ℝ) * step := by rw [norm_smul, Real.norm_of_nonneg hnonneg, he₀_norm, mul_one]
      _ < r / 2 := hk_step
      _ < r := half_lt_self hr_pos
  obtain ⟨φ, hbasis, hsmooth, hcsupp, htsupp⟩ := exists_isNodalLagrangeBasis hΩ hinj hmem
  exact ⟨nodes, φ, hbasis, hsmooth, hcsupp, htsupp⟩

end NodalLagrangeBasis

/-! ### 2. Mass, Stiffness, Advection, and SUPG Matrices and Stabilization Parameter -/

section FiniteElementMatrices

variable {d ndof : ℕ}

/-- Galerkin mass matrix `M_{ij} = ∫ x in Ω, φ i x * φ j x`. -/
def massMatrix (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin ndof) (Fin ndof) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, φ i x * φ j x

theorem massMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    massMatrix Ω φ = Matrix.of fun i j ↦ ∫ x in Ω, φ i x * φ j x := by rfl

@[simp, grind =]
theorem massMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin ndof) :
    massMatrix Ω φ i j = ∫ x in Ω, φ i x * φ j x := by rfl

/-- Galerkin stiffness matrix `K_{ij} = ∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ`. -/
def stiffnessMatrix (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin ndof) (Fin ndof) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ

theorem stiffnessMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    stiffnessMatrix Ω φ = Matrix.of fun i j ↦ ∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ := by rfl

@[simp, grind =]
theorem stiffnessMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin ndof) :
    stiffnessMatrix Ω φ i j = ∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ := by rfl

/-- Galerkin advection matrix `V_{ij} = ∫ x in Ω, φ i x * ⟪∇ (φ j) x, v x⟫_ℝ`. -/
def advectionMatrix (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin ndof) (Fin ndof) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, φ i x * ⟪∇ (φ j) x, v x⟫_ℝ

theorem advectionMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionMatrix Ω v φ = Matrix.of fun i j ↦ ∫ x in Ω, φ i x * ⟪∇ (φ j) x, v x⟫_ℝ := by rfl

@[simp, grind =]
theorem advectionMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin ndof) :
    advectionMatrix Ω v φ i j = ∫ x in Ω, φ i x * ⟪∇ (φ j) x, v x⟫_ℝ := by rfl

/-- Streamline-Upwind/Petrov-Galerkin (SUPG) stabilization matrix
`S_{ij} = ∫ x in Ω, ⟪∇ (φ i) x, v x⟫_ℝ * (⟪∇ (φ j) x, v x⟫_ℝ - κ * Δ (φ j) x)`. -/
def supgMatrix (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin ndof) (Fin ndof) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ⟪∇ (φ i) x, v x⟫_ℝ * (⟪∇ (φ j) x, v x⟫_ℝ - κ * Δ (φ j) x)

theorem supgMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    supgMatrix Ω κ v φ =
      Matrix.of fun i j ↦ ∫ x in Ω, ⟪∇ (φ i) x, v x⟫_ℝ * (⟪∇ (φ j) x, v x⟫_ℝ - κ * Δ (φ j) x) := by
  rfl

@[simp, grind =]
theorem supgMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin ndof) :
    supgMatrix Ω κ v φ i j =
      ∫ x in Ω, ⟪∇ (φ i) x, v x⟫_ℝ * (⟪∇ (φ j) x, v x⟫_ℝ - κ * Δ (φ j) x) := by rfl

/-- Diameter `h_E = \mathrm{diam}(E)` of a finite element cell `E ⊆ EuclideanSpace ℝ (Fin d)`. -/
def elementDiam (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam E

theorem elementDiam_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    elementDiam E = Metric.diam E := by rfl

@[simp, grind =]
theorem elementDiam_apply (E : Set (EuclideanSpace ℝ (Fin d))) :
    elementDiam E = Metric.diam E := by rfl

/-- Nonnegativity of `elementDiam E`. -/
theorem elementDiam_nonneg (E : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ elementDiam E :=
  Metric.diam_nonneg

/-- Pairwise Euclidean distance bound `‖x - y‖ ≤ elementDiam E` for bounded cells `E`. -/
theorem norm_sub_le_elementDiam {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E) (hy : y ∈ E) :
    ‖x - y‖ ≤ elementDiam E := by
  rw [← dist_eq_norm, elementDiam_def]
  exact Metric.dist_le_diam_of_mem hE hx hy

/-- SUPG stabilization parameter `τ = min(h_E ^ 2 / (2 * κ), h_E / vNorm)`. -/
def supgTau (hE κ vNorm : ℝ) : ℝ :=
  min (hE ^ 2 / (2 * κ)) (hE / vNorm)

theorem supgTau_def (hE κ vNorm : ℝ) :
    supgTau hE κ vNorm = min (hE ^ 2 / (2 * κ)) (hE / vNorm) := by rfl

@[simp, grind =]
theorem supgTau_apply (hE κ vNorm : ℝ) :
    supgTau hE κ vNorm = min (hE ^ 2 / (2 * κ)) (hE / vNorm) := by rfl

/-- Element Péclet number `Pe = vNorm * h_E / (2 * κ)`. -/
def pecletNumber (hE κ vNorm : ℝ) : ℝ :=
  vNorm * hE / (2 * κ)

theorem pecletNumber_def (hE κ vNorm : ℝ) :
    pecletNumber hE κ vNorm = vNorm * hE / (2 * κ) := by rfl

@[simp, grind =]
theorem pecletNumber_apply (hE κ vNorm : ℝ) :
    pecletNumber hE κ vNorm = vNorm * hE / (2 * κ) := by rfl

/-- Symmetry of the Galerkin mass matrix `massMatrix Ω φ`. -/
theorem massMatrix_isSymm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) : (massMatrix Ω φ).IsSymm := by
  ext i j; simp [mul_comm]

/-- Quadratic-form identity for `massMatrix Ω φ`: when every `φ i` belongs to `L²(Ω)`,
`c ⬝ᵥ (massMatrix Ω φ *ᵥ c) = ∫ x in Ω, (feEval φ c x) ^ 2`. -/
theorem massMatrix_quadForm_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, MemLp (φ i) 2 (volume.restrict Ω)) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (massMatrix Ω φ *ᵥ c) = ∫ x in Ω, (feEval φ c x) ^ 2 := by
  have hint : ∀ i j : Fin ndof, Integrable (fun x ↦ φ i x * φ j x) (volume.restrict Ω) :=
    fun i j ↦ (hφ i).integrable_mul (hφ j)
  have hrow : ∀ i : Fin ndof,
      c i * ∑ j : Fin ndof, (∫ x in Ω, φ i x * φ j x) * c j =
        ∫ x in Ω, c i * φ i x * ∑ j : Fin ndof, c j * φ j x := by
    intro i
    have hsum_j : (∑ j : Fin ndof, (∫ x in Ω, φ i x * φ j x) * c j) =
        ∫ x in Ω, ∑ j : Fin ndof, φ i x * φ j x * c j := by
      simp_rw [← integral_mul_const]
      exact (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const (c j)).symm
    rw [hsum_j, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [dotProduct, Matrix.mulVec, massMatrix_apply]
  simp_rw [hrow]
  have hsum_lp : MemLp (fun x ↦ ∑ j : Fin ndof, c j * φ j x) 2 (volume.restrict Ω) :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hφ j).const_mul (c j)
  have hint_row : ∀ i : Fin ndof,
      Integrable (fun x ↦ c i * φ i x * ∑ j : Fin ndof, c j * φ j x) (volume.restrict Ω) :=
    fun i ↦ ((hφ i).const_mul (c i)).integrable_mul hsum_lp
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [feEval_apply, sq, Finset.sum_mul]

/-- Positive semidefiniteness of `massMatrix Ω φ` for any `L²(Ω)` family `φ`. -/
theorem massMatrix_posSemidef {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, MemLp (φ i) 2 (volume.restrict Ω)) :
    (massMatrix Ω φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (massMatrix_isSymm Ω φ)) fun c ↦ ?_
  rw [star_trivial, massMatrix_quadForm_eq hφ c]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Strict positive definiteness of `massMatrix Ω φ` for any nodal Lagrange basis on an open set
`Ω`. -/
theorem massMatrix_posDef {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ) :
    (massMatrix Ω φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (massMatrix_isSymm Ω φ)) fun c hc ↦ ?_
  rw [star_trivial, massMatrix_quadForm_eq hbasis.2.2.1 c]
  have hnonneg : 0 ≤ ∫ x in Ω, (feEval φ c x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hc ?_
  have hint_sq : Integrable (fun x ↦ (feEval φ c x) ^ 2) (volume.restrict Ω) :=
    (memLp_feEval hbasis.2.2.1 c).integrable_sq
  have hae : (fun x ↦ (feEval φ c x) ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sq).mp hzero.symm
  have hcont_sq : ContinuousOn (fun x ↦ (feEval φ c x) ^ 2) Ω :=
    (continuousOn_feEval hbasis.2.1 c).pow 2
  have heq_on : EqOn (fun x ↦ (feEval φ c x) ^ 2) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hae hΩ hcont_sq continuousOn_const
  ext j
  have hj_sq : (feEval φ c (nodes j)) ^ 2 = 0 := heq_on (hbasis.1 j)
  have hj_zero : feEval φ c (nodes j) = 0 := sq_eq_zero_iff.mp hj_sq
  rw [feEval_nodes_eq hbasis c j] at hj_zero
  exact hj_zero

/-- Invertibility (`IsUnit`) of `massMatrix Ω φ` for any nodal Lagrange basis on an open set `Ω`. -/
theorem isUnit_massMatrix {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ) :
    IsUnit (massMatrix Ω φ) :=
  (massMatrix_posDef hΩ hbasis).isUnit

/-- Strict positivity of the determinant of `massMatrix Ω φ` for any nodal Lagrange basis on an open
set `Ω`. -/
theorem det_massMatrix_pos {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ) :
    0 < (massMatrix Ω φ).det :=
  (massMatrix_posDef hΩ hbasis).det_pos

/-- Symmetry of the Galerkin stiffness matrix `stiffnessMatrix Ω φ`. -/
theorem stiffnessMatrix_isSymm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) :
    (stiffnessMatrix Ω φ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

private lemma integrable_inner_of_memLp_two
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  Integrable.mono' (hf.norm.integrable_mul hg.norm)
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ norm_inner_le_norm (f x) (g x))

/-- Quadratic-form identity for `stiffnessMatrix Ω φ`: when every gradient `∇ (φ i)` belongs to
`L²(Ω)`, `c ⬝ᵥ (stiffnessMatrix Ω φ *ᵥ c) = ∫ x in Ω, ‖∑ i, c i • ∇ (φ i) x‖ ^ 2`. -/
theorem stiffnessMatrix_quadForm_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω)) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (stiffnessMatrix Ω φ *ᵥ c) = ∫ x in Ω, ‖∑ i : Fin ndof, c i • ∇ (φ i) x‖ ^ 2 := by
  have hint : ∀ i j : Fin ndof,
      Integrable (fun x ↦ ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ) (volume.restrict Ω) :=
    fun i j ↦ integrable_inner_of_memLp_two (hgrad i) (hgrad j)
  have hrow : ∀ i : Fin ndof,
      c i * ∑ j : Fin ndof, (∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ) * c j =
        ∫ x in Ω, ⟪c i • ∇ (φ i) x, ∑ j : Fin ndof, c j • ∇ (φ j) x⟫_ℝ := by
    intro i
    have hsum_j : (∑ j : Fin ndof, (∫ x in Ω, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ) * c j) =
        ∫ x in Ω, ∑ j : Fin ndof, ⟪∇ (φ i) x, ∇ (φ j) x⟫_ℝ * c j := by
      simp_rw [← integral_mul_const]
      exact (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const (c j)).symm
    rw [hsum_j, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.mul_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [dotProduct, Matrix.mulVec, stiffnessMatrix_apply]
  simp_rw [hrow]
  have hsum_grad : MemLp (fun x ↦ ∑ j : Fin ndof, c j • ∇ (φ j) x) 2 (volume.restrict Ω) :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hgrad j).const_smul (c j)
  have hint_row : ∀ i : Fin ndof,
      Integrable (fun x ↦ ⟪c i • ∇ (φ i) x, ∑ j : Fin ndof, c j • ∇ (φ j) x⟫_ℝ)
        (volume.restrict Ω) :=
    fun i ↦ integrable_inner_of_memLp_two ((hgrad i).const_smul (c i)) hsum_grad
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← sum_inner, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `stiffnessMatrix Ω φ` whenever every gradient `∇ (φ i)` belongs to
`L²(Ω)`. -/
theorem stiffnessMatrix_posSemidef {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω)) :
    (stiffnessMatrix Ω φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (stiffnessMatrix_isSymm Ω φ)) fun c ↦ ?_
  rw [star_trivial, stiffnessMatrix_quadForm_eq hgrad c]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Entrywise streamline-diffusion simplification of `supgMatrix Ω κ v φ` when `Δ (φ j) = 0` on a
measurable domain `Ω` (as holds on element interiors for affine `P₁` Lagrange elements). -/
theorem supgMatrix_apply_of_laplacian_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ : ∀ j, ∀ x ∈ Ω, Δ (φ j) x = 0) (i j : Fin ndof) :
    supgMatrix Ω κ v φ i j = ∫ x in Ω, ⟪∇ (φ i) x, v x⟫_ℝ * ⟪∇ (φ j) x, v x⟫_ℝ := by
  rw [supgMatrix_apply]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [hΔ j x hx, mul_zero, sub_zero]

/-- Symmetry of `supgMatrix Ω κ v φ` when `Δ (φ j) = 0` on a measurable domain `Ω`. -/
theorem supgMatrix_isSymm_of_laplacian_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ : ∀ j, ∀ x ∈ Ω, Δ (φ j) x = 0) :
    (supgMatrix Ω κ v φ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, supgMatrix_apply_of_laplacian_eq_zero hΩ κ v hΔ j i,
    supgMatrix_apply_of_laplacian_eq_zero hΩ κ v hΔ i j]
  exact setIntegral_congr_fun hΩ fun _ _ ↦ mul_comm _ _

/-- Streamline-diffusion quadratic-form identity for `supgMatrix Ω κ v φ`: when `Ω` is measurable,
`Δ (φ j) = 0` on `Ω`, and each streamline derivative `x ↦ ⟪∇ (φ i) x, v x⟫_ℝ` belongs to `L²(Ω)`,
`c ⬝ᵥ (supgMatrix Ω κ v φ *ᵥ c) = ∫ x in Ω, (∑ i, c i * ⟪∇ (φ i) x, v x⟫_ℝ) ^ 2`. -/
theorem supgMatrix_quadForm_eq_of_laplacian_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ : ∀ j, ∀ x ∈ Ω, Δ (φ j) x = 0)
    (hvφ : ∀ i, MemLp (fun x ↦ ⟪∇ (φ i) x, v x⟫_ℝ) 2 (volume.restrict Ω))
    (c : Fin ndof → ℝ) :
    c ⬝ᵥ (supgMatrix Ω κ v φ *ᵥ c) =
      ∫ x in Ω, (∑ i : Fin ndof, c i * ⟪∇ (φ i) x, v x⟫_ℝ) ^ 2 := by
  let ψ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ ⟪∇ (φ i) x, v x⟫_ℝ
  have heq : supgMatrix Ω κ v φ = massMatrix Ω ψ := by
    ext i j
    exact supgMatrix_apply_of_laplacian_eq_zero hΩ κ v hΔ i j
  rw [heq, massMatrix_quadForm_eq hvφ c]
  rfl

/-- Positive semidefiniteness of `supgMatrix Ω κ v φ` when `Ω` is measurable, `Δ (φ j) = 0` on `Ω`,
and each streamline derivative belongs to `L²(Ω)`. -/
theorem supgMatrix_posSemidef_of_laplacian_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ : ∀ j, ∀ x ∈ Ω, Δ (φ j) x = 0)
    (hvφ : ∀ i, MemLp (fun x ↦ ⟪∇ (φ i) x, v x⟫_ℝ) 2 (volume.restrict Ω)) :
    (supgMatrix Ω κ v φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (supgMatrix_isSymm_of_laplacian_eq_zero hΩ κ v hΔ))
    fun c ↦ ?_
  rw [star_trivial, supgMatrix_quadForm_eq_of_laplacian_eq_zero hΩ κ v hΔ hvφ c]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Strict positivity of `supgTau hE κ vNorm` when `0 < hE`, `0 < κ`, and `0 < vNorm`. -/
theorem supgTau_pos {hE κ vNorm : ℝ} (hhE : 0 < hE) (hκ : 0 < κ) (hv : 0 < vNorm) :
    0 < supgTau hE κ vNorm := by
  rw [supgTau_def, lt_min_iff]
  exact ⟨by positivity, by positivity⟩

/-- Nonnegativity of `supgTau hE κ vNorm` for nonnegative parameters `hE, κ, vNorm ≥ 0`. -/
theorem supgTau_nonneg {hE κ vNorm : ℝ} (hhE : 0 ≤ hE) (hκ : 0 ≤ κ) (hv : 0 ≤ vNorm) :
    0 ≤ supgTau hE κ vNorm := by
  rw [supgTau_def, le_min_iff]
  exact ⟨by positivity, by positivity⟩

/-- Diffusive stability bound `2 * κ * supgTau hE κ vNorm ≤ hE ^ 2` when `0 < κ`. -/
theorem two_mul_kappa_mul_supgTau_le_sq (hE : ℝ) {κ : ℝ} (hκ : 0 < κ) (vNorm : ℝ) :
    2 * κ * supgTau hE κ vNorm ≤ hE ^ 2 := by
  have h2κ : 0 < 2 * κ := by positivity
  calc
    2 * κ * supgTau hE κ vNorm ≤ 2 * κ * (hE ^ 2 / (2 * κ)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) h2κ.le
    _ = hE ^ 2 := mul_div_cancel₀ _ h2κ.ne'

/-- Advective CFL-type stability bound `vNorm * supgTau hE κ vNorm ≤ hE` when `0 < vNorm`. -/
theorem vNorm_mul_supgTau_le (hE κ : ℝ) {vNorm : ℝ} (hv : 0 < vNorm) :
    vNorm * supgTau hE κ vNorm ≤ hE := by
  calc
    vNorm * supgTau hE κ vNorm ≤ vNorm * (hE / vNorm) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le
    _ = hE := mul_div_cancel₀ _ hv.ne'

/-- Diffusive Péclet regime (`pecletNumber hE κ vNorm ≤ 1`): `supgTau hE κ vNorm = hE ^ 2 / (2 * κ)`
whenever `0 ≤ hE`, `0 < κ`, and `0 < vNorm`. -/
theorem supgTau_eq_of_pecletNumber_le_one {hE κ vNorm : ℝ} (hhE : 0 ≤ hE) (hκ : 0 < κ)
    (hv : 0 < vNorm) (hPe : pecletNumber hE κ vNorm ≤ 1) :
    supgTau hE κ vNorm = hE ^ 2 / (2 * κ) := by
  have h2κ : 0 < 2 * κ := by positivity
  rw [pecletNumber_def, div_le_one h2κ] at hPe
  rw [supgTau_def, min_eq_left_iff, div_le_div_iff₀ h2κ hv]
  nlinarith

/-- Advection-dominated Péclet regime (`1 ≤ pecletNumber hE κ vNorm`):
`supgTau hE κ vNorm = hE / vNorm` whenever `0 ≤ hE`, `0 < κ`, and `0 < vNorm`. -/
theorem supgTau_eq_of_one_le_pecletNumber {hE κ vNorm : ℝ} (hhE : 0 ≤ hE) (hκ : 0 < κ)
    (hv : 0 < vNorm) (hPe : 1 ≤ pecletNumber hE κ vNorm) :
    supgTau hE κ vNorm = hE / vNorm := by
  have h2κ : 0 < 2 * κ := by positivity
  rw [pecletNumber_def, one_le_div h2κ] at hPe
  rw [supgTau_def, min_eq_right_iff, div_le_div_iff₀ hv h2κ]
  nlinarith

end FiniteElementMatrices

/-! ### 3. Advection Matrix Skew-Symmetry vs. Outflow Accretivity -/

section AdvectionMatrixBehavior

variable {d ndof : ℕ}

/-- Full-space divergence theorem for compactly-supported `C¹` vector fields on
`EuclideanSpace ℝ (Fin d)`: `∫ x, spatialDiv W x = 0` in arbitrary dimension `d`. -/
theorem integral_spatialDiv_eq_zero_of_hasCompactSupport
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ContDiff ℝ 1 W) (hc : HasCompactSupport W) :
    ∫ x, spatialDiv W x = 0 := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hcoord_c1 : ∀ k, ContDiff ℝ 1 (fun x ↦ ⟪b k, W x⟫_ℝ) :=
    fun k ↦ (innerSL ℝ (b k)).contDiff.comp hW
  have hcoord_supp : ∀ k, HasCompactSupport (fun x ↦ ⟪b k, W x⟫_ℝ) :=
    fun k ↦ hc.comp_left (inner_zero_right (b k))
  have hdiv_sum : ∀ x, spatialDiv W x =
      ∑ k, fderiv ℝ (fun y ↦ ⟪b k, W y⟫_ℝ) x (b k) := by
    intro x
    rw [spatialDiv_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b.repr_apply_apply]
    have hd : HasFDerivAt (fun y ↦ ⟪b k, W y⟫_ℝ)
        ((innerSL ℝ (b k)).comp (fderiv ℝ W x)) x :=
      (innerSL ℝ (b k)).hasFDerivAt.comp x (hW.differentiable one_ne_zero x).hasFDerivAt
    rw [hd.fderiv]
    rfl
  simp_rw [hdiv_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hcoord_c1 k) (hcoord_supp k) (b k)]
  exact Finset.sum_eq_zero fun k _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcoord_c1 k) (hcoord_supp k) (b k)

/-- Skew-symmetry of `advectionMatrix Ω v φ` in arbitrary dimension `d`: whenever `v` is `C¹` and
divergence-free and every `φ i` is `C¹` with compact support `tsupport (φ i) ⊆ Ω`,
`(advectionMatrix Ω v φ)ᵀ = -advectionMatrix Ω v φ`. -/
theorem advectionMatrix_transpose_eq_neg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_c1 : ContDiff ℝ 1 v) (hv_div : IsDivergenceFree v)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i)) (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_sub : ∀ i, tsupport (φ i) ⊆ Ω) :
    (advectionMatrix Ω v φ)ᵀ = -advectionMatrix Ω v φ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, advectionMatrix_apply, advectionMatrix_apply]
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (φ i x * φ j x) • v x
  have hW_c1 : ContDiff ℝ 1 W := ((hφ_c1 i).mul (hφ_c1 j)).smul hv_c1
  have hW_supp : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact (hφ_supp i) fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [W, image_eq_zero_of_notMem_tsupport hnot])
  have hterm_int : ∀ a b : Fin ndof,
      Integrable (fun x ↦ φ a x * ⟪∇ (φ b) x, v x⟫_ℝ) volume := by
    intro a b
    have hcont : Continuous (fun x ↦ φ a x * ⟪∇ (φ b) x, v x⟫_ℝ) :=
      (hφ_c1 a).continuous.mul ((hφ_c1 b).continuous_gradient one_ne_zero |>.inner hv_c1.continuous)
    have hcs : HasCompactSupport (fun x ↦ φ a x * ⟪∇ (φ b) x, v x⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact (hφ_supp a) fun x hx ↦ ?_
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hset_eq : ∀ a b : Fin ndof,
      (∫ x in Ω, φ a x * ⟪∇ (φ b) x, v x⟫_ℝ) = ∫ x, φ a x * ⟪∇ (φ b) x, v x⟫_ℝ := by
    intro a b
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ tsupport (φ a) := fun hmem ↦ hx (hφ_sub a hmem)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hdiv_pt : ∀ x,
      spatialDiv W x = φ j x * ⟪∇ (φ i) x, v x⟫_ℝ + φ i x * ⟪∇ (φ j) x, v x⟫_ℝ := by
    intro x
    have hd_i : DifferentiableAt ℝ (φ i) x := (hφ_c1 i).differentiable one_ne_zero x
    have hd_j : DifferentiableAt ℝ (φ j) x := (hφ_c1 j).differentiable one_ne_zero x
    have hd_ij : DifferentiableAt ℝ (fun y ↦ φ i y * φ j y) x := hd_i.mul hd_j
    have hd_v : DifferentiableAt ℝ v x := hv_c1.differentiable one_ne_zero x
    change spatialDiv (fun y ↦ (φ i y * φ j y) • v y) x = _
    rw [spatialDiv_smul hd_ij hd_v, isDivergenceFree_iff.mp hv_div x, mul_zero, zero_add,
      inner_gradient_right, RCLike.conj_to_real]
    have hprod : HasFDerivAt (fun y ↦ φ i y * φ j y)
        (φ i x • fderiv ℝ (φ j) x + φ j x • fderiv ℝ (φ i) x) x :=
      hd_i.hasFDerivAt.mul hd_j.hasFDerivAt
    rw [hprod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← toDual_gradient, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  have hzero : ∫ x, spatialDiv W x = 0 :=
    integral_spatialDiv_eq_zero_of_hasCompactSupport hW_c1 hW_supp
  simp_rw [hdiv_pt] at hzero
  rw [integral_add (hterm_int j i) (hterm_int i j)] at hzero
  rw [hset_eq j i, hset_eq i j]
  linarith

/-- Every skew-symmetric real matrix `Vᵀ = -V` has identically vanishing quadratic form
`c ⬝ᵥ (V *ᵥ c) = 0`. -/
theorem quadForm_eq_zero_of_transpose_eq_neg {V : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hV : Vᵀ = -V) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (V *ᵥ c) = 0 := by
  have htr : c ⬝ᵥ (Vᵀ *ᵥ c) = c ⬝ᵥ (V *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hneg : c ⬝ᵥ (V *ᵥ c) = -(c ⬝ᵥ (V *ᵥ c)) := by
    conv_lhs => rw [← htr, hV, Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- Vanishing advection quadratic form `c ⬝ᵥ (advectionMatrix Ω v φ *ᵥ c) = 0` for divergence-free
`C¹` wind fields and compactly-supported `C¹` basis functions in `Ω`. -/
theorem advectionMatrix_quadForm_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_c1 : ContDiff ℝ 1 v) (hv_div : IsDivergenceFree v)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i)) (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_sub : ∀ i, tsupport (φ i) ⊆ Ω) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (advectionMatrix Ω v φ *ᵥ c) = 0 :=
  quadForm_eq_zero_of_transpose_eq_neg
    (advectionMatrix_transpose_eq_neg hv_c1 hv_div hφ_c1 hφ_supp hφ_sub) c

/-- Linear outflow-active finite element basis function `φ_0(x) = x 0` on `unitBox2D = (0, 1)²`,
satisfying the homogeneous Dirichlet condition on `Γ_-` while remaining nonzero on the outflow
boundary `Γ_+`. -/
def unitBoxOutflowBasis2D : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ x ↦ x 0

theorem unitBoxOutflowBasis2D_def :
    unitBoxOutflowBasis2D = fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 := by rfl

@[simp, grind =]
theorem unitBoxOutflowBasis2D_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    unitBoxOutflowBasis2D i x = x 0 := by rfl

/-- `unitBoxWind2D` is `C^∞` and divergence-free on `ℝ²`. -/
theorem contDiff_and_isDivergenceFree_unitBoxWind2D :
    ContDiff ℝ (⊤ : ℕ∞) unitBoxWind2D ∧ IsDivergenceFree unitBoxWind2D := by
  have hconst : unitBoxWind2D = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] :
      EuclideanSpace ℝ (Fin 2)) := by
    funext x
    exact unitBoxWind2D_apply x
  rw [hconst]
  exact ⟨contDiff_const, isDivergenceFree_const !₂[1, 0]⟩

private lemma hasGradientAt_unitBoxOutflowBasis2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (unitBoxOutflowBasis2D 0) (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hfn : unitBoxOutflowBasis2D 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ := by
    funext y
    rw [unitBoxOutflowBasis2D_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt

/-- Gradient identity `∇ (unitBoxOutflowBasis2D 0) x = !₂[1, 0]` for all `x ∈ ℝ²`. -/
@[simp]
theorem gradient_unitBoxOutflowBasis2D (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (unitBoxOutflowBasis2D 0) x = !₂[1, 0] :=
  (hasGradientAt_unitBoxOutflowBasis2D x).gradient

/-- Regularity, homogeneous inflow-Dirichlet boundary vanishing, and harmonicity of
`unitBoxOutflowBasis2D 0`: it is `C^∞`, vanishes identically on
`inflowBoundary unitBox2D unitBoxWind2D unitBoxNormal2D`, and satisfies
`Δ (unitBoxOutflowBasis2D 0) x = 0` everywhere. -/
theorem unitBoxOutflowBasis2D_properties :
    ContDiff ℝ (⊤ : ℕ∞) (unitBoxOutflowBasis2D 0) ∧
      (∀ x ∈ inflowBoundary unitBox2D unitBoxWind2D unitBoxNormal2D,
        unitBoxOutflowBasis2D 0 x = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), Δ (unitBoxOutflowBasis2D 0) x = 0 := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (unitBoxOutflowBasis2D 0) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have hfn : unitBoxOutflowBasis2D 0 = innerSL ℝ e₀ := by
      funext y
      rw [unitBoxOutflowBasis2D_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    rw [hfn]
    exact (innerSL ℝ e₀).contDiff
  refine ⟨hsmooth, ?_, ?_⟩
  · intro x hx
    rw [mem_inflowBoundary_iff] at hx
    rcases hx with ⟨hx_front, hx_in⟩
    have hx_nonneg : 0 ≤ x 0 := by
      have hsub : unitBox2D ⊆ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
        fun y hy ↦ (mem_unitBox2D_iff.mp hy).1.le
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
        isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      exact closure_minimal hsub hclosed hx_front.1
    have hx_nonpos : x 0 ≤ 0 := by
      rw [unitBoxWind2D_apply, unitBoxNormal2D_def] at hx_in
      split_ifs at hx_in with h1 h2 h3
      · rw [PiLp.inner_apply, Fin.sum_univ_two] at hx_in; norm_num at hx_in
      · exact h2
      · rw [PiLp.inner_apply, Fin.sum_univ_two] at hx_in; norm_num at hx_in
      · rw [PiLp.inner_apply, Fin.sum_univ_two] at hx_in; norm_num at hx_in
    rw [unitBoxOutflowBasis2D_apply]
    exact le_antisymm hx_nonpos hx_nonneg
  · intro x
    rw [← spatialDiv_gradient_eq_laplacian (hsmooth.of_le (by simp)) x]
    have hgrad_const : ∇ (unitBoxOutflowBasis2D 0) =
        fun _ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext y
      exact gradient_unitBoxOutflowBasis2D y
    rw [hgrad_const]
    exact isDivergenceFree_iff.mp (isDivergenceFree_const !₂[1, 0]) x

private lemma volume_unitBox2D_eq_one : volume unitBox2D = 1 := by
  have hp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitBox2D =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_preimage, MeasurableEquiv.coe_toLp, mem_unitBox2D_iff, Set.mem_univ_pi,
      Fin.forall_fin_two, Set.mem_Ioo]
    change (0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1) ↔
      (0 < z 0 ∧ z 0 < 1) ∧ 0 < z 1 ∧ z 1 < 1
    tauto
  rw [← hp.measure_preimage isOpen_unitBox2D_and_nonempty.1.measurableSet.nullMeasurableSet, hpre,
    volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- Exact evaluation `advectionMatrix unitBox2D unitBoxWind2D unitBoxOutflowBasis2D 0 0 = 1 / 2` on
`unitBox2D = (0, 1)²`, arising from the active outflow face `Γ_+ = {1} × (0, 1)`. -/
theorem advectionMatrix_unitBoxOutflowBasis2D_apply :
    advectionMatrix unitBox2D unitBoxWind2D unitBoxOutflowBasis2D 0 0 = 1 / 2 := by
  have hintegrand : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      unitBoxOutflowBasis2D 0 x * ⟪∇ (unitBoxOutflowBasis2D 0) x, unitBoxWind2D x⟫_ℝ) =
        fun x ↦ x 0 := by
    funext x
    rw [unitBoxOutflowBasis2D_apply, gradient_unitBoxOutflowBasis2D, unitBoxWind2D_apply,
      PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  rw [advectionMatrix_apply, hintegrand]
  have hfin : volume unitBox2D < ⊤ := by simp [volume_unitBox2D_eq_one]
  have hfact : Fact (volume unitBox2D < ⊤) := ⟨hfin⟩
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) unitBox2D :=
    integrableOn_const
  have hint_x0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) unitBox2D := by
    refine (MemLp.of_bound
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable 1 ?_).integrable
      le_rfl
    filter_upwards [ae_restrict_mem isOpen_unitBox2D_and_nonempty.1.measurableSet] with x hx
    rw [mem_unitBox2D_iff] at hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2.1.le⟩
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hmp : MeasurePreserving (fun x ↦ a - x) volume volume :=
    Measure.measurePreserving_sub_left volume a
  have hemb : MeasurableEmbedding (fun x ↦ a - x) := (Homeomorph.subLeft a).measurableEmbedding
  have hpre : (fun x ↦ a - x) ⁻¹' unitBox2D = unitBox2D := by
    ext x
    simp only [Set.mem_preimage, mem_unitBox2D_iff]
    change (0 < 1 - x 0 ∧ 1 - x 0 < 1 ∧ 0 < 1 - x 1 ∧ 1 - x 1 < 1) ↔
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsymm : (∫ x in unitBox2D, ((1 : ℝ) - x 0)) = ∫ x in unitBox2D, x 0 := by
    have heq_fn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - x 0) =
        fun x ↦ (a - x) 0 := by
      funext x
      simp [a]
    rw [heq_fn]
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb (fun y ↦ y 0) unitBox2D
  have hsum : (∫ x in unitBox2D, ((1 : ℝ) - x 0)) = 1 - ∫ x in unitBox2D, x 0 := by
    rw [integral_sub hint_one hint_x0, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, volume_unitBox2D_eq_one, ENNReal.toReal_one]
  linarith

/-- Counterexample to unconditional skew-symmetry of `advectionMatrix`: on `unitBox2D = (0, 1)²`
with smooth divergence-free wind `unitBoxWind2D` and inflow-vanishing basis
`unitBoxOutflowBasis2D`, `(advectionMatrix ...)ᵀ ≠ -advectionMatrix ...`. -/
theorem advectionMatrix_unitBoxOutflowBasis2D_not_skewSymm :
    (advectionMatrix unitBox2D unitBoxWind2D unitBoxOutflowBasis2D)ᵀ ≠
      -advectionMatrix unitBox2D unitBoxWind2D unitBoxOutflowBasis2D := by
  intro hskew
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hskew
  rw [Matrix.transpose_apply, Matrix.neg_apply, advectionMatrix_unitBoxOutflowBasis2D_apply] at h00
  norm_num at h00

/-- Outflow accretivity of `advectionMatrix` on `unitBox2D`: despite failing skew-symmetry on
`unitBoxOutflowBasis2D`, its quadratic form satisfies `0 ≤ c ⬝ᵥ (V *ᵥ c)` for every
`c : Fin 1 → ℝ`. -/
theorem advectionMatrix_unitBoxOutflowBasis2D_quadForm_nonneg (c : Fin 1 → ℝ) :
    0 ≤ c ⬝ᵥ (advectionMatrix unitBox2D unitBoxWind2D unitBoxOutflowBasis2D *ᵥ c) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one,
    advectionMatrix_unitBoxOutflowBasis2D_apply]
  nlinarith [sq_nonneg (c 0)]

end AdvectionMatrixBehavior

/-! ### 4. Mass-Matrix `L²`-Projection and Discrete Transient Source Parameter -/

section MassMatrixProjection

variable {d ndof : ℕ}

/-- Discrete mass-matrix squared norm `‖c‖_M^2 = c ⬝ᵥ (M *ᵥ c)` on `Fin ndof → ℝ`. -/
def massNormSq (M : Matrix (Fin ndof) (Fin ndof) ℝ) (c : Fin ndof → ℝ) : ℝ :=
  c ⬝ᵥ (M *ᵥ c)

theorem massNormSq_def (M : Matrix (Fin ndof) (Fin ndof) ℝ) (c : Fin ndof → ℝ) :
    massNormSq M c = c ⬝ᵥ (M *ᵥ c) := by rfl

@[simp, grind =]
theorem massNormSq_apply (M : Matrix (Fin ndof) (Fin ndof) ℝ) (c : Fin ndof → ℝ) :
    massNormSq M c = c ⬝ᵥ (M *ᵥ c) := by rfl

/-- `massNormSq M 0 = 0` for any matrix `M`. -/
theorem massNormSq_zero (M : Matrix (Fin ndof) (Fin ndof) ℝ) : massNormSq M 0 = 0 := by simp

/-- Nonnegativity `0 ≤ massNormSq M c` for positive-semidefinite `M`. -/
theorem massNormSq_nonneg {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.PosSemidef)
    (c : Fin ndof → ℝ) : 0 ≤ massNormSq M c := by
  simpa using hM.dotProduct_mulVec_nonneg c

/-- Strict positivity `0 < massNormSq M c` for positive-definite `M` and `c ≠ 0`. -/
theorem massNormSq_pos {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.PosDef)
    {c : Fin ndof → ℝ} (hc : c ≠ 0) : 0 < massNormSq M c := by
  simpa using hM.dotProduct_mulVec_pos hc

/-- Definiteness `massNormSq M c = 0 ↔ c = 0` for positive-definite `M`. -/
theorem massNormSq_eq_zero_iff {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.PosDef)
    {c : Fin ndof → ℝ} : massNormSq M c = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by simp [hc]⟩
  by_contra hc
  exact (massNormSq_pos hM hc).ne' h0

/-- For `L²(Ω)` basis functions `φ`, `massNormSq (massMatrix Ω φ) c` equals the continuous squared
`L²(Ω)` norm `∫ x in Ω, (feEval φ c x) ^ 2`. -/
theorem massNormSq_massMatrix_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, MemLp (φ i) 2 (volume.restrict Ω)) (c : Fin ndof → ℝ) :
    massNormSq (massMatrix Ω φ) c = ∫ x in Ω, (feEval φ c x) ^ 2 :=
  massMatrix_quadForm_eq hφ c

/-- Galerkin `L²`-projection right-hand side vector
`(l2ProjRhs Ω φ g) i = ∫ x in Ω, φ i x * g x`. -/
def l2ProjRhs (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin ndof) : ℝ :=
  ∫ x in Ω, φ i x * g x

theorem l2ProjRhs_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2ProjRhs Ω φ g = fun i ↦ ∫ x in Ω, φ i x * g x := by rfl

@[simp, grind =]
theorem l2ProjRhs_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin ndof) :
    l2ProjRhs Ω φ g i = ∫ x in Ω, φ i x * g x := by rfl

/-- Coefficient vector `l2ProjCoeff Ω φ g = (massMatrix Ω φ)⁻¹ *ᵥ l2ProjRhs Ω φ g` of the `L²(Ω)`
projection of `g` onto the finite element ansatz space. -/
def l2ProjCoeff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Fin ndof → ℝ :=
  (massMatrix Ω φ)⁻¹ *ᵥ l2ProjRhs Ω φ g

theorem l2ProjCoeff_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2ProjCoeff Ω φ g = (massMatrix Ω φ)⁻¹ *ᵥ l2ProjRhs Ω φ g := by rfl

@[simp]
theorem l2ProjCoeff_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin ndof) :
    l2ProjCoeff Ω φ g i = ((massMatrix Ω φ)⁻¹ *ᵥ l2ProjRhs Ω φ g) i := by rfl

/-- Projected finite element function `l2ProjFun Ω φ g = feEval φ (l2ProjCoeff Ω φ g)` in
`ansatzSubmodule φ`. -/
def l2ProjFun (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  feEval φ (l2ProjCoeff Ω φ g) x

theorem l2ProjFun_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l2ProjFun Ω φ g x = feEval φ (l2ProjCoeff Ω φ g) x := by rfl

@[simp, grind =]
theorem l2ProjFun_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l2ProjFun Ω φ g x = feEval φ (l2ProjCoeff Ω φ g) x := by rfl

/-- `l2ProjFun Ω φ g` belongs to `ansatzSubmodule φ`. -/
theorem l2ProjFun_mem_ansatzSubmodule (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2ProjFun Ω φ g ∈ ansatzSubmodule φ :=
  feEval_mem_ansatzSubmodule φ (l2ProjCoeff Ω φ g)

/-- Discrete contaminant source shape vector `𝒮^h(xs, r)` obtained by `L²(Ω)` mass-matrix
projection of `ansatzSource xs r ε`. -/
def ansatzSourceDiscrete (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ)
    (xs : EuclideanSpace ℝ (Fin d)) : Fin ndof → ℝ :=
  l2ProjCoeff Ω φ (ansatzSource xs r ε)

theorem ansatzSourceDiscrete_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ)
    (xs : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceDiscrete Ω φ r ε xs = l2ProjCoeff Ω φ (ansatzSource xs r ε) := by rfl

@[simp, grind =]
theorem ansatzSourceDiscrete_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ)
    (xs : EuclideanSpace ℝ (Fin d)) (i : Fin ndof) :
    ansatzSourceDiscrete Ω φ r ε xs i = l2ProjCoeff Ω φ (ansatzSource xs r ε) i := by rfl

/-- Discrete transient source parameter `m^n = γ_λ(dt * n) • 𝒮^h(γ_{x_s}(dt * n), r)` at discrete
time step `n`. -/
def discreteTransientParam (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε dt : ℝ)
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) : Fin ndof → ℝ :=
  (γ (dt * (n : ℝ))).1 • ansatzSourceDiscrete Ω φ r ε (γ (dt * (n : ℝ))).2

theorem discreteTransientParam_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε dt : ℝ)
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    discreteTransientParam Ω φ r ε dt γ n =
      (γ (dt * (n : ℝ))).1 • ansatzSourceDiscrete Ω φ r ε (γ (dt * (n : ℝ))).2 := by rfl

@[simp, grind =]
theorem discreteTransientParam_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε dt : ℝ)
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin ndof) :
    discreteTransientParam Ω φ r ε dt γ n i =
      (γ (dt * (n : ℝ))).1 * ansatzSourceDiscrete Ω φ r ε (γ (dt * (n : ℝ))).2 i := by
  simp [discreteTransientParam_def]

/-- Galerkin normal equation for `l2ProjCoeff`: on an open domain `Ω` with nodal Lagrange basis `φ`,
`massMatrix Ω φ *ᵥ l2ProjCoeff Ω φ g = l2ProjRhs Ω φ g`. -/
theorem massMatrix_mulVec_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    massMatrix Ω φ *ᵥ l2ProjCoeff Ω φ g = l2ProjRhs Ω φ g := by
  have hdet : IsUnit (massMatrix Ω φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_massMatrix hΩ hbasis)
  rw [l2ProjCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Galerkin `L²(Ω)` orthogonality of the projection residual `feEval φ (l2ProjCoeff Ω φ g) - g`
against every test vector `w : Fin ndof → ℝ`. -/
theorem galerkin_orthogonality_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (w : Fin ndof → ℝ) :
    ∫ x in Ω, feEval φ w x * (feEval φ (l2ProjCoeff Ω φ g) x - g x) = 0 := by
  set c₀ := l2ProjCoeff Ω φ g
  have hnorm_eq := massMatrix_mulVec_l2ProjCoeff hΩ hbasis g
  have hint_res : ∀ i : Fin ndof,
      Integrable (fun x ↦ w i * (φ i x * (feEval φ c₀ x - g x))) (volume.restrict Ω) := by
    intro i
    have hres_lp : MemLp (fun x ↦ feEval φ c₀ x - g x) 2 (volume.restrict Ω) :=
      (memLp_feEval hbasis.2.2.1 c₀).sub hg
    exact ((hbasis.2.2.1 i).integrable_mul hres_lp).const_mul (w i)
  have hexpand : (fun x ↦ feEval φ w x * (feEval φ c₀ x - g x)) =
      fun x ↦ ∑ i : Fin ndof, w i * (φ i x * (feEval φ c₀ x - g x)) := by
    funext x
    simp only [feEval_apply, Finset.sum_mul, mul_assoc]
  rw [hexpand, integral_finsetSum Finset.univ fun i _ ↦ hint_res i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have hint_lhs : Integrable (fun x ↦ φ i x * feEval φ c₀ x) (volume.restrict Ω) :=
    (hbasis.2.2.1 i).integrable_mul (memLp_feEval hbasis.2.2.1 c₀)
  have hint_rhs : Integrable (fun x ↦ φ i x * g x) (volume.restrict Ω) :=
    (hbasis.2.2.1 i).integrable_mul hg
  have hsub_fn : (fun x ↦ φ i x * (feEval φ c₀ x - g x)) =
      fun x ↦ φ i x * feEval φ c₀ x - φ i x * g x := by funext x; ring
  rw [hsub_fn, integral_sub hint_lhs hint_rhs]
  have hlhs_sum : (∫ x in Ω, φ i x * feEval φ c₀ x) = (massMatrix Ω φ *ᵥ c₀) i := by
    have hfn : (fun x ↦ φ i x * feEval φ c₀ x) =
        fun x ↦ ∑ j : Fin ndof, (φ i x * φ j x) * c₀ j := by
      funext x
      rw [feEval_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_ij : ∀ j : Fin ndof,
        Integrable (fun x ↦ (φ i x * φ j x) * c₀ j) (volume.restrict Ω) :=
      fun j ↦ ((hbasis.2.2.1 i).integrable_mul (hbasis.2.2.1 j)).mul_const (c₀ j)
    rw [hfn, integral_finsetSum Finset.univ fun j _ ↦ hint_ij j]
    simp [Matrix.mulVec, dotProduct, integral_mul_const]
  rw [hlhs_sum, congrFun hnorm_eq i, l2ProjRhs_apply, sub_self, mul_zero]

/-- Exact `L²(Ω)` Pythagorean identity for `l2ProjCoeff`: for every `g ∈ L²(Ω)` and every
coefficient vector `c : Fin ndof → ℝ`,
`∫ x in Ω, (feEval φ c x - g x) ^ 2 =
  ∫ x in Ω, (feEval φ (l2ProjCoeff Ω φ g) x - g x) ^ 2 +
    massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g)`. -/
theorem l2_pythagorean_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (c : Fin ndof → ℝ) :
    (∫ x in Ω, (feEval φ c x - g x) ^ 2) =
      (∫ x in Ω, (feEval φ (l2ProjCoeff Ω φ g) x - g x) ^ 2) +
        massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g) := by
  set c₀ := l2ProjCoeff Ω φ g
  set w := c - c₀
  have hres_lp : MemLp (fun x ↦ feEval φ c₀ x - g x) 2 (volume.restrict Ω) :=
    (memLp_feEval hbasis.2.2.1 c₀).sub hg
  have hw_lp : MemLp (feEval φ w) 2 (volume.restrict Ω) := memLp_feEval hbasis.2.2.1 w
  have hint1 : Integrable (fun x ↦ (feEval φ c₀ x - g x) ^ 2) (volume.restrict Ω) :=
    hres_lp.integrable_sq
  have hint2 : Integrable (fun x ↦ 2 * (feEval φ w x * (feEval φ c₀ x - g x)))
      (volume.restrict Ω) :=
    (hw_lp.integrable_mul hres_lp).const_mul 2
  have hint12 : Integrable
      (fun x ↦ (feEval φ c₀ x - g x) ^ 2 + 2 * (feEval φ w x * (feEval φ c₀ x - g x)))
      (volume.restrict Ω) :=
    hint1.add hint2
  have hint3 : Integrable (fun x ↦ (feEval φ w x) ^ 2) (volume.restrict Ω) :=
    hw_lp.integrable_sq
  have hpt : (fun x ↦ (feEval φ c x - g x) ^ 2) =
      fun x ↦ ((feEval φ c₀ x - g x) ^ 2 + 2 * (feEval φ w x * (feEval φ c₀ x - g x))) +
        (feEval φ w x) ^ 2 := by
    funext x
    have hsplit : feEval φ c x - g x = (feEval φ c₀ x - g x) + feEval φ w x := by
      have hw_eq : feEval φ w x = feEval φ c x - feEval φ c₀ x := feEval_sub φ c c₀ x
      linarith
    rw [hsplit]
    ring
  rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
    galerkin_orthogonality_l2ProjCoeff hΩ hbasis hg w, mul_zero, add_zero,
    massNormSq_massMatrix_eq hbasis.2.2.1 w]

/-- Global minimization of the `L²(Ω)` approximation error by `l2ProjCoeff Ω φ g`. -/
theorem isMinOn_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    IsMinOn (fun c : Fin ndof → ℝ ↦ ∫ x in Ω, (feEval φ c x - g x) ^ 2)
      Set.univ (l2ProjCoeff Ω φ g) := by
  intro c _
  change (∫ x in Ω, (feEval φ (l2ProjCoeff Ω φ g) x - g x) ^ 2) ≤
    ∫ x in Ω, (feEval φ c x - g x) ^ 2
  rw [l2_pythagorean_l2ProjCoeff hΩ hbasis hg c]
  linarith [massNormSq_nonneg (massMatrix_posSemidef hbasis.2.2.1) (c - l2ProjCoeff Ω φ g)]

/-- Strict global minimization: for every `c ≠ l2ProjCoeff Ω φ g`, the `L²(Ω)` squared error at
`l2ProjCoeff Ω φ g` is strictly smaller than at `c`. -/
theorem lt_of_ne_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {c : Fin ndof → ℝ} (hne : c ≠ l2ProjCoeff Ω φ g) :
    (∫ x in Ω, (feEval φ (l2ProjCoeff Ω φ g) x - g x) ^ 2) <
      ∫ x in Ω, (feEval φ c x - g x) ^ 2 := by
  rw [l2_pythagorean_l2ProjCoeff hΩ hbasis hg c]
  have hpos : 0 < massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g) :=
    massNormSq_pos (massMatrix_posDef hΩ hbasis) (sub_ne_zero.mpr hne)
  linarith

/-- Uniqueness of the `L²(Ω)` minimizer: any coefficient vector `c` achieving at most the `L²(Ω)`
error of every competitor `c'` equals `l2ProjCoeff Ω φ g`. -/
theorem eq_l2ProjCoeff_of_forall_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {c : Fin ndof → ℝ}
    (hmin : ∀ c' : Fin ndof → ℝ,
      (∫ x in Ω, (feEval φ c x - g x) ^ 2) ≤ ∫ x in Ω, (feEval φ c' x - g x) ^ 2) :
    c = l2ProjCoeff Ω φ g := by
  by_contra hne
  exact (lt_of_ne_l2ProjCoeff hΩ hbasis hg hne).not_ge (hmin (l2ProjCoeff Ω φ g))

/-- Unique minimization of the discrete mass-matrix distance
`c ↦ massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g)` at `c = l2ProjCoeff Ω φ g`. -/
theorem isMinOn_massNormSq_sub_l2ProjCoeff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMinOn (fun c : Fin ndof → ℝ ↦ massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g))
      Set.univ (l2ProjCoeff Ω φ g) ∧
      ∀ c : Fin ndof → ℝ,
        (∀ c' : Fin ndof → ℝ,
          massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g) ≤
            massNormSq (massMatrix Ω φ) (c' - l2ProjCoeff Ω φ g)) →
        c = l2ProjCoeff Ω φ g := by
  have hpd := massMatrix_posDef hΩ hbasis
  refine ⟨fun c _ ↦ ?_, fun c hmin ↦ ?_⟩
  · change massNormSq (massMatrix Ω φ) (l2ProjCoeff Ω φ g - l2ProjCoeff Ω φ g) ≤
      massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g)
    rw [sub_self, massNormSq_zero]
    exact massNormSq_nonneg hpd.posSemidef _
  · have hle := hmin (l2ProjCoeff Ω φ g)
    rw [sub_self, massNormSq_zero] at hle
    have hzero : massNormSq (massMatrix Ω φ) (c - l2ProjCoeff Ω φ g) = 0 :=
      le_antisymm hle (massNormSq_nonneg hpd.posSemidef _)
    exact sub_eq_zero.mp ((massNormSq_eq_zero_iff hpd).mp hzero)

/-- Galerkin normal equation specialized to `ansatzSourceDiscrete`. -/
theorem massMatrix_mulVec_ansatzSourceDiscrete {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (r ε : ℝ) (xs : EuclideanSpace ℝ (Fin d)) :
    massMatrix Ω φ *ᵥ ansatzSourceDiscrete Ω φ r ε xs =
      l2ProjRhs Ω φ (ansatzSource xs r ε) :=
  massMatrix_mulVec_l2ProjCoeff hΩ hbasis (ansatzSource xs r ε)

/-- Galerkin normal equation specialized to `discreteTransientParam`:
`massMatrix Ω φ *ᵥ discreteTransientParam Ω φ r ε dt γ n =
  (γ (dt * n)).1 • l2ProjRhs Ω φ (ansatzSource (γ (dt * n)).2 r ε)`. -/
theorem massMatrix_mulVec_discreteTransientParam {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (r ε dt : ℝ) (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    massMatrix Ω φ *ᵥ discreteTransientParam Ω φ r ε dt γ n =
      (γ (dt * (n : ℝ))).1 • l2ProjRhs Ω φ (ansatzSource (γ (dt * (n : ℝ))).2 r ε) := by
  rw [discreteTransientParam_def, Matrix.mulVec_smul,
    massMatrix_mulVec_ansatzSourceDiscrete hΩ hbasis r ε]

/-- Exact `L²(Ω)` Pythagorean identity and unique global minimization for `ansatzSourceDiscrete` on
any bounded open domain `Ω`. -/
theorem ansatzSourceDiscrete_unique_l2_minimizer {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (r ε : ℝ) (xs : EuclideanSpace ℝ (Fin d)) :
    (∀ c : Fin ndof → ℝ,
      (∫ x in Ω, (feEval φ c x - ansatzSource xs r ε x) ^ 2) =
        (∫ x in Ω, (feEval φ (ansatzSourceDiscrete Ω φ r ε xs) x - ansatzSource xs r ε x) ^ 2) +
          massNormSq (massMatrix Ω φ) (c - ansatzSourceDiscrete Ω φ r ε xs)) ∧
      IsMinOn (fun c : Fin ndof → ℝ ↦ ∫ x in Ω, (feEval φ c x - ansatzSource xs r ε x) ^ 2)
        Set.univ (ansatzSourceDiscrete Ω φ r ε xs) ∧
      ∀ c : Fin ndof → ℝ,
        (∀ c' : Fin ndof → ℝ,
          (∫ x in Ω, (feEval φ c x - ansatzSource xs r ε x) ^ 2) ≤
            ∫ x in Ω, (feEval φ c' x - ansatzSource xs r ε x) ^ 2) →
        c = ansatzSourceDiscrete Ω φ r ε xs := by
  have hg : MemLp (ansatzSource xs r ε) 2 (volume.restrict Ω) :=
    memLp_ansatzSource xs r ε hΩ_bdd
  refine ⟨fun c ↦ ?_, ?_, fun c hmin ↦ ?_⟩
  · exact l2_pythagorean_l2ProjCoeff hΩ hbasis hg c
  · exact isMinOn_l2ProjCoeff hΩ hbasis hg
  · exact eq_l2ProjCoeff_of_forall_le hΩ hbasis hg hmin

/-- Joint benchmark consistency on the bounded open two-dimensional domain `campusDomain2D`: for
every finite dimension `ndof : ℕ` and divergence-free `C¹` wind field `v`, there exist `ndof`
nodes and `C^∞` compactly-supported nodal Lagrange basis functions on `campusDomain2D` such that
the mass matrix is strictly positive definite, the stiffness matrix is positive semidefinite, the
advection matrix is skew-symmetric, and `ansatzSourceDiscrete` uniquely minimizes the `L²` source
projection error. -/
theorem campusDomain2D_fem_benchmark_consistency (ndof : ℕ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv_c1 : ContDiff ℝ 1 v) (hv_div : IsDivergenceFree v) :
    ∃ (nodes : Fin ndof → EuclideanSpace ℝ (Fin 2))
      (φ : Fin ndof → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsNodalLagrangeBasis campusDomain2D nodes φ ∧
        (massMatrix campusDomain2D φ).PosDef ∧
        (stiffnessMatrix campusDomain2D φ).PosSemidef ∧
        (advectionMatrix campusDomain2D v φ)ᵀ = -advectionMatrix campusDomain2D v φ ∧
        IsMinOn
          (fun c : Fin ndof → ℝ ↦
            ∫ x in campusDomain2D,
              (feEval φ c x -
                ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold x) ^ 2)
          Set.univ
          (ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold
            campusCenter1) := by
  have hcamp := campusDomain2D_literal_collapse_and_repaired_sep
  have hΩ_open : IsOpen campusDomain2D := hcamp.1
  have hΩ_bdd : Bornology.IsBounded campusDomain2D := hcamp.2.1
  have hΩ_ne : campusDomain2D.Nonempty := ⟨campusCenter1, hcamp.2.2.1⟩
  obtain ⟨nodes, φ, hbasis, hsmooth, hcsupp, htsupp⟩ :=
    exists_isNodalLagrangeBasis_of_nonempty hΩ_open hΩ_ne ndof
  have hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ (hsmooth i).of_le (by simp)
  have hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict campusDomain2D) :=
    fun i ↦ ((hcsupp i).memLp_gradient (hφ_c1 i)).restrict campusDomain2D
  refine ⟨nodes, φ, hbasis, massMatrix_posDef hΩ_open hbasis, stiffnessMatrix_posSemidef hgrad,
    advectionMatrix_transpose_eq_neg hv_c1 hv_div hφ_c1 hcsupp htsupp,
    (ansatzSourceDiscrete_unique_l2_minimizer hΩ_open hΩ_bdd hbasis
      campusSourceRadius campusSourceThreshold campusCenter1).2.1⟩

end MassMatrixProjection

end Papers.arxiv_2603_12969
