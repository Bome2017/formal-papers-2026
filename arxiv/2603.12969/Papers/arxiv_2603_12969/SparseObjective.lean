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

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2603_12969.DiscreteDynamics
public import Papers.arxiv_2603_12969.FiniteElement
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Radon Atomic Sources, Sparse `ℓ₁` Subproblem, KKT Optimality, and Temporal Bias

This module bridges the continuous spatial finite-element discretization (`FiniteElement`) with the
implicit-Euler SUPG forward-adjoint dynamics (`DiscreteDynamics`), formalizes positive atomic Radon
source measures and candidate source parameterizations, and establishes global existence,
observable-and-`ℓ₁` uniqueness, KKT complementarity, active-point dual scoring, and the late
activation temporal bias for `arXiv:2603.12969v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12969.isUnit_fem_forwardStepMatrix`, `isUnit_fem_adjointStepMatrix`,
  `fem_discretePto_adjoint_duality`, `campusDomain2D_fem_literalInit_duality_fails`: bridge from
  spatial Lebesgue-integral finite-element matrices `(massMatrix Ω φ, advectionMatrix Ω v φ,
  stiffnessMatrix Ω φ, supgMatrix Ω κ v φ)` to discrete SUPG step invertibility, exact space-time
  adjoint duality, and the two-dimensional integral-matrix separation witness on `campusDomain2D`.
* `Papers.arxiv_2603_12969.atomicSourceMeasure`, `integral_atomicSourceMeasure`,
  `totalMass_atomicSourceMeasure`, `paramToSourceTerm`, `paramToSourceLM`, `femParamToSourceTerm`:
  finite positive Dirac-sum Radon measures on `EuclideanSpace ℝ (Fin d)`, shape-integral evaluation
  recovering candidate linear combinations, total-mass `ℓ₁` identity, and the discrete candidate-to-
  source linear parameterization.
* `Papers.arxiv_2603_12969.l1NormVec`, `totalL1Penalty`, `IsNonnegIntensity`,
  `nonnegIntensityCone`, `finiteSubproblemObj`, `fullSparseObjective`, `candidateDualScore`:
  `ℓ₁`-regularized finite-candidate and admissible-source sparse inversion objectives together with
  the negative misfit directional derivative (`candidateDualScore`) and its adjoint-component
  representation.
* `Papers.arxiv_2603_12969.exists_isMinOn_nonneg_finiteSubproblemObj`,
  `exists_isMinOn_univ_finiteSubproblemObj`,
  `pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj`,
  `existsUnique_isMinOn_nonneg_of_injective`,
  `exists_multiple_minimizers_of_duplicate_candidates`: coercivity, sublevel compactness,
  unconditional global minimizer existence on `nonnegIntensityCone` and `Set.univ`, universal
  uniqueness of the reconstructed sensor observation and `ℓ₁` intensity budget across all convex
  minimizers, strict convexity / unique minimizer under forward-observable injectivity, and
  non-uniqueness under duplicate candidate observables.
* `Papers.arxiv_2603_12969.finiteSubproblemObj_sub_eq_taylor`,
  `isMinOn_nonneg_finiteSubproblemObj_iff_kkt`, `zero_isMinOn_nonneg_iff`,
  `temporalAttenuation_shifts_minimizer_to_later_step`: exact quadratic Taylor expansion, necessary
  and sufficient KKT complementarity characterization on `nonnegIntensityCone`, zero-source
  sparsity threshold, and rigorous proof that strict observable attenuation (`0 ≤ θ < 1`) forces
  every global minimizer in `nonnegIntensityCone` to assign zero intensity to the attenuated step.

## Source correspondence

* Section 2.2, Equations `\label{eq:forward_equation_d}` and `\label{eq:dis_adj}` specialized to
  spatial finite-element matrices `M`, `V`, `K`, `S`: `isUnit_fem_forwardStepMatrix`,
  `isUnit_fem_adjointStepMatrix`, `fem_discretePto_adjoint_duality`,
  `campusDomain2D_fem_literalInit_duality_fails`.
* Sections 2.2--2.3, positive Radon / atomic source representation and Equation
  `\label{eq:parametertosourceterm}` (lines 293--323): `atomicSourceMeasure`,
  `integral_atomicSourceMeasure`, `totalMass_atomicSourceMeasure`, `paramToSourceTerm`,
  `paramToSourceLM`, `femParamToSourceTerm`.
* Sections 2.2--2.3, Equations `\label{eq:objective}`,
  and Algorithm 1 (`\label{alg:pdap}`, lines 298--396): `l1NormVec`, `totalL1Penalty`,
  `IsNonnegIntensity`, `nonnegIntensityCone`, `finiteSubproblemObj`, `fullSparseObjective`,
  `candidateDualScore`, `exists_isMinOn_nonneg_finiteSubproblemObj`,
  `pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj`, `existsUnique_isMinOn_nonneg_of_injective`,
  `isMinOn_nonneg_finiteSubproblemObj_iff_kkt`, `zero_isMinOn_nonneg_iff`.
* Sections 1 and 3, systematic shift of `ℓ₁`-regularized reconstructions toward later activation
  times (lines 79 and 471): `temporalAttenuation_shifts_minimizer_to_later_step`.

## Formalization Notes

* On the two-dimensional benchmark ball `campusDomain2D = B(0, 100) ⊆ ℝ²` with divergence-free wind
  `unitBoxWind2D` and genuine Lebesgue-integral finite-element matrices `(massMatrix,
  advectionMatrix, stiffnessMatrix, supgMatrix)`, the literal prose condition `q_{n=0} = 0` after
  Equation `\label{eq:dis_adj}` is incompatible with `q^{N_T} = 0` and violates discrete space-time
  adjoint duality, whereas `discreteAdjointLM` (`q^{N_T} = 0`) satisfies duality identically
  (`campusDomain2D_fem_literalInit_duality_fails`).
* Section 2.3 (lines 305--310) motivates passing to positive Radon measures for *"the existence and
  uniqueness of a minimizer of `\eqref{eq:finitealgo}`"*. While global existence holds
  unconditionally for `α > 0` (`exists_isMinOn_nonneg_finiteSubproblemObj`) and both the
  reconstructed observation `ℱ^h(m[x, λ])` and total `ℓ₁` mass are uniquely determined across all
  minimizers (`pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj`), intensity-vector uniqueness holds
  under injectivity of `ℱ^h ∘ m[x, ·]` (`existsUnique_isMinOn_nonneg_of_injective`) and fails when
  distinct candidates share a nonzero observable image
  (`exists_multiple_minimizers_of_duplicate_candidates`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_12969

open Matrix MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace Laplacian Topology

/-! ### 1. Spatial FEM to Discrete SUPG Dynamics Bridge & 2D Integral-Matrix Separation -/

section FemDiscreteBridge

variable {d ndof NT Nobs : ℕ}

/-- Accretivity of `advectionMatrix Ω v φ` whenever `v` is `C¹` and divergence-free and every basis
function `φ i` is `C¹` with compact support contained in `Ω`. -/
theorem isAccretiveMatrix_advectionMatrix_of_compactSupport {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_c1 : ContDiff ℝ 1 v) (hv_div : IsDivergenceFree v)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i)) (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_sub : ∀ i, tsupport (φ i) ⊆ Ω) : IsAccretiveMatrix (advectionMatrix Ω v φ) :=
  isAccretiveMatrix_of_skewSymm (advectionMatrix_transpose_eq_neg hv_c1 hv_div hφ_c1 hφ_supp hφ_sub)

/-- Accretivity of `supgMatrix Ω κ v φ` whenever `Ω` is measurable, `Δ (φ j) = 0` on `Ω`, and each
streamline derivative belongs to `L²(Ω)`. -/
theorem isAccretiveMatrix_supgMatrix_of_laplacian_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ} (hΔ : ∀ j, ∀ x ∈ Ω, Δ (φ j) x = 0)
    (hvφ : ∀ i, MemLp (fun x ↦ ⟪∇ (φ i) x, v x⟫_ℝ) 2 (volume.restrict Ω)) :
    IsAccretiveMatrix (supgMatrix Ω κ v φ) :=
  isAccretiveMatrix_of_posSemidef (supgMatrix_posSemidef_of_laplacian_eq_zero hΩ κ v hΔ hvφ)

/-- Invertibility (`IsUnit`) of the implicit-Euler SUPG forward step matrix assembled from genuine
spatial finite-element matrices `(massMatrix Ω φ, advectionMatrix Ω v φ, stiffnessMatrix Ω φ,
supgMatrix Ω κ v φ)` on an open domain `Ω`. -/
theorem isUnit_fem_forwardStepMatrix {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)} {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dt κ τ : ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω))
    (hV : IsAccretiveMatrix (advectionMatrix Ω v φ)) (hS : IsAccretiveMatrix (supgMatrix Ω κ v φ))
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    IsUnit (forwardStepMatrix (massMatrix Ω φ) (advectionMatrix Ω v φ)
      (stiffnessMatrix Ω φ) (supgMatrix Ω κ v φ) dt κ τ) :=
  isUnit_forwardStepMatrix (massMatrix_posDef hΩ hbasis) (stiffnessMatrix_posSemidef hgrad)
    hS hV hdt hκ hτ

/-- Invertibility (`IsUnit`) of the backward-Euler SUPG adjoint step matrix assembled from genuine
spatial finite-element matrices `(massMatrix Ω φ, advectionMatrix Ω v φ, stiffnessMatrix Ω φ,
supgMatrix Ω κ v φ)` on an open domain `Ω`. -/
theorem isUnit_fem_adjointStepMatrix {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)} {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dtBar κ τ : ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω))
    (hV : IsAccretiveMatrix (advectionMatrix Ω v φ)) (hS : IsAccretiveMatrix (supgMatrix Ω κ v φ))
    (hdt : 0 ≤ dtBar) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    IsUnit (adjointStepMatrix (massMatrix Ω φ) (advectionMatrix Ω v φ)
      (stiffnessMatrix Ω φ) (supgMatrix Ω κ v φ) dtBar κ τ) :=
  isUnit_adjointStepMatrix (massMatrix_posDef hΩ hbasis) (stiffnessMatrix_posSemidef hgrad)
    hS hV hdt hκ hτ

/-- Standard Galerkin (`τ = 0`) invertibility of `forwardStepMatrix` on spatial finite-element
matrices, requiring no accretivity assumption on `supgMatrix`. -/
theorem isUnit_fem_forwardStepMatrix_zero_tau {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)} {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dt κ : ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω))
    (hV : IsAccretiveMatrix (advectionMatrix Ω v φ)) (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) :
    IsUnit (forwardStepMatrix (massMatrix Ω φ) (advectionMatrix Ω v φ)
      (stiffnessMatrix Ω φ) (supgMatrix Ω κ v φ) dt κ 0) := by
  rw [forwardStepMatrix_zero_tau, ← forwardStepMatrix_zero_tau (massMatrix Ω φ)
    (advectionMatrix Ω v φ) (stiffnessMatrix Ω φ) 0 dt κ]
  exact isUnit_forwardStepMatrix (massMatrix_posDef hΩ hbasis) (stiffnessMatrix_posSemidef hgrad)
    isAccretiveMatrix_zero hV hdt hκ le_rfl

/-- Exact discrete SUPG space-time adjoint duality specialized directly to the spatial
finite-element matrices `(massMatrix Ω φ, advectionMatrix Ω v φ, stiffnessMatrix Ω φ,
supgMatrix Ω κ v φ)` on an open domain `Ω`. -/
theorem fem_discretePto_adjoint_duality {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin ndof → EuclideanSpace ℝ (Fin d)} {φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dt κ τ : ℝ}
    (hΩ : IsOpen Ω) (hbasis : IsNodalLagrangeBasis Ω nodes φ)
    (hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict Ω))
    (hV : IsAccretiveMatrix (advectionMatrix Ω v φ)) (hS : IsAccretiveMatrix (supgMatrix Ω κ v φ))
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM (massMatrix Ω φ) (advectionMatrix Ω v φ)
        (stiffnessMatrix Ω φ) (supgMatrix Ω κ v φ) dt κ τ ηProj m, yMisfit⟫_ℝ =
      ∑ n : Fin NT, dt * (m n.castSucc ⬝ᵥ ((massMatrix Ω φ + τ • advectionMatrix Ω v φ) *ᵥ
        discreteAdjointLM (massMatrix Ω φ) (advectionMatrix Ω v φ)
          (stiffnessMatrix Ω φ) (supgMatrix Ω κ v φ) dt κ τ ηProj yMisfit n.castSucc)) :=
  discretePtoLM_inner_eq_adjoint_pairing_of_posDef
    (massMatrix_posDef hΩ hbasis) (stiffnessMatrix_posSemidef hgrad) hS hV hdt hκ hτ ηProj m yMisfit

/-- Genuine two-dimensional Lebesgue-integral finite-element witness on `campusDomain2D = B(0, 100)`
(`d = 2`, `ndof = 2`) with divergence-free wind `unitBoxWind2D`, `dt = 1`, `κ = 1 / 100`, and
`τ = 0`: for smooth compactly-supported nodal Lagrange basis functions `φ`, the literal initial
condition `IsDiscreteAdjointLiteralInit` (`q_{n=0} = 0`) is incompatible with `q (Fin.last 1) = 0`,
admits a unique forward-marched trajectory `qLit`, and violates discrete adjoint duality on `qLit`
while `discreteAdjointLM` satisfies duality identically for every discrete source `m`. -/
theorem campusDomain2D_fem_literalInit_duality_fails :
    let dt : ℝ := 1
    let κ : ℝ := 1 / 100
    let ηProj : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
    let yMisfit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∃ (nodes : Fin 2 → EuclideanSpace ℝ (Fin 2)) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsNodalLagrangeBasis campusDomain2D nodes φ ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧ (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ campusDomain2D) ∧
      let M := massMatrix campusDomain2D φ
      let V := advectionMatrix campusDomain2D unitBoxWind2D φ
      let K := stiffnessMatrix campusDomain2D φ
      let S := supgMatrix campusDomain2D κ unitBoxWind2D φ
      M.PosDef ∧ K.PosSemidef ∧ Vᵀ = -V ∧
      (¬ ∃ q : Fin 2 → Fin 2 → ℝ, q (Fin.last 1) = 0 ∧
        IsDiscreteAdjointLiteralInit M V K S dt κ 0 (adjointNodalMisfit ηProj yMisfit) q) ∧
      (∃! qLit : Fin 2 → Fin 2 → ℝ,
        IsDiscreteAdjointLiteralInit M V K S dt κ 0 (adjointNodalMisfit ηProj yMisfit) qLit) ∧
      (∀ qLit : Fin 2 → Fin 2 → ℝ,
        IsDiscreteAdjointLiteralInit M V K S dt κ 0 (adjointNodalMisfit ηProj yMisfit) qLit →
        ∃ m : Fin 2 → Fin 2 → ℝ, ⟪discretePtoLM M V K S dt κ 0 ηProj m, yMisfit⟫_ℝ ≠
          ∑ n : Fin 1, dt * (m n.castSucc ⬝ᵥ ((M + (0 : ℝ) • V) *ᵥ qLit n.castSucc))) ∧
      (∀ m : Fin 2 → Fin 2 → ℝ, ⟪discretePtoLM M V K S dt κ 0 ηProj m, yMisfit⟫_ℝ =
        ∑ n : Fin 1, dt * (m n.castSucc ⬝ᵥ ((M + (0 : ℝ) • V) *ᵥ
          discreteAdjointLM M V K S dt κ 0 ηProj yMisfit n.castSucc))) := by
  intro dt κ ηProj yMisfit
  have hcamp := campusDomain2D_literal_collapse_and_repaired_sep
  have hΩ_open : IsOpen campusDomain2D := hcamp.1
  obtain ⟨nodes, φ, hbasis, hsmooth, hcsupp, htsupp⟩ :=
    exists_isNodalLagrangeBasis_of_nonempty hΩ_open ⟨campusCenter1, hcamp.2.2.1⟩ 2
  let M := massMatrix campusDomain2D φ
  let V := advectionMatrix campusDomain2D unitBoxWind2D φ
  let K := stiffnessMatrix campusDomain2D φ
  let S := supgMatrix campusDomain2D κ unitBoxWind2D φ
  have hM : M.PosDef := massMatrix_posDef hΩ_open hbasis
  have hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ (hsmooth i).of_le (by simp)
  have hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict campusDomain2D) :=
    fun i ↦ ((hcsupp i).memLp_gradient (hφ_c1 i)).restrict campusDomain2D
  have hK : K.PosSemidef := stiffnessMatrix_posSemidef hgrad
  have hwind := contDiff_and_isDivergenceFree_unitBoxWind2D
  have hV_skew : Vᵀ = -V :=
    advectionMatrix_transpose_eq_neg (hwind.1.of_le (by simp)) hwind.2 hφ_c1 hcsupp htsupp
  have hV_acc : IsAccretiveMatrix V := isAccretiveMatrix_of_skewSymm hV_skew
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hA : IsUnit (forwardStepMatrix M V K S dt κ 0) :=
    isUnit_fem_forwardStepMatrix_zero_tau hΩ_open hbasis hgrad hV_acc hdt_pos.le (by norm_num [κ])
  have hB : IsUnit (supgTestMass M V 0) := isUnit_supgTestMass hM hV_acc le_rfl
  have hMV : IsUnit (M + (0 : ℝ) • V) := isUnit_mass_add_smul_advection hM hV_acc le_rfl
  have hy0_ne : adjointNodalMisfit ηProj yMisfit 0 ≠ 0 := by
    intro h0
    have hval : adjointNodalMisfit ηProj yMisfit 0 0 = 0 := congrFun h0 0
    rw [adjointNodalMisfit_apply_node, Fin.sum_univ_one] at hval
    norm_num [ηProj, yMisfit] at hval
  refine ⟨nodes, φ, hbasis, hsmooth, hcsupp, htsupp, hM, hK, hV_skew,
    not_exists_terminal_and_isDiscreteAdjointLiteralInit hM.isUnit hy0_ne,
    existsUnique_isDiscreteAdjointLiteralInit hMV _, fun qLit hqLit ↦ ?_, fun m ↦
      discretePtoLM_inner_eq_adjoint_pairing (massMatrix_isSymm _ _)
        (stiffnessMatrix_isSymm _ _) hA ηProj m yMisfit⟩
  refine exists_source_duality_ne_of_terminal_ne_zero (massMatrix_isSymm _ _)
    (stiffnessMatrix_isSymm _ _) hA hB hdt_pos ηProj yMisfit hqLit ?_
  rcases isDiscreteAdjointLiteralInit_iff.mp hqLit with ⟨hq0, hqstep⟩
  have hstep := hqstep 0
  rw [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
    show (0 : Fin 1).succ = Fin.last 1 from rfl, hq0, mulVec_zero] at hstep
  rw [eq_neg_of_add_eq_zero_left hstep.symm, neg_ne_zero]
  exact fun hMw ↦ hy0_ne (hM.mulVec_injective (hMw.trans (mulVec_zero _).symm))

end FemDiscreteBridge

/-! ### 2. Positive Atomic Radon Source Measures and Candidate Parameterization -/

section AtomicSourceMeasures

variable {d N ndof NT : ℕ}

/-- Finite positive atomic Radon measure `∑ j : Fin N, ENNReal.ofReal (lam j) • dirac (xs j)` on
`EuclideanSpace ℝ (Fin d)` representing a linear combination of Dirac point sources at candidate
locations `xs` with intensities `lam`. -/
def atomicSourceMeasure (xs : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ j : Fin N, ENNReal.ofReal (lam j) • MeasureTheory.Measure.dirac (xs j)

theorem atomicSourceMeasure_def (xs : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    atomicSourceMeasure xs lam =
      ∑ j : Fin N, ENNReal.ofReal (lam j) • MeasureTheory.Measure.dirac (xs j) := by rfl

@[simp, grind =]
theorem atomicSourceMeasure_apply (xs : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    atomicSourceMeasure xs lam s = ∑ j : Fin N, ENNReal.ofReal (lam j) * s.indicator 1 (xs j) := by
  simp [atomicSourceMeasure_def, Measure.dirac_apply]

@[simp]
theorem atomicSourceMeasure_zero_weights (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    atomicSourceMeasure xs 0 = 0 := by ext s _; simp

/-- Every `atomicSourceMeasure xs lam` is a finite Borel measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isFiniteMeasure_atomicSourceMeasure (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : Fin N → ℝ) : IsFiniteMeasure (atomicSourceMeasure xs lam) := by
  refine ⟨?_⟩
  rw [atomicSourceMeasure_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- Integrating a vector-valued spatial shape map `Svec : EuclideanSpace ℝ (Fin d) → Fin ndof → ℝ`
componentwise against `atomicSourceMeasure xs lam` with nonnegative intensities `0 ≤ lam j`
recovers the candidate sum `∑ j, lam j * Svec (xs j) i`. -/
theorem integral_atomicSourceMeasure {xs : Fin N → EuclideanSpace ℝ (Fin d)}
    {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (Svec : EuclideanSpace ℝ (Fin d) → Fin ndof → ℝ) (i : Fin ndof) :
    ∫ x, Svec x i ∂(atomicSourceMeasure xs lam) = ∑ j : Fin N, lam j * Svec (xs j) i := by
  rw [atomicSourceMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hlam j), smul_eq_mul]
  · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Total mass of `atomicSourceMeasure xs lam` on `Set.univ` for nonnegative intensities
`0 ≤ lam j` equals both `∑ j, lam j` and the `ℓ₁` sum `∑ j, |lam j|`. -/
theorem totalMass_atomicSourceMeasure {xs : Fin N → EuclideanSpace ℝ (Fin d)}
    {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    ((atomicSourceMeasure xs lam) Set.univ).toReal = ∑ j : Fin N, lam j ∧
      ((atomicSourceMeasure xs lam) Set.univ).toReal = ∑ j : Fin N, |lam j| := by
  have hmass : ((atomicSourceMeasure xs lam) Set.univ).toReal = ∑ j : Fin N, lam j := by
    rw [atomicSourceMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hlam j)
  exact ⟨hmass, hmass.trans (Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hlam j)).symm)⟩

/-- Candidate-to-source map `m[cand, lam] n i = ∑ j : Fin (N n), lam n j * Svec (cand n j) i`
mapping time-indexed candidate locations and intensities to discrete space-time nodal forcing. -/
def paramToSourceTerm {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : Fin (NT + 1) → Fin ndof → ℝ :=
  fun n i ↦ ∑ j : Fin (N n), lam n j * Svec (cand n j) i

theorem paramToSourceTerm_def {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    paramToSourceTerm N Svec cand lam =
      fun n i ↦ ∑ j : Fin (N n), lam n j * Svec (cand n j) i := by rfl

@[simp, grind =]
theorem paramToSourceTerm_apply {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    paramToSourceTerm N Svec cand lam n i = ∑ j : Fin (N n), lam n j * Svec (cand n j) i := by rfl

/-- Vector-level step identity `paramToSourceTerm N Svec cand lam n = ∑ j, lam n j • Svec ...`. -/
theorem paramToSourceTerm_step {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) :
    paramToSourceTerm N Svec cand lam n = ∑ j : Fin (N n), lam n j • Svec (cand n j) := by
  ext i; simp

/-- Radon-measure integral representation of `paramToSourceTerm`: for nonnegative intensities,
each component `(n, i)` equals `∫ x, Svec x i ∂(atomicSourceMeasure (cand n) (lam n))`. -/
theorem paramToSourceTerm_eq_integral_atomicSourceMeasure (N : Fin (NT + 1) → ℕ)
    (Svec : EuclideanSpace ℝ (Fin d) → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → EuclideanSpace ℝ (Fin d))
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : ∀ n j, 0 ≤ lam n j)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    paramToSourceTerm N Svec cand lam n i =
      ∫ x, Svec x i ∂(atomicSourceMeasure (cand n) (lam n)) :=
  (integral_atomicSourceMeasure (hlam n) Svec i).symm

/-- Linear candidate-to-source operator `paramToSourceLM N Svec cand` mapping intensity families
`∀ n : Fin (NT + 1), Fin (N n) → ℝ` to discrete space-time sources `Fin (NT + 1) → Fin ndof → ℝ`. -/
def paramToSourceLM {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    (∀ n : Fin (NT + 1), Fin (N n) → ℝ) →ₗ[ℝ] (Fin (NT + 1) → Fin ndof → ℝ) where
  toFun := paramToSourceTerm N Svec cand
  map_add' _ _ := by ext n i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext n i; simp [mul_assoc, Finset.mul_sum]

theorem paramToSourceLM_def {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    (paramToSourceLM N Svec cand :
      (∀ n : Fin (NT + 1), Fin (N n) → ℝ) → (Fin (NT + 1) → Fin ndof → ℝ)) =
      paramToSourceTerm N Svec cand := by rfl

@[simp, grind =]
theorem paramToSourceLM_apply {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    paramToSourceLM N Svec cand lam = paramToSourceTerm N Svec cand lam := by rfl

/-- Evaluating `paramToSourceTerm` at an atomic coordinate pulse `Pi.single n₀ (Pi.single j₀ c)`
produces `Pi.single n₀ (c • Svec (cand n₀ j₀))`. -/
theorem paramToSourceTerm_single {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)) (c : ℝ) :
    paramToSourceTerm N Svec cand (Pi.single n₀ (Pi.single j₀ c)) =
      Pi.single n₀ (c • Svec (cand n₀ j₀)) := by
  ext n i
  by_cases hn : n = n₀
  · subst hn; simp [Pi.single_apply]
  · simp [Pi.single_eq_of_ne hn]

/-- Unit-pulse specialization `paramToSourceTerm ... (Pi.single n₀ (Pi.single j₀ 1)) =
Pi.single n₀ (Svec (cand n₀ j₀))`. -/
theorem paramToSourceTerm_single_one {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)) :
    paramToSourceTerm N Svec cand (Pi.single n₀ (Pi.single j₀ 1)) =
      Pi.single n₀ (Svec (cand n₀ j₀)) := by
  simpa using paramToSourceTerm_single N Svec cand n₀ j₀ 1

/-- Finite-element candidate-to-source specialization `femParamToSourceTerm Ω φ r ε N cand lam`
using the `L²(Ω)` mass-matrix projected source shape `ansatzSourceDiscrete Ω φ r ε`. -/
def femParamToSourceTerm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → EuclideanSpace ℝ (Fin d))
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : Fin (NT + 1) → Fin ndof → ℝ :=
  paramToSourceTerm N (ansatzSourceDiscrete Ω φ r ε) cand lam

theorem femParamToSourceTerm_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → EuclideanSpace ℝ (Fin d))
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    femParamToSourceTerm Ω φ r ε N cand lam =
      paramToSourceTerm N (ansatzSourceDiscrete Ω φ r ε) cand lam := by rfl

@[simp, grind =]
theorem femParamToSourceTerm_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin ndof → EuclideanSpace ℝ (Fin d) → ℝ) (r ε : ℝ) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → EuclideanSpace ℝ (Fin d))
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    femParamToSourceTerm Ω φ r ε N cand lam =
      paramToSourceTerm N (ansatzSourceDiscrete Ω φ r ε) cand lam := by rfl

end AtomicSourceMeasures

/-! ### 3. Sparse `ℓ₁` Inversion Objectives: Convexity, Existence, and Uniqueness -/

section SparseObjectives

variable {NT ndof Nobs : ℕ}

/-- Finite-dimensional `ℓ₁` norm `∑ j : Fin N, |v j|` on `Fin N → ℝ`. -/
def l1NormVec {N : ℕ} (v : Fin N → ℝ) : ℝ := ∑ j : Fin N, |v j|

theorem l1NormVec_def {N : ℕ} (v : Fin N → ℝ) : l1NormVec v = ∑ j : Fin N, |v j| := by rfl

@[simp, grind =]
theorem l1NormVec_apply {N : ℕ} (v : Fin N → ℝ) : l1NormVec v = ∑ j : Fin N, |v j| := by rfl

theorem l1NormVec_zero {N : ℕ} : l1NormVec (0 : Fin N → ℝ) = 0 := by simp

theorem l1NormVec_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ l1NormVec v :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j)

theorem abs_le_l1NormVec {N : ℕ} (v : Fin N → ℝ) (j : Fin N) : |v j| ≤ l1NormVec v :=
  Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)

theorem l1NormVec_eq_zero_iff {N : ℕ} {v : Fin N → ℝ} : l1NormVec v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  ext j
  exact abs_eq_zero.mp (le_antisymm (h ▸ abs_le_l1NormVec v j) (abs_nonneg _))

theorem l1NormVec_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    l1NormVec (c • v) = |c| * l1NormVec v := by
  simp [abs_mul, Finset.mul_sum]

theorem l1NormVec_add_le {N : ℕ} (u v : Fin N → ℝ) :
    l1NormVec (u + v) ≤ l1NormVec u + l1NormVec v := by
  rw [l1NormVec_def, l1NormVec_def, l1NormVec_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (u j) (v j)

theorem l1NormVec_of_nonneg {N : ℕ} {v : Fin N → ℝ} (hv : ∀ j, 0 ≤ v j) :
    l1NormVec v = ∑ j : Fin N, v j :=
  Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hv j)

/-- Space-time `ℓ₁` source intensity penalty `∑ n : Fin (NT + 1), l1NormVec (lam n)`. -/
def totalL1Penalty (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : ℝ :=
  ∑ n : Fin (NT + 1), l1NormVec (lam n)

theorem totalL1Penalty_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    totalL1Penalty N lam = ∑ n : Fin (NT + 1), l1NormVec (lam n) := by rfl

@[simp, grind =]
theorem totalL1Penalty_apply (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    totalL1Penalty N lam = ∑ n : Fin (NT + 1), ∑ j : Fin (N n), |lam n j| := by rfl

theorem totalL1Penalty_zero (N : Fin (NT + 1) → ℕ) : totalL1Penalty N 0 = 0 := by simp

theorem totalL1Penalty_nonneg (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    0 ≤ totalL1Penalty N lam :=
  Finset.sum_nonneg fun n _ ↦ l1NormVec_nonneg (lam n)

theorem abs_le_totalL1Penalty (N : Fin (NT + 1) → ℕ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (n : Fin (NT + 1)) (j : Fin (N n)) :
    |lam n j| ≤ totalL1Penalty N lam := by
  refine (abs_le_l1NormVec (lam n) j).trans ?_
  rw [totalL1Penalty_def]
  exact Finset.single_le_sum (fun k _ ↦ l1NormVec_nonneg (lam k)) (Finset.mem_univ n)

theorem totalL1Penalty_eq_zero_iff (N : Fin (NT + 1) → ℕ)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} : totalL1Penalty N lam = 0 ↔ lam = 0 := by
  refine ⟨fun h ↦ ?_, fun hlam ↦ by simp [hlam]⟩
  ext n j
  exact abs_eq_zero.mp (le_antisymm (h ▸ abs_le_totalL1Penalty N lam n j) (abs_nonneg _))

theorem totalL1Penalty_smul (N : Fin (NT + 1) → ℕ) (c : ℝ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    totalL1Penalty N (c • lam) = |c| * totalL1Penalty N lam := by
  rw [totalL1Penalty_def, totalL1Penalty_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ l1NormVec_smul c (lam n)

theorem totalL1Penalty_add_le (N : Fin (NT + 1) → ℕ)
    (lam₁ lam₂ : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    totalL1Penalty N (lam₁ + lam₂) ≤ totalL1Penalty N lam₁ + totalL1Penalty N lam₂ := by
  rw [totalL1Penalty_def, totalL1Penalty_def, totalL1Penalty_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ l1NormVec_add_le (lam₁ n) (lam₂ n)

theorem totalL1Penalty_single (N : Fin (NT + 1) → ℕ) (n₀ : Fin (NT + 1))
    (j₀ : Fin (N n₀)) (c : ℝ) :
    totalL1Penalty N (Pi.single n₀ (Pi.single j₀ c)) = |c| := by
  rw [totalL1Penalty_apply, Finset.sum_eq_single n₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  · intro n _ hn; simp [Pi.single_eq_of_ne hn]
  · intro hn₀; exact (hn₀ (Finset.mem_univ n₀)).elim

theorem continuous_totalL1Penalty (N : Fin (NT + 1) → ℕ) : Continuous (totalL1Penalty N) := by
  rw [show totalL1Penalty N = fun lam ↦ ∑ n : Fin (NT + 1), ∑ j : Fin (N n), |lam n j| by rfl]
  refine continuous_finsetSum Finset.univ fun n _ ↦ ?_
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_abs.comp ((continuous_apply j).comp (continuous_apply n))

theorem convexOn_univ_totalL1Penalty (N : Fin (NT + 1) → ℕ) :
    ConvexOn ℝ Set.univ (totalL1Penalty N) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb _ ↦ ?_⟩
  refine (totalL1Penalty_add_le N _ _).trans_eq ?_
  rw [totalL1Penalty_smul, totalL1Penalty_smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl

/-- Predicate that a space-time source intensity family `lam` has nonnegative entries everywhere. -/
def IsNonnegIntensity (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : Prop :=
  ∀ n j, 0 ≤ lam n j

theorem isNonnegIntensity_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    IsNonnegIntensity N lam = ∀ n j, 0 ≤ lam n j := by rfl

@[simp, grind =]
theorem isNonnegIntensity_iff {N : Fin (NT + 1) → ℕ} {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} :
    IsNonnegIntensity N lam ↔ ∀ n j, 0 ≤ lam n j := by rfl

/-- Convex cone `{lam | IsNonnegIntensity N lam}` of nonnegative candidate intensities. -/
def nonnegIntensityCone (N : Fin (NT + 1) → ℕ) : Set (∀ n : Fin (NT + 1), Fin (N n) → ℝ) :=
  {lam | IsNonnegIntensity N lam}

theorem nonnegIntensityCone_def (N : Fin (NT + 1) → ℕ) :
    nonnegIntensityCone N = {lam | IsNonnegIntensity N lam} := by rfl

@[simp, grind =]
theorem mem_nonnegIntensityCone_iff {N : Fin (NT + 1) → ℕ}
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} :
    lam ∈ nonnegIntensityCone N ↔ ∀ n j, 0 ≤ lam n j := by rfl

theorem zero_mem_nonnegIntensityCone (N : Fin (NT + 1) → ℕ) :
    (0 : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) ∈ nonnegIntensityCone N := fun _ _ ↦ le_rfl

theorem single_mem_nonnegIntensityCone (N : Fin (NT + 1) → ℕ)
    (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)) {c : ℝ} (hc : 0 ≤ c) :
    Pi.single n₀ (Pi.single j₀ c) ∈ nonnegIntensityCone N := by
  intro n j
  by_cases hn : n = n₀
  · subst hn
    by_cases hj : j = j₀
    · subst hj; simp [hc]
    · simp [Pi.single_eq_of_ne hj]
  · simp [Pi.single_eq_of_ne hn]

theorem totalL1Penalty_of_mem_nonnegIntensityCone {N : Fin (NT + 1) → ℕ}
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    totalL1Penalty N lam = ∑ n : Fin (NT + 1), ∑ j : Fin (N n), lam n j := by
  rw [totalL1Penalty_apply]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hlam n j)

/-- Convexity of `nonnegIntensityCone N`. -/
theorem convex_nonnegIntensityCone (N : Fin (NT + 1) → ℕ) : Convex ℝ (nonnegIntensityCone N) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb _ n j
  exact add_nonneg (mul_nonneg ha (h₁ n j)) (mul_nonneg hb (h₂ n j))

/-- Closedness of `nonnegIntensityCone N` in the product topology. -/
theorem isClosed_nonnegIntensityCone (N : Fin (NT + 1) → ℕ) :
    IsClosed (nonnegIntensityCone N) := by
  have heq : nonnegIntensityCone N = ⋂ n : Fin (NT + 1), ⋂ j : Fin (N n),
      {lam : ∀ k : Fin (NT + 1), Fin (N k) → ℝ | 0 ≤ lam n j} := by ext lam; simp
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply n))

/-- Predicate that a discrete space-time source `m` is realized by nonnegative candidate intensities
`lam` via `m = paramToSourceTerm N Svec cand lam`. -/
def IsAdmissibleAtomicSource {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) : Prop :=
  IsNonnegIntensity N lam ∧ m = paramToSourceTerm N Svec cand lam

theorem isAdmissibleAtomicSource_def {α : Type*} (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) :
    IsAdmissibleAtomicSource N Svec cand lam m =
      (IsNonnegIntensity N lam ∧ m = paramToSourceTerm N Svec cand lam) := by rfl

@[simp, grind =]
theorem isAdmissibleAtomicSource_iff {α : Type*} {N : Fin (NT + 1) → ℕ} {Svec : α → Fin ndof → ℝ}
    {cand : ∀ n : Fin (NT + 1), Fin (N n) → α} {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ}
    {m : Fin (NT + 1) → Fin ndof → ℝ} :
    IsAdmissibleAtomicSource N Svec cand lam m ↔
      (∀ n j, 0 ≤ lam n j) ∧ m = paramToSourceTerm N Svec cand lam := by
  simp [IsAdmissibleAtomicSource]

/-- Full sparse source-inversion objective
`(1 / (2 * σ ^ 2)) * ‖pto m - dMeas‖ ^ 2 + αReg * totalL1Penalty N lam` for `(m, lam)`. -/
def fullSparseObjective (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖pto m - dMeas‖ ^ 2 + αReg * totalL1Penalty N lam

theorem fullSparseObjective_def (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    fullSparseObjective σ αReg pto dMeas N m lam =
      (1 / (2 * σ ^ 2)) * ‖pto m - dMeas‖ ^ 2 + αReg * totalL1Penalty N lam := by rfl

@[simp, grind =]
theorem fullSparseObjective_apply (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    fullSparseObjective σ αReg pto dMeas N m lam =
      (1 / (2 * σ ^ 2)) * ‖pto m - dMeas‖ ^ 2 +
        αReg * ∑ n : Fin (NT + 1), ∑ j : Fin (N n), |lam n j| := by rfl

/-- Finite-dimensional candidate-subproblem objective
`(1 / (2 * σ ^ 2)) * ‖pto (paramToSourceLM N Svec cand lam) - dMeas‖ ^ 2 +
  αReg * totalL1Penalty N lam`. -/
def finiteSubproblemObj {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖pto (paramToSourceLM N Svec cand lam) - dMeas‖ ^ 2 +
    αReg * totalL1Penalty N lam

theorem finiteSubproblemObj_def {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand lam =
      (1 / (2 * σ ^ 2)) * ‖pto (paramToSourceLM N Svec cand lam) - dMeas‖ ^ 2 +
        αReg * totalL1Penalty N lam := by rfl

@[simp, grind =]
theorem finiteSubproblemObj_apply {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand lam =
      (1 / (2 * σ ^ 2)) * ‖pto (paramToSourceTerm N Svec cand lam) - dMeas‖ ^ 2 +
        αReg * ∑ n : Fin (NT + 1), ∑ j : Fin (N n), |lam n j| := by rfl

/-- Exact consistency between `fullSparseObjective` and `finiteSubproblemObj` on admissible atomic
sources `IsAdmissibleAtomicSource N Svec cand lam m`. -/
theorem fullSparseObjective_eq_finiteSubproblemObj {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ}
    {m : Fin (NT + 1) → Fin ndof → ℝ} (hadm : IsAdmissibleAtomicSource N Svec cand lam m) :
    fullSparseObjective σ αReg pto dMeas N m lam =
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam := by
  rcases isAdmissibleAtomicSource_iff.mp hadm with ⟨_, rfl⟩; rfl

/-- Nonnegativity of `finiteSubproblemObj` whenever `0 ≤ αReg`. -/
theorem finiteSubproblemObj_nonneg {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 ≤ αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    0 ≤ finiteSubproblemObj σ αReg pto dMeas N Svec cand lam := by
  rw [finiteSubproblemObj_def]
  exact add_nonneg (mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _))
    (mul_nonneg hα (totalL1Penalty_nonneg N lam))

/-- Continuity of `finiteSubproblemObj` in the intensity family `lam`. -/
theorem continuous_finiteSubproblemObj {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    Continuous (finiteSubproblemObj σ αReg pto dMeas N Svec cand) := by
  rw [show finiteSubproblemObj σ αReg pto dMeas N Svec cand =
    fun lam ↦ (1 / (2 * σ ^ 2)) * ‖(pto.comp (paramToSourceLM N Svec cand)) lam - dMeas‖ ^ 2 +
      αReg * totalL1Penalty N lam by rfl]
  have hlin := (pto.comp (paramToSourceLM N Svec cand)).continuous_of_finiteDimensional
  exact (continuous_const.mul (((hlin.sub continuous_const).norm).pow 2)).add
    (continuous_const.mul (continuous_totalL1Penalty N))

private theorem norm_convex_combo_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (hab : a + b = 1) (r₁ r₂ : E) :
    ‖a • r₁ + b • r₂‖ ^ 2 = a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 - a * b * ‖r₁ - r₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

/-- Convexity of `finiteSubproblemObj` on `Set.univ` whenever `0 ≤ αReg`. -/
theorem convexOn_univ_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 ≤ αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    ConvexOn ℝ Set.univ (finiteSubproblemObj σ αReg pto dMeas N Svec cand) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  let A := pto.comp (paramToSourceLM N Svec cand)
  let r₁ := A lam₁ - dMeas
  let r₂ := A lam₂ - dMeas
  have hcombo : A (a • lam₁ + b • lam₂) - dMeas = a • r₁ + b • r₂ := by
    simp only [A, r₁, r₂, map_add, map_smul, smul_sub]
    rw [show a • A lam₁ - a • dMeas + (b • A lam₂ - b • dMeas) =
      (a • A lam₁ + b • A lam₂) - (a + b) • dMeas by rw [add_smul]; abel, hab, one_smul]
  have hsq_le : ‖A (a • lam₁ + b • lam₂) - dMeas‖ ^ 2 ≤ a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 := by
    rw [hcombo, norm_convex_combo_sq hab]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖r₁ - r₂‖)]
  have hc_nonneg : 0 ≤ (1 / (2 * σ ^ 2)) := one_div_nonneg.mpr (by positivity)
  have hl1 : totalL1Penalty N (a • lam₁ + b • lam₂) ≤
      a * totalL1Penalty N lam₁ + b * totalL1Penalty N lam₂ := by
    simpa only [smul_eq_mul] using
      (convexOn_univ_totalL1Penalty N).2 (mem_univ lam₁) (mem_univ lam₂) ha hb hab
  change (1 / (2 * σ ^ 2)) * ‖A (a • lam₁ + b • lam₂) - dMeas‖ ^ 2 +
      αReg * totalL1Penalty N (a • lam₁ + b • lam₂) ≤
    a * ((1 / (2 * σ ^ 2)) * ‖r₁‖ ^ 2 + αReg * totalL1Penalty N lam₁) +
      b * ((1 / (2 * σ ^ 2)) * ‖r₂‖ ^ 2 + αReg * totalL1Penalty N lam₂)
  linarith [mul_le_mul_of_nonneg_left hsq_le hc_nonneg, mul_le_mul_of_nonneg_left hl1 hα]

/-- Convexity of `finiteSubproblemObj` on `nonnegIntensityCone N` whenever `0 ≤ αReg`. -/
theorem convexOn_nonneg_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 ≤ αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    ConvexOn ℝ (nonnegIntensityCone N) (finiteSubproblemObj σ αReg pto dMeas N Svec cand) :=
  (convexOn_univ_finiteSubproblemObj σ hα pto dMeas N Svec cand).subset
    (subset_univ _) (convex_nonnegIntensityCone N)

/-- Coercivity lower bound `αReg * totalL1Penalty N lam ≤ finiteSubproblemObj ... lam`. -/
theorem alpha_mul_totalL1Penalty_le_finiteSubproblemObj {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    αReg * totalL1Penalty N lam ≤ finiteSubproblemObj σ αReg pto dMeas N Svec cand lam := by
  rw [finiteSubproblemObj_def]
  linarith [mul_nonneg (one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2))
    (sq_nonneg ‖pto (paramToSourceLM N Svec cand lam) - dMeas‖)]

/-- Compactness of every sublevel set `{lam | finiteSubproblemObj ... lam ≤ B}` when `0 < αReg`. -/
theorem isCompact_sublevel_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (B : ℝ) :
    IsCompact {lam | finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤ B} := by
  let R := max 0 (B / αReg)
  have hbox : IsCompact (Set.univ.pi fun n : Fin (NT + 1) ↦
      Set.univ.pi fun _ : Fin (N n) ↦ Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {lam | finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤ B} :=
    isClosed_le (continuous_finiteSubproblemObj σ αReg pto dMeas N Svec cand) continuous_const
  refine hbox.of_isClosed_subset hclosed fun lam hlam n _ j _ ↦ abs_le.mp ?_
  have hpen := (alpha_mul_totalL1Penalty_le_finiteSubproblemObj σ αReg pto dMeas N Svec cand
    lam).trans hlam
  exact ((abs_le_totalL1Penalty N lam n j).trans ((le_div_iff₀ hα).mpr (by linarith))).trans
    (le_max_right 0 (B / αReg))

/-- Compactness of `{lam ∈ nonnegIntensityCone N | finiteSubproblemObj ... lam ≤ B}` when
`0 < αReg`. -/
theorem isCompact_nonneg_sublevel_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ}
    (hα : 0 < αReg) (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (B : ℝ) :
    IsCompact {lam ∈ nonnegIntensityCone N |
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤ B} :=
  (isCompact_sublevel_finiteSubproblemObj σ hα pto dMeas N Svec cand B).inter_left
    (isClosed_nonnegIntensityCone N)

/-- General global minimizer existence on any nonempty closed constraint set `S` when `0 < αReg`. -/
theorem exists_isMinOn_closed_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {S : Set (∀ n : Fin (NT + 1), Fin (N n) → ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ lam ∈ S, IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) S lam := by
  obtain ⟨lam₀, hlam₀⟩ := hS_ne
  let f := finiteSubproblemObj σ αReg pto dMeas N Svec cand
  let K := S ∩ {lam | f lam ≤ f lam₀}
  have hK_compact := (isCompact_sublevel_finiteSubproblemObj σ hα pto dMeas N Svec cand
    (f lam₀)).inter_left hS_closed
  have h0_mem : lam₀ ∈ K := ⟨hlam₀, le_refl (f lam₀)⟩
  obtain ⟨lamStar, hmemK, hminK⟩ := hK_compact.exists_isMinOn ⟨lam₀, h0_mem⟩
    (continuous_finiteSubproblemObj σ αReg pto dMeas N Svec cand).continuousOn
  refine ⟨lamStar, hmemK.1, fun lam hlam ↦ ?_⟩
  by_cases hle : f lam ≤ f lam₀
  · exact hminK ⟨hlam, hle⟩
  · push Not at hle; exact (hminK h0_mem).trans hle.le

/-- Unconditional global minimizer existence for `finiteSubproblemObj` on `nonnegIntensityCone N`
whenever `0 < αReg`. -/
theorem exists_isMinOn_nonneg_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    ∃ lam ∈ nonnegIntensityCone N,
      IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam :=
  exists_isMinOn_closed_finiteSubproblemObj σ hα pto dMeas N Svec cand
    (isClosed_nonnegIntensityCone N) ⟨0, zero_mem_nonnegIntensityCone N⟩

/-- Unconditional global minimizer existence for `finiteSubproblemObj` on `Set.univ` whenever
`0 < αReg`. -/
theorem exists_isMinOn_univ_finiteSubproblemObj {α : Type*} (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    ∃ lam, IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) Set.univ lam := by
  obtain ⟨lam, -, hmin⟩ := exists_isMinOn_closed_finiteSubproblemObj σ hα pto dMeas N Svec cand
    isClosed_univ ⟨0, mem_univ 0⟩
  exact ⟨lam, hmin⟩

/-- Universal uniqueness of the reconstructed sensor observation and total `ℓ₁` source budget:
for `0 < σ`, `0 < αReg`, and ANY convex constraint set `C`, any two minimizers `lam₁, lam₂ ∈ C`
of `finiteSubproblemObj` produce the exact same predicted observation
`pto (paramToSourceLM N Svec cand lam₁) = pto (paramToSourceLM N Svec cand lam₂)` and have equal
`ℓ₁` norm `totalL1Penalty N lam₁ = totalL1Penalty N lam₂`. -/
theorem pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj {α : Type*}
    {σ αReg : ℝ} (hσ : 0 < σ) (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {C : Set (∀ n : Fin (NT + 1), Fin (N n) → ℝ)} (hC : Convex ℝ C)
    {lam₁ lam₂ : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C)
    (hmin₁ : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) C lam₁)
    (hmin₂ : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) C lam₂) :
    pto (paramToSourceLM N Svec cand lam₁) = pto (paramToSourceLM N Svec cand lam₂) ∧
      totalL1Penalty N lam₁ = totalL1Penalty N lam₂ := by
  let f := finiteSubproblemObj σ αReg pto dMeas N Svec cand
  let A := pto.comp (paramToSourceLM N Svec cand)
  have hf_eq : f lam₁ = f lam₂ := le_antisymm (hmin₁ h₂) (hmin₂ h₁)
  let mid := (1 / 2 : ℝ) • lam₁ + (1 / 2 : ℝ) • lam₂
  have hmin_mid : f lam₁ ≤ f mid := hmin₁ (hC h₁ h₂ (by norm_num) (by norm_num) (by norm_num))
  let r₁ := A lam₁ - dMeas
  let r₂ := A lam₂ - dMeas
  have hA_mid : A mid - dMeas = (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ := by
    simp only [mid, A, r₁, r₂, map_add, map_smul, smul_sub]
    rw [show (1 / 2 : ℝ) • (pto.comp (paramToSourceLM N Svec cand)) lam₁ - (1 / 2 : ℝ) • dMeas +
        ((1 / 2 : ℝ) • (pto.comp (paramToSourceLM N Svec cand)) lam₂ - (1 / 2 : ℝ) • dMeas) =
      ((1 / 2 : ℝ) • (pto.comp (paramToSourceLM N Svec cand)) lam₁ +
        (1 / 2 : ℝ) • (pto.comp (paramToSourceLM N Svec cand)) lam₂) -
        ((1 / 2 : ℝ) + 1 / 2) • dMeas by rw [add_smul]; abel]; norm_num
  have hpara : ‖A mid - dMeas‖ ^ 2 =
      (1 / 2 : ℝ) * ‖r₁‖ ^ 2 + (1 / 2 : ℝ) * ‖r₂‖ ^ 2 - (1 / 4 : ℝ) * ‖r₁ - r₂‖ ^ 2 := by
    rw [hA_mid, norm_convex_combo_sq (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)]; ring
  have hl1_mid : totalL1Penalty N mid ≤
      (1 / 2 : ℝ) * totalL1Penalty N lam₁ + (1 / 2 : ℝ) * totalL1Penalty N lam₂ := by
    simpa only [smul_eq_mul] using (convexOn_univ_totalL1Penalty N).2
      (mem_univ lam₁) (mem_univ lam₂) (by norm_num) (by norm_num) (by norm_num)
  have hc_pos : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hf_mid_le : f mid ≤ (1 / 2 : ℝ) * f lam₁ + (1 / 2 : ℝ) * f lam₂ -
      (1 / (2 * σ ^ 2)) * ((1 / 4 : ℝ) * ‖r₁ - r₂‖ ^ 2) := by
    change (1 / (2 * σ ^ 2)) * ‖A mid - dMeas‖ ^ 2 + αReg * totalL1Penalty N mid ≤
      (1 / 2 : ℝ) * ((1 / (2 * σ ^ 2)) * ‖r₁‖ ^ 2 + αReg * totalL1Penalty N lam₁) +
        (1 / 2 : ℝ) * ((1 / (2 * σ ^ 2)) * ‖r₂‖ ^ 2 + αReg * totalL1Penalty N lam₂) -
        (1 / (2 * σ ^ 2)) * ((1 / 4 : ℝ) * ‖r₁ - r₂‖ ^ 2)
    rw [hpara]; linarith [mul_le_mul_of_nonneg_left hl1_mid hα.le]
  have hdiff_nonpos : (1 / (2 * σ ^ 2)) * ((1 / 4 : ℝ) * ‖r₁ - r₂‖ ^ 2) ≤ 0 := by
    linarith [hmin_mid, hf_mid_le, hf_eq]
  have hr_eq : r₁ = r₂ := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖r₁ - r₂‖])))
  have hpto_eq : pto (paramToSourceLM N Svec cand lam₁) =
      pto (paramToSourceLM N Svec cand lam₂) := by
    have hsub : (A lam₁ - dMeas) + dMeas = (A lam₂ - dMeas) + dMeas := congrArg (· + dMeas) hr_eq
    simpa [A] using hsub
  refine ⟨hpto_eq, mul_left_cancel₀ hα.ne' ?_⟩
  dsimp only [f] at hf_eq
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def, hpto_eq] at hf_eq; linarith

/-- Strict convexity of `finiteSubproblemObj` on `Set.univ` when `0 < σ`, `0 ≤ αReg`, and
`pto.comp (paramToSourceLM N Svec cand)` is injective. -/
theorem strictConvexOn_univ_of_injective {α : Type*}
    {σ αReg : ℝ} (hσ : 0 < σ) (hα : 0 ≤ αReg)
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) {N : Fin (NT + 1) → ℕ} {Svec : α → Fin ndof → ℝ}
    {cand : ∀ n : Fin (NT + 1), Fin (N n) → α}
    (hinj : Function.Injective (pto.comp (paramToSourceLM N Svec cand))) :
    StrictConvexOn ℝ Set.univ (finiteSubproblemObj σ αReg pto dMeas N Svec cand) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne a b ha hb hab ↦ ?_⟩
  let A := pto.comp (paramToSourceLM N Svec cand)
  let r₁ := A lam₁ - dMeas
  let r₂ := A lam₂ - dMeas
  have hr_ne : r₁ - r₂ ≠ 0 := by
    rw [show r₁ - r₂ = A lam₁ - A lam₂ by simp [r₁, r₂], sub_ne_zero]; exact hinj.ne hne
  have hcombo : A (a • lam₁ + b • lam₂) - dMeas = a • r₁ + b • r₂ := by
    simp only [A, r₁, r₂, map_add, map_smul, smul_sub]
    rw [show a • A lam₁ - a • dMeas + (b • A lam₂ - b • dMeas) =
      (a • A lam₁ + b • A lam₂) - (a + b) • dMeas by rw [add_smul]; abel, hab, one_smul]
  have hsq_lt : ‖A (a • lam₁ + b • lam₂) - dMeas‖ ^ 2 < a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 := by
    rw [hcombo, norm_convex_combo_sq hab]
    linarith [mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr hr_ne))]
  have hc_pos : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hl1 : totalL1Penalty N (a • lam₁ + b • lam₂) ≤
      a * totalL1Penalty N lam₁ + b * totalL1Penalty N lam₂ := by
    simpa only [smul_eq_mul] using
      (convexOn_univ_totalL1Penalty N).2 (mem_univ lam₁) (mem_univ lam₂) ha.le hb.le hab
  change (1 / (2 * σ ^ 2)) * ‖A (a • lam₁ + b • lam₂) - dMeas‖ ^ 2 +
      αReg * totalL1Penalty N (a • lam₁ + b • lam₂) <
    a * ((1 / (2 * σ ^ 2)) * ‖r₁‖ ^ 2 + αReg * totalL1Penalty N lam₁) +
      b * ((1 / (2 * σ ^ 2)) * ‖r₂‖ ^ 2 + αReg * totalL1Penalty N lam₂)
  linarith [mul_lt_mul_of_pos_left hsq_lt hc_pos, mul_le_mul_of_nonneg_left hl1 hα]

/-- Existence and uniqueness of a global minimizer of `finiteSubproblemObj` in
`nonnegIntensityCone N` when `0 < σ`, `0 < αReg`, and `pto.comp (paramToSourceLM N Svec cand)` is
injective. -/
theorem existsUnique_isMinOn_nonneg_of_injective {α : Type*}
    {σ αReg : ℝ} (hσ : 0 < σ) (hα : 0 < αReg)
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) {N : Fin (NT + 1) → ℕ} {Svec : α → Fin ndof → ℝ}
    {cand : ∀ n : Fin (NT + 1), Fin (N n) → α}
    (hinj : Function.Injective (pto.comp (paramToSourceLM N Svec cand))) :
    ∃! lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ,
      lam ∈ nonnegIntensityCone N ∧
        IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam := by
  obtain ⟨lamStar, hmem, hmin⟩ :=
    exists_isMinOn_nonneg_finiteSubproblemObj σ hα pto dMeas N Svec cand
  refine ⟨lamStar, ⟨hmem, hmin⟩, fun lam ⟨hmem', hmin'⟩ ↦ hinj ?_⟩
  exact (pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj hσ hα pto dMeas N Svec cand
    (convex_nonnegIntensityCone N) hmem' hmem hmin' hmin).1

end SparseObjectives

/-! ### 4. KKT Complementarity, Sparsity Threshold, Non-Uniqueness, and Late-Activation Bias -/

section KKTAndTemporalBias

variable {NT ndof Nobs : ℕ}

/-- Unit coordinate basis intensity vector at time step `n₀` and candidate index `j₀`. -/
private abbrev atomUnit (N : Fin (NT + 1) → ℕ) (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)) :
    ∀ n : Fin (NT + 1), Fin (N n) → ℝ :=
  Pi.single n₀ (Pi.single j₀ 1)

private theorem sum_atomUnit_mul (N : Fin (NT + 1) → ℕ) (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀))
    (g : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    (∑ n : Fin (NT + 1), ∑ j : Fin (N n), atomUnit N n₀ j₀ n j * g n j) = g n₀ j₀ := by
  rw [Finset.sum_eq_single n₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [atomUnit]
    · intro j _ hj; simp [atomUnit, Pi.single_eq_of_ne hj]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  · intro n _ hn
    exact Finset.sum_eq_zero fun j _ ↦ by simp [atomUnit, Pi.single_eq_of_ne hn]
  · intro hn₀; exact (hn₀ (Finset.mem_univ n₀)).elim

private theorem pi_eq_sum_single (N : Fin (NT + 1) → ℕ)
    (δ : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    δ = ∑ n : Fin (NT + 1), ∑ j : Fin (N n), δ n j • atomUnit N n j := by
  ext n₀ j₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [atomUnit]
    · intro j _ hj; simp [atomUnit, Pi.single_eq_of_ne hj.symm]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  · intro n _ hn
    exact Finset.sum_eq_zero fun j _ ↦ by simp [atomUnit, Pi.single_eq_of_ne hn.symm]
  · intro hn₀; exact (hn₀ (Finset.mem_univ n₀)).elim

/-- Negative directional derivative of `(1 / (2 * σ ^ 2)) * ‖pto ... - dMeas‖ ^ 2` along unit
intensity activation at candidate `(n, j)`:
`- ⟪(1 / σ ^ 2) • (pto (paramToSourceLM N Svec cand lam) - dMeas),
    pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ`. -/
def candidateDualScore {α : Type*} (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (N n)) : ℝ :=
  -⟪(1 / σ ^ 2) • (pto (paramToSourceLM N Svec cand lam) - dMeas),
      pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ

theorem candidateDualScore_def {α : Type*} (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (N n)) :
    candidateDualScore σ pto dMeas N Svec cand lam n j =
      -⟪(1 / σ ^ 2) • (pto (paramToSourceLM N Svec cand lam) - dMeas),
          pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ := by rfl

@[simp, grind =]
theorem candidateDualScore_apply {α : Type*} (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (N n)) :
    candidateDualScore σ pto dMeas N Svec cand lam n j =
      -⟪(1 / σ ^ 2) • (pto (paramToSourceTerm N Svec cand lam) - dMeas),
          pto (paramToSourceTerm N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ := by rfl

/-- Adjoint-state representation of `candidateDualScore` for `discretePtoLM`: under symmetric `M`
and `K` and invertible `forwardStepMatrix`, `candidateDualScore` equals `-dt` times the SUPG
pairing of `Svec (cand n j)` against `discreteAdjointComponent ... n (misfitVec σ ... dMeas)`. -/
theorem candidateDualScore_discretePtoLM_eq {α : Type*}
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {σ dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (N n)) :
    candidateDualScore σ (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec cand lam n j =
      -(dt * (Svec (cand n j) ⬝ᵥ ((M + τ • V) *ᵥ
        discreteAdjointComponent M V K S dt κ τ ηProj n
          (misfitVec σ (discretePtoLM M V K S dt κ τ ηProj (paramToSourceLM N Svec cand lam))
            dMeas)))) := by
  rw [candidateDualScore_def, ← misfitVec_def, paramToSourceLM_apply (lam := Pi.single n _),
    paramToSourceTerm_single_one, real_inner_comm, discretePtoLM_inner_single_eq hM hK hA]

/-- Standard Galerkin (`τ = 0`) active-point convolution formula for `candidateDualScore`:
equals `- (dt * ((M *ᵥ Svec (cand n j)) ⬝ᵥ 𝒬_n^h(y_k)))`. -/
theorem candidateDualScore_discretePtoLM_galerkin_eq {α : Type*}
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {σ dt κ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ 0))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (N n)) :
    candidateDualScore σ (discretePtoLM M V K S dt κ 0 ηProj) dMeas N Svec cand lam n j =
      -(dt * ((M *ᵥ Svec (cand n j)) ⬝ᵥ
        discreteAdjointComponent M V K S dt κ 0 ηProj n
          (misfitVec σ (discretePtoLM M V K S dt κ 0 ηProj (paramToSourceLM N Svec cand lam))
            dMeas))) := by
  rw [candidateDualScore_def, ← misfitVec_def, paramToSourceLM_apply (lam := Pi.single n _),
    paramToSourceTerm_single_one, real_inner_comm,
    discretePtoLM_inner_single_eq_galerkin hM hK hA]

/-- Terminal-step vanishing `candidateDualScore ... (Fin.last NT) j = 0` for `discretePtoLM`,
reflecting strict temporal causality of the implicit-Euler forward observation map. -/
theorem candidateDualScore_discretePtoLM_last {α : Type*}
    (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (σ dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (j : Fin (N (Fin.last NT))) :
    candidateDualScore σ (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec cand lam
      (Fin.last NT) j = 0 := by
  rw [candidateDualScore_apply, paramToSourceTerm_single_one, discretePtoLM_single_last,
    inner_zero_right, neg_zero]

/-- Exact second-order Taylor decomposition of `finiteSubproblemObj` between any two intensity
vectors `lam` and `lam'`. -/
theorem finiteSubproblemObj_sub_eq_taylor {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam lam' : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand lam' -
        finiteSubproblemObj σ αReg pto dMeas N Svec cand lam =
      (1 / (2 * σ ^ 2)) * ‖pto (paramToSourceLM N Svec cand (lam' - lam))‖ ^ 2 +
        (∑ n : Fin (NT + 1), ∑ j : Fin (N n),
          (lam' n j - lam n j) * (-candidateDualScore σ pto dMeas N Svec cand lam n j)) +
        αReg * (totalL1Penalty N lam' - totalL1Penalty N lam) := by
  let A := pto.comp (paramToSourceLM N Svec cand)
  let r := A lam - dMeas
  let δ := lam' - lam
  have hA_shift : pto (paramToSourceLM N Svec cand lam') - dMeas = r + A δ := by
    rw [show lam' = lam + δ from (add_sub_cancel lam lam').symm]
    change A (lam + δ) - dMeas = r + A δ
    rw [map_add]; dsimp only [r]; abel
  have hnorm_diff : (1 / (2 * σ ^ 2)) * ‖r + A δ‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖r‖ ^ 2 =
      (1 / (2 * σ ^ 2)) * ‖A δ‖ ^ 2 + ⟪(1 / σ ^ 2) • r, A δ⟫_ℝ := by
    have h2 : (1 / (2 * σ ^ 2)) * 2 = 1 / σ ^ 2 := by
      rw [one_div, one_div, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    rw [norm_add_sq_real, real_inner_smul_left]
    calc
      (1 / (2 * σ ^ 2)) * (‖r‖ ^ 2 + 2 * ⟪r, A δ⟫_ℝ + ‖A δ‖ ^ 2) - (1 / (2 * σ ^ 2)) * ‖r‖ ^ 2
          = (1 / (2 * σ ^ 2)) * ‖A δ‖ ^ 2 + ((1 / (2 * σ ^ 2)) * 2) * ⟪r, A δ⟫_ℝ := by ring
      _ = (1 / (2 * σ ^ 2)) * ‖A δ‖ ^ 2 + (1 / σ ^ 2) * ⟪r, A δ⟫_ℝ := by rw [h2]
  have hinner_sum : ⟪(1 / σ ^ 2) • r, A δ⟫_ℝ =
      ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
        (lam' n j - lam n j) * (-candidateDualScore σ pto dMeas N Svec cand lam n j) := by
    conv_lhs => rw [show δ = _ from pi_eq_sum_single N δ]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, candidateDualScore_def, neg_neg]; rfl
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def, hA_shift]
  change ((1 / (2 * σ ^ 2)) * ‖r + A δ‖ ^ 2 + αReg * totalL1Penalty N lam') -
      ((1 / (2 * σ ^ 2)) * ‖r‖ ^ 2 + αReg * totalL1Penalty N lam) = _
  rw [show ((1 / (2 * σ ^ 2)) * ‖r + A δ‖ ^ 2 + αReg * totalL1Penalty N lam') -
      ((1 / (2 * σ ^ 2)) * ‖r‖ ^ 2 + αReg * totalL1Penalty N lam) =
      ((1 / (2 * σ ^ 2)) * ‖r + A δ‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖r‖ ^ 2) +
        αReg * (totalL1Penalty N lam' - totalL1Penalty N lam) by ring,
    hnorm_diff, hinner_sum]
  rfl

private theorem finiteSubproblemObj_add_single_sub {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)) {t : ℝ}
    (ht_mem : lam + t • atomUnit N n₀ j₀ ∈ nonnegIntensityCone N) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand (lam + t • atomUnit N n₀ j₀) -
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam =
      t ^ 2 * ((1 / (2 * σ ^ 2)) *
          ‖pto (paramToSourceLM N Svec cand (Pi.single n₀ (Pi.single j₀ 1)))‖ ^ 2) +
        t * (αReg - candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀) := by
  let e := atomUnit N n₀ j₀
  have hdiff : (lam + t • e) - lam = t • e := add_sub_cancel_left lam (t • e)
  rw [finiteSubproblemObj_sub_eq_taylor, hdiff, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, totalL1Penalty_of_mem_nonnegIntensityCone ht_mem,
    totalL1Penalty_of_mem_nonnegIntensityCone hlam]
  have hlin_sum : (∑ n : Fin (NT + 1), ∑ j : Fin (N n),
        ((lam + t • e) n j - lam n j) * (-candidateDualScore σ pto dMeas N Svec cand lam n j)) =
      t * (-candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀) := by
    have hpt : ∀ n j, ((lam + t • e) n j - lam n j) *
        (-candidateDualScore σ pto dMeas N Svec cand lam n j) =
        t * (e n j * (-candidateDualScore σ pto dMeas N Svec cand lam n j)) := fun n j ↦ by
      simp [mul_assoc]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [sum_atomUnit_mul]
  have hl1_diff : (∑ n : Fin (NT + 1), ∑ j : Fin (N n), (lam + t • e) n j) -
      (∑ n : Fin (NT + 1), ∑ j : Fin (N n), lam n j) = t := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib,
      show ∀ n j, (lam + t • e) n j - lam n j = t * (e n j * 1) from fun n j ↦ by simp,
      ← Finset.mul_sum]
    rw [sum_atomUnit_mul, mul_one]
  rw [hlin_sum, hl1_diff]; ring

/-- Necessary and sufficient Karush-Kuhn-Tucker (KKT) optimality and complementarity
characterization on `nonnegIntensityCone N`: an intensity vector `lam ∈ nonnegIntensityCone N`
globally minimizes `finiteSubproblemObj` on `nonnegIntensityCone N` if and only if every candidate
dual score is bounded above by `αReg` and every strictly active candidate (`0 < lam n j`) attains
the threshold `candidateDualScore ... lam n j = αReg`. -/
theorem isMinOn_nonneg_finiteSubproblemObj_iff_kkt {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam ↔
      (∀ n j, candidateDualScore σ pto dMeas N Svec cand lam n j ≤ αReg) ∧
        (∀ n j, 0 < lam n j → candidateDualScore σ pto dMeas N Svec cand lam n j = αReg) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hdual, hcomp⟩ lam' hlam' ↦ ?_⟩
  · have hdual : ∀ n₀ j₀, candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀ ≤ αReg := by
      intro n₀ j₀
      let Q := (1 / (2 * σ ^ 2)) *
        ‖pto (paramToSourceLM N Svec cand (Pi.single n₀ (Pi.single j₀ 1)))‖ ^ 2
      let D := αReg - candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀
      have hQ_nonneg : 0 ≤ Q := mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)
      by_contra hnot
      have hD_neg : D < 0 := by dsimp [D]; linarith
      rcases hQ_nonneg.eq_or_lt with hQ0 | hQ_pos
      · have ht_mem : lam + (1 : ℝ) • atomUnit N n₀ j₀ ∈ nonnegIntensityCone N := fun n j ↦
          add_nonneg (hlam n j) (mul_nonneg zero_le_one
            (single_mem_nonnegIntensityCone N n₀ j₀ zero_le_one n j))
        have hsub := sub_nonneg.mpr (hmin ht_mem)
        rw [finiteSubproblemObj_add_single_sub σ αReg pto dMeas N Svec cand hlam n₀ j₀ ht_mem]
          at hsub
        change 0 ≤ 1 ^ 2 * Q + 1 * D at hsub
        rw [← hQ0] at hsub; linarith
      · let t : ℝ := (-D) / (2 * Q)
        have ht_pos : 0 < t := div_pos (neg_pos.mpr hD_neg) (by positivity)
        have ht_mem : lam + t • atomUnit N n₀ j₀ ∈ nonnegIntensityCone N := fun n j ↦
          add_nonneg (hlam n j) (mul_nonneg ht_pos.le
            (single_mem_nonnegIntensityCone N n₀ j₀ zero_le_one n j))
        have hsub := sub_nonneg.mpr (hmin ht_mem)
        rw [finiteSubproblemObj_add_single_sub σ αReg pto dMeas N Svec cand hlam n₀ j₀ ht_mem]
          at hsub
        change 0 ≤ t ^ 2 * Q + t * D at hsub
        have hcalc : t ^ 2 * Q + t * D = t * (D / 2) := by
          dsimp [t]; field_simp [hQ_pos.ne']; ring
        rw [hcalc] at hsub; nlinarith
    refine ⟨hdual, fun n₀ j₀ hpos ↦ ?_⟩
    by_contra hne
    have hlt : candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀ < αReg :=
      lt_of_le_of_ne (hdual n₀ j₀) hne
    let Q := (1 / (2 * σ ^ 2)) *
      ‖pto (paramToSourceLM N Svec cand (Pi.single n₀ (Pi.single j₀ 1)))‖ ^ 2
    let D := αReg - candidateDualScore σ pto dMeas N Svec cand lam n₀ j₀
    have hQ_nonneg : 0 ≤ Q := mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)
    have hD_pos : 0 < D := sub_pos.mpr hlt
    have hback : ∀ {s : ℝ}, 0 < s → s ≤ lam n₀ j₀ → 0 ≤ (-s) ^ 2 * Q + (-s) * D := by
      intro s _ hs_le
      have ht_mem : lam + (-s) • atomUnit N n₀ j₀ ∈ nonnegIntensityCone N := by
        intro n j; by_cases hn : n = n₀
        · subst hn; by_cases hj : j = j₀
          · subst hj
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, atomUnit, Pi.single_eq_same]
            linarith
          · simp [atomUnit, Pi.single_eq_of_ne hj, hlam n j]
        · simp [atomUnit, Pi.single_eq_of_ne hn, hlam n j]
      have hsub := sub_nonneg.mpr (hmin ht_mem)
      rwa [finiteSubproblemObj_add_single_sub σ αReg pto dMeas N Svec cand hlam n₀ j₀ ht_mem]
        at hsub
    rcases hQ_nonneg.eq_or_lt with hQ0 | hQ_pos
    · have hge := hback hpos le_rfl
      rw [← hQ0, mul_zero, zero_add] at hge; nlinarith
    · let s : ℝ := min (lam n₀ j₀) (D / (2 * Q))
      have hs_pos : 0 < s := lt_min hpos (div_pos hD_pos (by positivity))
      have hge := hback hs_pos (min_le_left _ _)
      have hsQ : s * Q ≤ D / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hQ_pos.le).trans_eq (by field_simp [hQ_pos.ne'])
      rw [show (-s) ^ 2 * Q + (-s) * D = s * (s * Q - D) by ring] at hge
      linarith [mul_neg_of_pos_of_neg hs_pos (by linarith : s * Q - D < 0)]
  · change finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam'
    suffices hnonneg : 0 ≤ finiteSubproblemObj σ αReg pto dMeas N Svec cand lam' -
        finiteSubproblemObj σ αReg pto dMeas N Svec cand lam by linarith
    rw [finiteSubproblemObj_sub_eq_taylor, totalL1Penalty_of_mem_nonnegIntensityCone hlam',
      totalL1Penalty_of_mem_nonnegIntensityCone hlam, add_assoc]
    have hcomb : (∑ n : Fin (NT + 1), ∑ j : Fin (N n),
          (lam' n j - lam n j) * (-candidateDualScore σ pto dMeas N Svec cand lam n j)) +
        αReg * ((∑ n : Fin (NT + 1), ∑ j : Fin (N n), lam' n j) -
          (∑ n : Fin (NT + 1), ∑ j : Fin (N n), lam n j)) =
        ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
          (lam' n j - lam n j) * (αReg - candidateDualScore σ pto dMeas N Svec cand lam n j) := by
      rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb]
    refine add_nonneg (mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _))
      (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    rcases (hlam n j).eq_or_lt with hzero | hpos
    · rw [← hzero, sub_zero]; exact mul_nonneg (hlam' n j) (sub_nonneg.mpr (hdual n j))
    · rw [hcomp n j hpos, sub_self, mul_zero]

/-- Zero-source sparsity threshold on `nonnegIntensityCone N`: `0` globally minimizes
`finiteSubproblemObj` on `nonnegIntensityCone N` if and only if every candidate inner product
`⟪(1 / σ ^ 2) • dMeas, pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ` is at
most `αReg`. -/
theorem zero_isMinOn_nonneg_iff {α : Type*} (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) :
    IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) 0 ↔
      ∀ n j, ⟪(1 / σ ^ 2) • dMeas,
        pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ ≤ αReg := by
  rw [isMinOn_nonneg_finiteSubproblemObj_iff_kkt σ αReg pto dMeas N Svec cand
    (zero_mem_nonnegIntensityCone N)]
  have hscore : ∀ n j, candidateDualScore σ pto dMeas N Svec cand 0 n j =
      ⟪(1 / σ ^ 2) • dMeas,
        pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ := fun n j ↦ by
    rw [candidateDualScore_def, map_zero, map_zero, zero_sub, smul_neg, inner_neg_left, neg_neg]
  simp_rw [hscore]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ hpos ↦ (lt_irrefl 0 hpos).elim⟩⟩

/-- Non-uniqueness of intensity minimizers under duplicate observable candidates: whenever two
distinct candidate indices `(⟨n₁, j₁⟩ : Σ n, Fin (N n)) ≠ ⟨n₂, j₂⟩` share a nonzero observable
vector `w` whose norm dominates all candidate observables, there exists `dMeas` for which
`Pi.single n₁ (Pi.single j₁ 1)` and `Pi.single n₂ (Pi.single j₂ 1)` are two distinct global
minimizers of `finiteSubproblemObj` in `nonnegIntensityCone N`. -/
theorem exists_multiple_minimizers_of_duplicate_candidates {α : Type*}
    {σ αReg : ℝ} (hσ : 0 < σ) (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {n₁ n₂ : Fin (NT + 1)} {j₁ : Fin (N n₁)} {j₂ : Fin (N n₂)}
    (hne : (⟨n₁, j₁⟩ : Σ n, Fin (N n)) ≠ ⟨n₂, j₂⟩)
    (hdup : pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1))) =
      pto (paramToSourceLM N Svec cand (Pi.single n₂ (Pi.single j₂ 1))))
    (hw_ne : pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1))) ≠ 0)
    (hdom : ∀ n j, ‖pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))‖ ≤
      ‖pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1)))‖) :
    ∃ (dMeas : EuclideanSpace ℝ (Fin Nobs)) (lam₁ lam₂ : ∀ n : Fin (NT + 1), Fin (N n) → ℝ),
      lam₁ ∈ nonnegIntensityCone N ∧ lam₂ ∈ nonnegIntensityCone N ∧ lam₁ ≠ lam₂ ∧
      IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam₁ ∧
      IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam₂ := by
  let w := pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1)))
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let dMeas : EuclideanSpace ℝ (Fin Nobs) := (σ ^ 2 * αReg / ‖w‖ ^ 2 + 1) • w
  let lam₁ := atomUnit N n₁ j₁
  let lam₂ := atomUnit N n₂ j₂
  have hmem₁ : lam₁ ∈ nonnegIntensityCone N := single_mem_nonnegIntensityCone N n₁ j₁ zero_le_one
  have hmem₂ : lam₂ ∈ nonnegIntensityCone N := single_mem_nonnegIntensityCone N n₂ j₂ zero_le_one
  have hlam_ne : lam₁ ≠ lam₂ := by
    intro heq; apply hne; by_cases hn : n₁ = n₂
    · subst hn; have hj : j₁ = j₂ := by
        by_contra hj_ne
        have h1 : lam₁ n₁ j₁ = 1 := by simp [lam₁, atomUnit]
        have h0 : lam₂ n₁ j₁ = 0 := by simp [lam₂, atomUnit, Pi.single_eq_of_ne hj_ne]
        rw [heq] at h1; linarith
      subst hj; rfl
    · have h1 : lam₁ n₁ j₁ = 1 := by simp [lam₁, atomUnit]
      have h0 : lam₂ n₁ j₁ = 0 := by simp [lam₂, atomUnit, Pi.single_eq_of_ne hn]
      rw [heq] at h1; linarith
  have hkkt_of_w : ∀ {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ},
      lam ∈ nonnegIntensityCone N → pto (paramToSourceLM N Svec cand lam) = w →
      (∀ n j, 0 < lam n j →
        pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1))) = w) →
      IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam := by
    intro lam hmem hAw hact
    have hscaled : (1 / σ ^ 2) • (pto (paramToSourceLM N Svec cand lam) - dMeas) =
        -((αReg / ‖w‖ ^ 2) • w) := by
      rw [hAw, show w - dMeas = -((σ ^ 2 * αReg / ‖w‖ ^ 2) • w) by
        dsimp [dMeas]; rw [add_smul, one_smul]; abel, smul_neg, smul_smul]
      congr 2; field_simp [hσ.ne']
    have hscore_eq : ∀ n j, candidateDualScore σ pto dMeas N Svec cand lam n j =
        (αReg / ‖w‖ ^ 2) *
          ⟪w, pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))⟫_ℝ := fun n j ↦ by
      rw [candidateDualScore_def, hscaled, inner_neg_left, real_inner_smul_left, neg_neg]
    rw [isMinOn_nonneg_finiteSubproblemObj_iff_kkt σ αReg pto dMeas N Svec cand hmem]
    refine ⟨fun n j ↦ ?_, fun n j hpos ↦ ?_⟩
    · rw [hscore_eq n j]
      have hcs := (real_inner_le_norm w
        (pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1))))).trans
        (mul_le_mul_of_nonneg_left (hdom n j) (norm_nonneg w))
      exact (mul_le_mul_of_nonneg_left hcs (div_nonneg hα.le (sq_nonneg _))).trans_eq
        (by rw [← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hw_norm_pos.ne')])
    · rw [hscore_eq n j, hact n j hpos, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hw_norm_pos.ne')]
  have hmin₁ : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam₁ := by
    refine hkkt_of_w hmem₁ rfl fun n j hpos ↦ ?_
    by_cases hn : n = n₁
    · subst hn; by_cases hj : j = j₁
      · subst hj; rfl
      · simp [lam₁, atomUnit, Pi.single_eq_of_ne hj] at hpos
    · simp [lam₁, atomUnit, Pi.single_eq_of_ne hn] at hpos
  have hmin₂ : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam₂ := by
    refine hkkt_of_w hmem₂ hdup.symm fun n j hpos ↦ ?_
    by_cases hn : n = n₂
    · subst hn; by_cases hj : j = j₂
      · subst hj; exact hdup.symm
      · simp [lam₂, atomUnit, Pi.single_eq_of_ne hj] at hpos
    · simp [lam₂, atomUnit, Pi.single_eq_of_ne hn] at hpos
  exact ⟨dMeas, lam₁, lam₂, hmem₁, hmem₂, hlam_ne, hmin₁, hmin₂⟩

/-- Mass-transfer perturbation shifting intensity `lam n₁ j₁` from `(n₁, j₁)` into `θ * lam n₁ j₁`
at `(n₂, j₂)`. -/
def shiftAttenuatedIntensity (N : Fin (NT + 1) → ℕ)
    (n₁ : Fin (NT + 1)) (j₁ : Fin (N n₁)) (n₂ : Fin (NT + 1)) (j₂ : Fin (N n₂)) (θ : ℝ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) : ∀ n : Fin (NT + 1), Fin (N n) → ℝ :=
  lam - (lam n₁ j₁) • (Pi.single n₁ (Pi.single j₁ 1) : ∀ n, Fin (N n) → ℝ) +
    (θ * lam n₁ j₁) • (Pi.single n₂ (Pi.single j₂ 1) : ∀ n, Fin (N n) → ℝ)

theorem shiftAttenuatedIntensity_def (N : Fin (NT + 1) → ℕ)
    (n₁ : Fin (NT + 1)) (j₁ : Fin (N n₁)) (n₂ : Fin (NT + 1)) (j₂ : Fin (N n₂)) (θ : ℝ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    shiftAttenuatedIntensity N n₁ j₁ n₂ j₂ θ lam =
      lam - (lam n₁ j₁) • (Pi.single n₁ (Pi.single j₁ 1) : ∀ n, Fin (N n) → ℝ) +
        (θ * lam n₁ j₁) • (Pi.single n₂ (Pi.single j₂ 1) : ∀ n, Fin (N n) → ℝ) := by rfl

@[simp, grind =]
theorem shiftAttenuatedIntensity_apply (N : Fin (NT + 1) → ℕ)
    (n₁ : Fin (NT + 1)) (j₁ : Fin (N n₁)) (n₂ : Fin (NT + 1)) (j₂ : Fin (N n₂)) (θ : ℝ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (n : Fin (NT + 1)) (j : Fin (N n)) :
    shiftAttenuatedIntensity N n₁ j₁ n₂ j₂ θ lam n j =
      lam n j - lam n₁ j₁ * (Pi.single n₁ (Pi.single j₁ 1) : ∀ k, Fin (N k) → ℝ) n j +
        (θ * lam n₁ j₁) * (Pi.single n₂ (Pi.single j₂ 1) : ∀ k, Fin (N k) → ℝ) n j := by rfl

/-- Constructive mass-transfer invariance and `ℓ₁` reduction: for distinct candidate indices
`(⟨n₁, j₁⟩ : Σ n, Fin (N n)) ≠ ⟨n₂, j₂⟩` with `pto (... e₁) = θ • pto (... e₂)` and `0 ≤ θ`,
`shiftAttenuatedIntensity` remains in `nonnegIntensityCone N`, zeroes out coordinate `(n₁, j₁)`,
leaves `pto (paramToSourceLM ...)` completely unchanged, and reduces `totalL1Penalty` by
`(1 - θ) * lam n₁ j₁`. -/
theorem shiftAttenuatedIntensity_pto_eq_and_l1_sub {α : Type*}
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {n₁ n₂ : Fin (NT + 1)} {j₁ : Fin (N n₁)} {j₂ : Fin (N n₂)}
    (hne : (⟨n₁, j₁⟩ : Σ n, Fin (N n)) ≠ ⟨n₂, j₂⟩) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hatten : pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1))) =
      θ • pto (paramToSourceLM N Svec cand (Pi.single n₂ (Pi.single j₂ 1))))
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    let lamShift := shiftAttenuatedIntensity N n₁ j₁ n₂ j₂ θ lam
    lamShift ∈ nonnegIntensityCone N ∧ lamShift n₁ j₁ = 0 ∧
      pto (paramToSourceLM N Svec cand lamShift) = pto (paramToSourceLM N Svec cand lam) ∧
      totalL1Penalty N lamShift = totalL1Penalty N lam - (1 - θ) * lam n₁ j₁ := by
  intro lamShift
  have he₂_at_1 : atomUnit N n₂ j₂ n₁ j₁ = 0 := by
    by_cases hn : n₁ = n₂
    · subst hn; simp [atomUnit, Pi.single_eq_of_ne (fun hj : j₁ = j₂ ↦ hne (by subst hj; rfl))]
    · simp [atomUnit, Pi.single_eq_of_ne hn]
  have hzero_at_1 : lamShift n₁ j₁ = 0 := by
    dsimp [lamShift]; rw [shiftAttenuatedIntensity_apply]
    change _ - _ * atomUnit N n₁ j₁ n₁ j₁ + _ * atomUnit N n₂ j₂ n₁ j₁ = 0
    rw [he₂_at_1]; simp [atomUnit]
  have hmem : lamShift ∈ nonnegIntensityCone N := by
    intro n j; by_cases hn : n = n₁
    · subst hn; by_cases hj : j = j₁
      · subst hj; exact hzero_at_1.symm.le
      · dsimp [lamShift]; rw [shiftAttenuatedIntensity_apply]
        have he₁ : atomUnit N n j₁ n j = 0 := by simp [atomUnit, Pi.single_eq_of_ne hj]
        change 0 ≤ lam n j - lam n j₁ * atomUnit N n j₁ n j + (θ * lam n j₁) * atomUnit N n₂ j₂ n j
        rw [he₁, mul_zero, sub_zero]
        exact add_nonneg (hlam n j) (mul_nonneg (mul_nonneg hθ0 (hlam n j₁))
          (single_mem_nonnegIntensityCone N n₂ j₂ zero_le_one n j))
    · dsimp [lamShift]; rw [shiftAttenuatedIntensity_apply]
      have he₁ : atomUnit N n₁ j₁ n j = 0 := by simp [atomUnit, Pi.single_eq_of_ne hn]
      change 0 ≤ lam n j - lam n₁ j₁ * atomUnit N n₁ j₁ n j + (θ * lam n₁ j₁) * atomUnit N n₂ j₂ n j
      rw [he₁, mul_zero, sub_zero]
      exact add_nonneg (hlam n j) (mul_nonneg (mul_nonneg hθ0 (hlam n₁ j₁))
        (single_mem_nonnegIntensityCone N n₂ j₂ zero_le_one n j))
  have hpto_eq : pto (paramToSourceLM N Svec cand lamShift) =
      pto (paramToSourceLM N Svec cand lam) := by
    let A := pto.comp (paramToSourceLM N Svec cand)
    change A lamShift = A lam; dsimp [lamShift]
    rw [shiftAttenuatedIntensity_def, map_add, map_sub, map_smul, map_smul]
    change A lam - lam n₁ j₁ • pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1))) +
        (θ * lam n₁ j₁) • pto (paramToSourceLM N Svec cand (Pi.single n₂ (Pi.single j₂ 1))) = A lam
    rw [hatten, smul_smul, mul_comm (lam n₁ j₁) θ]; abel
  have hl1_eq : totalL1Penalty N lamShift = totalL1Penalty N lam - (1 - θ) * lam n₁ j₁ := by
    have hsum_one : ∀ (n₀ : Fin (NT + 1)) (j₀ : Fin (N n₀)),
        (∑ n : Fin (NT + 1), ∑ j : Fin (N n), atomUnit N n₀ j₀ n j) = 1 := fun n₀ j₀ ↦ by
      simpa using sum_atomUnit_mul N n₀ j₀ (fun _ _ ↦ 1)
    rw [totalL1Penalty_of_mem_nonnegIntensityCone hmem,
      totalL1Penalty_of_mem_nonnegIntensityCone hlam]
    dsimp [lamShift]
    simp_rw [shiftAttenuatedIntensity_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change (∑ x, ∑ x_1, lam x x_1) - lam n₁ j₁ * (∑ x, ∑ x_1, atomUnit N n₁ j₁ x x_1) +
        θ * lam n₁ j₁ * (∑ x, ∑ x_1, atomUnit N n₂ j₂ x x_1) = _
    rw [hsum_one n₁ j₁, hsum_one n₂ j₂]; ring
  exact ⟨hmem, hzero_at_1, hpto_eq, hl1_eq⟩

/-- Temporal attenuation / late-activation bias theorem: whenever candidate `(n₁, j₁)` is distinct
from `(n₂, j₂)` and its observable vector is strictly attenuated relative to `(n₂, j₂)`
(`pto (... e₁) = θ • pto (... e₂)` with `0 ≤ θ` and `θ < 1`), for `0 < αReg` and any `σ : ℝ`,
EVERY global minimizer `lam ∈ nonnegIntensityCone N` of `finiteSubproblemObj` assigns zero
intensity `lam n₁ j₁ = 0` to the attenuated candidate. -/
theorem temporalAttenuation_shifts_minimizer_to_later_step {α : Type*}
    (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {n₁ n₂ : Fin (NT + 1)} {j₁ : Fin (N n₁)} {j₂ : Fin (N n₂)}
    (hne : (⟨n₁, j₁⟩ : Σ n, Fin (N n)) ≠ ⟨n₂, j₂⟩) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hatten : pto (paramToSourceLM N Svec cand (Pi.single n₁ (Pi.single j₁ 1))) =
      θ • pto (paramToSourceLM N Svec cand (Pi.single n₂ (Pi.single j₂ 1))))
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (hmin : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam) : lam n₁ j₁ = 0 := by
  rcases shiftAttenuatedIntensity_pto_eq_and_l1_sub pto N Svec cand hne hθ0 hatten hlam with
    ⟨hmem_shift, -, hpto_eq, hl1_eq⟩
  have hle := hmin hmem_shift
  change finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤
      finiteSubproblemObj σ αReg pto dMeas N Svec cand
        (shiftAttenuatedIntensity N n₁ j₁ n₂ j₂ θ lam) at hle
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def, hpto_eq, hl1_eq] at hle
  have hprod_nonpos : αReg * ((1 - θ) * lam n₁ j₁) ≤ 0 := by linarith
  have hcoef_pos : 0 < αReg * (1 - θ) := mul_pos hα (sub_pos.mpr hθ1)
  refine le_antisymm ?_ (hlam n₁ j₁)
  by_contra hpos; push Not at hpos; linarith [mul_pos hcoef_pos hpos]

/-- Terminal-step deactivation corollary for `discretePtoLM`: when `0 < αReg`, every global
minimizer `lam ∈ nonnegIntensityCone N` assigns zero intensity `lam (Fin.last NT) j = 0` at the
terminal time index `Fin.last NT` because terminal source pulses produce zero observations. -/
theorem minimizer_terminal_step_eq_zero {α : Type*}
    (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ}
    (hlam : lam ∈ nonnegIntensityCone N)
    (hmin : IsMinOn
      (finiteSubproblemObj σ αReg (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec cand)
      (nonnegIntensityCone N) lam)
    (j : Fin (N (Fin.last NT))) : lam (Fin.last NT) j = 0 := by
  have hkkt := (isMinOn_nonneg_finiteSubproblemObj_iff_kkt σ αReg
    (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec cand hlam).mp hmin
  rcases (hlam (Fin.last NT) j).eq_or_lt with hzero | hpos
  · exact hzero.symm
  · have heq := hkkt.2 (Fin.last NT) j hpos
    rw [candidateDualScore_discretePtoLM_last] at heq; linarith

end KKTAndTemporalBias

end Papers.arxiv_2603_12969
