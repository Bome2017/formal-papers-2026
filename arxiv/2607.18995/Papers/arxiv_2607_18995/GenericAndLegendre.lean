module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2607_18995.Defs
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# GENERIC Tangent Linearisation and the Legendre-Fenchel Continuum Bridge

Nonlinear GENERIC thermodynamics and continuum-mechanics bridges for `arXiv:2607.18995v1`:
GENERIC dual degeneracy and $\mathsf{D} + \mathsf{L}$ linearisation, Legendre-Fenchel duality via
`TauCeti.fenchelConjugate`, Love-Weber stress/strain-rate pullback, compliance singularity, and
exponential Lyapunov decay of $\dot{\mathbf{x}} = -(\mathsf{D} + \mathsf{L})\mathbf{x}$.

## Main declarations

* `Papers.«arxiv-2607.18995».GenericStateOperator`, `Papers.«arxiv-2607.18995».genericDrift`,
  `Papers.«arxiv-2607.18995».hasDerivAt_energy_along_genericDrift`,
  `Papers.«arxiv-2607.18995».generic_linearisation_decomp`,
  `Papers.«arxiv-2607.18995».det_statePoissonOp_fin_odd_eq_zero`,
  `Papers.«arxiv-2607.18995».vmcGenericOperator_nonvacuous`
* `Papers.«arxiv-2607.18995».dotPairing`, `Papers.«arxiv-2607.18995».quadPrimalPotential`,
  `Papers.«arxiv-2607.18995».quadDualPotential`, `Papers.«arxiv-2607.18995».augmentedFlux`,
  `Papers.«arxiv-2607.18995».fenchelConjugate_quadPrimalPotential`,
  `Papers.«arxiv-2607.18995».fenchelBiconjugate_quadPrimalPotential`,
  `Papers.«arxiv-2607.18995».hasFDerivAt_quadDualPotential`
* `Papers.«arxiv-2607.18995».meanStress`, `Papers.«arxiv-2607.18995».devTensor`,
  `Papers.«arxiv-2607.18995».loveWeber_stress_mapping`,
  `Papers.«arxiv-2607.18995».not_exists_loveWeber_stress_pos_meanStress`,
  `Papers.«arxiv-2607.18995».loveWeber_stress_mapping_sign_counterexample`,
  `Papers.«arxiv-2607.18995».greenStrain`, `Papers.«arxiv-2607.18995».lagrangianStrainRate`,
  `Papers.«arxiv-2607.18995».symmBlock_mul_eq_lagrangianStrainRate`,
  `Papers.«arxiv-2607.18995».exists_twoSided_compliance_iff_det_ne_zero`,
  `Papers.«arxiv-2607.18995».exists_null_strain_of_det_eq_zero`,
  `Papers.«arxiv-2607.18995».lyapunov_exponential_decay_of_relaxation`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`), §2 (`\label{sec:framework}`): Mielke limit at
  $\mathsf{L} = 0$, GENERIC Casimir symmetry, and Legendre-Fenchel compliance bridge.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`), §S1 (`\label{app:generic}`) and §S2
  (`\label{app:legendre_bridge}`): `\label{eq:GENERIC_full}`, `\label{eq:generic_linearisation}`,
  `\label{eq:casimir_linear}`, odd-size $\det(L(\mathbf{x})) = 0$, `\label{eq:legendre_transform}`,
  `\label{eq:flow_rule_dual}`, `\label{eq:full_flow_legendre}`, `\label{eq:stress_mapping}`,
  `\label{eq:lagrangian_strain_mapping}`, `\label{eq:compliance_singularity}`, and Lyapunov decay.

## Formalization notes

In `Paper1_Foundations_Supplement.tex` (§S2, Eq. `\label{eq:stress_mapping}`, lines 118--122 of
`arXiv:2607.18995v1`), compression-positive $\boldsymbol{\sigma} = -p\mathbf{I} + \mathbf{s}$ is
combined with $p = \mathrm{tr}(\boldsymbol{\sigma})/3 = A_v / V$ and
$\mathbf{s} = \mathrm{dev}(\boldsymbol{\sigma}) = \mathbf{A}_{\mathrm{conf}}/V$. Since
$\mathrm{tr}(\mathrm{dev}(\boldsymbol{\sigma})) = 0$, $\boldsymbol{\sigma} = -p\mathbf{I} +
\mathbf{s}$ gives $\mathrm{tr}(\boldsymbol{\sigma})/3 = -p = -A_v/V$ rather than $+A_v/V$ whenever
$A_v \neq 0$ and $V \neq 0$ (`not_exists_loveWeber_stress_pos_meanStress`,
`loveWeber_stress_mapping_sign_counterexample`, repaired in `loveWeber_stress_mapping`; see
`README.md#formalization-notes`).
-/
public section
namespace Papers.arxiv_2607_18995
open Matrix

/-! ### 1. Bilinear Channel Pairing and Calculus Helpers -/
section PairingAndCalculus
/-- Canonical $\mathbb{R}$-bilinear `dotProduct` pairing on finite channel space `n → ℝ`. -/
def dotPairing (n : Type*) [Fintype n] : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ where
  toFun u := { toFun := dotProduct u, map_add' := dotProduct_add u,
               map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] }
  map_add' u₁ u₂ := by ext v; exact add_dotProduct u₁ u₂ v
  map_smul' c u := by ext v; simp [smul_dotProduct, smul_eq_mul]
@[simp] theorem dotPairing_apply {n : Type*} [Fintype n] (u v : n → ℝ) :
    dotPairing n u v = dotProduct u v := by rfl
/-- Symmetry of the canonical channel `dotProduct` pairing under `LinearMap.flip`. -/
@[simp] theorem dotPairing_flip (n : Type*) [Fintype n] : (dotPairing n).flip = dotPairing n := by
  ext u v; exact dotProduct_comm v u
private theorem toCLM_dotPairing_apply {n : Type*} [Fintype n] (u v : n → ℝ) :
    ((dotPairing n u).toContinuousLinearMap) v = dotProduct u v := rfl
private theorem isSymm_of_posSemidef_real {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  have hH : Mᴴ = M := hM.isHermitian; rwa [conjTranspose_eq_transpose_of_trivial] at hH
private theorem hasDerivAt_dotProduct_pair {n : Type*} [Fintype n] {u v : ℝ → n → ℝ}
    {u' v' : n → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s)) (dotProduct u' (v t) + dotProduct (u t) v') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : n, u s i * v s i)
      (∑ i : n, (u' i * v t i + u t i * v' i)) t := HasDerivAt.fun_sum fun i _ ↦
    ((ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu).mul
      ((ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum
end PairingAndCalculus
/-! ### 2. GENERIC Structure, Dual Degeneracy, and Tangent Linearisation -/
section GenericFramework
/-- Local GENERIC operator quadruple $(L(\mathbf{x}), M(\mathbf{x}), \nabla E, \nabla S)$ on `n`. -/
@[ext] structure GenericStateOperator (n : Type*) [Fintype n] where
  /-- Antisymmetric Poisson matrix $L(\mathbf{x})$ governing reversible inter-channel transport. -/
  poissonOp : Matrix n n ℝ
  /-- Symmetric positive semidefinite friction matrix $M(\mathbf{x})$ governing dissipation. -/
  frictionOp : Matrix n n ℝ
  /-- Energy gradient $\delta E / \delta \mathbf{x}$ at the current state. -/
  gradE : n → ℝ
  /-- Entropy gradient $\delta S / \delta \mathbf{x}$ at the current state. -/
  gradS : n → ℝ
  /-- Skew-symmetry $L(\mathbf{x})^T = -L(\mathbf{x})$ of the Poisson operator. -/
  poisson_skew : poissonOpᵀ = -poissonOp
  /-- Positive semidefiniteness $M(\mathbf{x}) \succeq 0$ of the friction operator. -/
  friction_posSemidef : frictionOp.PosSemidef
  /-- Reversible Casimir degeneracy $L(\mathbf{x}) \nabla S = \mathbf{0}$. -/
  casimir_deg : poissonOp *ᵥ gradS = 0
  /-- Irreversible energy degeneracy $M(\mathbf{x}) \nabla E = \mathbf{0}$. -/
  energy_deg : frictionOp *ᵥ gradE = 0
section GenericOps
variable {n : Type*} [Fintype n]
/-- Full GENERIC evolution velocity $L(\mathbf{x})\nabla E + M(\mathbf{x})\nabla S$. -/
def genericDrift (G : GenericStateOperator n) : n → ℝ :=
  G.poissonOp *ᵥ G.gradE + G.frictionOp *ᵥ G.gradS
theorem genericDrift_def (G : GenericStateOperator n) :
    genericDrift G = G.poissonOp *ᵥ G.gradE + G.frictionOp *ᵥ G.gradS := by rfl
@[simp] theorem genericDrift_apply (G : GenericStateOperator n) (i : n) :
    genericDrift G i = (G.poissonOp *ᵥ G.gradE) i + (G.frictionOp *ᵥ G.gradS) i := by rfl
/-- Symmetry $M(\mathbf{x})^T = M(\mathbf{x})$ of the real GENERIC friction matrix. -/
theorem isSymm_frictionOp (G : GenericStateOperator n) : G.frictionOp.IsSymm :=
  isSymm_of_posSemidef_real G.friction_posSemidef
/-- Instantaneous energy conservation $\langle \nabla E, \dot{\mathbf{x}} \rangle = 0$. -/
theorem dotProduct_gradE_genericDrift (G : GenericStateOperator n) :
    dotProduct G.gradE (genericDrift G) = 0 := by
  rw [genericDrift_def, dotProduct_add, dotProduct_mulVec_self_eq_zero_of_skew G.poisson_skew,
    zero_add, dotProduct_mulVec, ← mulVec_transpose, (isSymm_frictionOp G : G.frictionOpᵀ = _),
    G.energy_deg, zero_dotProduct]
/-- Exact energy conservation $\frac{d}{dt}(E \circ \mathbf{x})(t) = 0$ along any GENERIC curve. -/
theorem hasDerivAt_energy_along_genericDrift
    {G : (n → ℝ) → GenericStateOperator n} {E : (n → ℝ) → ℝ} {x : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (genericDrift (G (x t))) t)
    (hE : HasFDerivAt E (dotPairing n (G (x t)).gradE).toContinuousLinearMap (x t)) :
    HasDerivAt (E ∘ x) 0 t := by
  simpa only [toCLM_dotPairing_apply, dotProduct_gradE_genericDrift] using hE.comp_hasDerivAt t hx
/-- GENERIC entropy rate reduces to friction dissipation $\langle \nabla S, M \nabla S \rangle$. -/
theorem dotProduct_gradS_genericDrift (G : GenericStateOperator n) :
    dotProduct G.gradS (genericDrift G) = dotProduct G.gradS (G.frictionOp *ᵥ G.gradS) := by
  rw [genericDrift_def, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, G.poisson_skew,
    neg_mulVec, G.casimir_deg, neg_zero, zero_dotProduct, zero_add]
/-- Second Law of Thermodynamics: $0 \le \langle \nabla S, \dot{\mathbf{x}} \rangle$. -/
theorem dotProduct_gradS_genericDrift_nonneg (G : GenericStateOperator n) :
    0 ≤ dotProduct G.gradS (genericDrift G) := by
  rw [dotProduct_gradS_genericDrift]; simpa using G.friction_posSemidef.re_dotProduct_nonneg G.gradS
/-- Trajectory Second Law: entropy rate equals $\langle \nabla S, M \nabla S \rangle \ge 0$. -/
theorem hasDerivAt_entropy_along_genericDrift
    {G : (n → ℝ) → GenericStateOperator n} {S : (n → ℝ) → ℝ} {x : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (genericDrift (G (x t))) t)
    (hS : HasFDerivAt S (dotPairing n (G (x t)).gradS).toContinuousLinearMap (x t)) :
    HasDerivAt (S ∘ x) (dotProduct (G (x t)).gradS ((G (x t)).frictionOp *ᵥ (G (x t)).gradS)) t ∧
      0 ≤ deriv (S ∘ x) t := by
  have hcomp := hS.comp_hasDerivAt t hx
  rw [toCLM_dotPairing_apply, dotProduct_gradS_genericDrift] at hcomp
  exact ⟨hcomp, by rw [hcomp.deriv, ← dotProduct_gradS_genericDrift]; exact
    dotProduct_gradS_genericDrift_nonneg (G (x t))⟩
/-- Casimir null-space symmetry: $\nabla S \in \ker L(\mathbf{x}) \cap \ker(-L(\mathbf{x}))$. -/
theorem gradS_mem_ker_poissonOp (G : GenericStateOperator n) :
    G.gradS ∈ LinearMap.ker G.poissonOp.mulVecLin ∧
      G.gradS ∈ LinearMap.ker (-G.poissonOp).mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, neg_mulVec, G.casimir_deg, neg_zero, and_self]
/-- Energy degeneracy in kernel form: $\nabla E \in \ker M(\mathbf{x})$. -/
theorem gradE_mem_ker_frictionOp (G : GenericStateOperator n) :
    G.gradE ∈ LinearMap.ker G.frictionOp.mulVecLin := by simp [G.energy_deg]
/-- Force-coordinate tangent linearisation (`D = frictionOp`, `L = -poissonOp`) and Mielke limit. -/
theorem generic_linearisation_decomp (G : GenericStateOperator n) (δX : n → ℝ) :
    let D := G.frictionOp; let L := -G.poissonOp;
    -((D + L) *ᵥ δX) = -(D *ᵥ δX) - L *ᵥ δX ∧ symmBlock (D + L) = D ∧ skewBlock (D + L) = L ∧
      D.PosSemidef ∧ Lᵀ = -L ∧ (L = 0 → -((D + L) *ᵥ δX) = -(D *ᵥ δX)) := by
  dsimp only; have hL : (-G.poissonOp)ᵀ = -(-G.poissonOp) := by rw [transpose_neg, G.poisson_skew]
  obtain ⟨hD_eq, hL_eq⟩ := eq_symmBlock_and_skewBlock_of_add rfl (isSymm_frictionOp G) hL
  exact ⟨by rw [add_mulVec]; abel, hD_eq.symm, hL_eq.symm, G.friction_posSemidef, hL,
    fun h0 ↦ by rw [h0, add_zero]⟩
end GenericOps
/-- Global odd-size vanishing $\det(L(\mathbf{x})) = 0$ on `Fin (2 * m + 1)`. -/
theorem det_statePoissonOp_fin_odd_eq_zero {m : ℕ}
    {L : (Fin (2 * m + 1) → ℝ) → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hskew : ∀ x, (L x)ᵀ = -L x) (x : Fin (2 * m + 1) → ℝ) : (L x).det = 0 :=
  Matrix.det_eq_zero_of_transpose_eq_neg_of_odd (fun r hr ↦ by linarith) (hskew x) ⟨m, by simp⟩
/-- Every state-dependent GENERIC operator on `Fin (2 * m + 1)` has $\det(L(\mathbf{x})) = 0$. -/
theorem det_poissonOp_fin_odd_eq_zero {m : ℕ}
    (G : (Fin (2 * m + 1) → ℝ) → GenericStateOperator (Fin (2 * m + 1)))
    (x : Fin (2 * m + 1) → ℝ) : (G x).poissonOp.det = 0 :=
  det_statePoissonOp_fin_odd_eq_zero (fun y ↦ (G y).poisson_skew) x
private theorem vmcContact_mulVec_nullVec (lVM lMC : ℝ) :
    vmcContactMatrix lVM lMC *ᵥ vmcNullVec lVM lMC = 0 := by
  ext i; rw [vmcContactMatrix_def, vmcSkewFull_def]; fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, vmcNullVec_zero, vmcNullVec_one, vmcNullVec_two]
  ring
/-- Concrete 3-channel VMC witness for `GenericStateOperator (Fin 3)` on `vmcContactMatrix`. -/
noncomputable def vmcGenericOperator (lVM lMC mV mC eM : ℝ) (hmV : 0 ≤ mV) (hmC : 0 ≤ mC) :
    GenericStateOperator (Fin 3) where
  poissonOp := vmcContactMatrix lVM lMC
  frictionOp := Matrix.diagonal ![mV, 0, mC]
  gradE := ![0, eM, 0]
  gradS := vmcNullVec lVM lMC
  poisson_skew := transpose_vmcContactMatrix lVM lMC
  friction_posSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [hmV, hmC]
  casimir_deg := vmcContact_mulVec_nullVec lVM lMC
  energy_deg := by ext i; fin_cases i <;> simp [mulVec_diagonal]
@[simp] theorem vmcGenericOperator_poissonOp (a b mV mC eM : ℝ) (h₁ : 0 ≤ mV) (h₂ : 0 ≤ mC) :
    (vmcGenericOperator a b mV mC eM h₁ h₂).poissonOp = vmcContactMatrix a b := by rfl
@[simp] theorem vmcGenericOperator_frictionOp (a b mV mC eM : ℝ) (h₁ : 0 ≤ mV) (h₂ : 0 ≤ mC) :
    (vmcGenericOperator a b mV mC eM h₁ h₂).frictionOp = Matrix.diagonal ![mV, 0, mC] := by rfl
@[simp] theorem vmcGenericOperator_gradE (a b mV mC eM : ℝ) (h₁ : 0 ≤ mV) (h₂ : 0 ≤ mC) :
    (vmcGenericOperator a b mV mC eM h₁ h₂).gradE = ![0, eM, 0] := by rfl
@[simp] theorem vmcGenericOperator_gradS (a b mV mC eM : ℝ) (h₁ : 0 ≤ mV) (h₂ : 0 ≤ mC) :
    (vmcGenericOperator a b mV mC eM h₁ h₂).gradS = vmcNullVec a b := by rfl
/-- Non-vacuity of `GenericStateOperator` on the 3-channel VMC triad: for $L_{VM}, L_{MC}, e_M
\neq 0$ and $m_V, m_C > 0$, both conservative and dissipative drifts are strictly nontrivial. -/
theorem vmcGenericOperator_nonvacuous {lVM lMC mV mC eM : ℝ}
    (hlVM : lVM ≠ 0) (hlMC : lMC ≠ 0) (hmV : 0 < mV) (hmC : 0 < mC) (heM : eM ≠ 0) :
    let G := vmcGenericOperator lVM lMC mV mC eM hmV.le hmC.le
    genericDrift G ≠ 0 ∧ 0 < dotProduct G.gradS (genericDrift G) ∧ G.poissonOp *ᵥ G.gradE ≠ 0 := by
  intro G; have hsqrt : 0 < Real.sqrt (lVM ^ 2 + lMC ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hent : 0 < dotProduct G.gradS (genericDrift G) := by
    rw [dotProduct_gradS_genericDrift]
    simp only [G, vmcGenericOperator_gradS, vmcGenericOperator_frictionOp, mulVec_diagonal,
      dotProduct, Fin.sum_univ_three, vmcNullVec_zero, vmcNullVec_one, vmcNullVec_two,
      cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
    nlinarith [sq_pos_of_ne_zero (div_ne_zero hlMC hsqrt.ne'),
      sq_pos_of_ne_zero (div_ne_zero hlVM hsqrt.ne')]
  refine ⟨fun hzero ↦ ?_, hent, fun hpzero ↦ ?_⟩
  · rw [hzero, dotProduct_zero] at hent; exact lt_irrefl (0 : ℝ) hent
  · have h0 := congr_fun hpzero 0
    simp only [G, vmcGenericOperator_poissonOp, vmcGenericOperator_gradE, vmcContactMatrix_def,
      vmcSkewFull_def, mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] at h0
    exact mul_ne_zero hlVM heM (by linarith)
end GenericFramework

/-! ### 3. Legendre-Fenchel Bridge on Canonical `TauCeti.fenchelConjugate` -/
section LegendreFenchelBridge
variable {n : Type*} [Fintype n]
/-- Dual dissipation potential $\frac{1}{2}\mathbf{X}^T\mathsf{D}\mathbf{X}$ on force space. -/
noncomputable def quadDualPotential (D : Matrix n n ℝ) (X : n → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * dotProduct X (D *ᵥ X)
theorem quadDualPotential_def (D : Matrix n n ℝ) (X : n → ℝ) :
    quadDualPotential D X = (2⁻¹ : ℝ) * dotProduct X (D *ᵥ X) := by rfl
@[simp] theorem quadDualPotential_zero (D : Matrix n n ℝ) : quadDualPotential D 0 = 0 := by
  simp [quadDualPotential]
/-- The dual dissipation potential equals half the irreversible entropy production rate. -/
theorem quadDualPotential_eq_half_entropyProd (D : Matrix n n ℝ) (X : n → ℝ) :
    quadDualPotential D X = (2⁻¹ : ℝ) * entropyProd D X := by
  rw [quadDualPotential_def, entropyProd_apply]
/-- Skew-symmetric conservative blocks $\mathsf{L}$ leave the quadratic dual potential invariant. -/
theorem quadDualPotential_add_skew {D L : Matrix n n ℝ} (hL : Lᵀ = -L) (X : n → ℝ) :
    quadDualPotential (D + L) X = quadDualPotential D X := by
  rw [quadDualPotential_def, quadDualPotential_def, add_mulVec, dotProduct_add,
    dotProduct_mulVec_self_eq_zero_of_skew hL X, add_zero]
/-- Fréchet derivative $\nabla_{\mathbf{X}}\Phi^* = \mathsf{D}\mathbf{X}$ for symmetric `D`. -/
theorem hasFDerivAt_quadDualPotential {D : Matrix n n ℝ} (hD : D.IsSymm) (X : n → ℝ) :
    HasFDerivAt (quadDualPotential D) (dotPairing n (D *ᵥ X)).toContinuousLinearMap X := by
  let proj : n → (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hterm : ∀ i j : n, HasFDerivAt (fun Y : n → ℝ ↦ Y i * (D i j * Y j))
      (X i • (D i j • proj j) + (D i j * X j) • proj i) X := fun i j ↦
    ((proj i).hasFDerivAt).mul (((proj j).hasFDerivAt).const_mul (D i j))
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j).const_mul (2⁻¹ : ℝ)
  have hfn : (fun Y : n → ℝ ↦ (2⁻¹ : ℝ) * ∑ i : n, ∑ j : n, Y i * (D i j * Y j)) =
      quadDualPotential D := by
    ext Y; simp only [quadDualPotential_def, dotProduct, mulVec, Finset.mul_sum]
  rw [hfn] at hsum; refine hsum.congr_fderiv ?_; ext H
  simp only [Finset.sum_add_distrib, smul_add, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, toCLM_dotPairing_apply, dotProduct, mulVec,
    Finset.sum_mul, proj]
  have hswap : (∑ x : n, ∑ y : n, X x * (D x y * H y)) = ∑ i : n, ∑ j : n, D i j * X j * H i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : D j i = D i j := congr_fun (congr_fun hD i) j; rw [hij]; ring
  rw [hswap]; ring
/-- Pointwise evaluation of `fderiv ℝ (quadDualPotential D) X` on any force perturbation `H`. -/
theorem fderiv_quadDualPotential_apply {D : Matrix n n ℝ} (hD : D.IsSymm) (X H : n → ℝ) :
    (fderiv ℝ (quadDualPotential D) X) H = dotProduct (D *ᵥ X) H := by
  rw [(hasFDerivAt_quadDualPotential hD X).fderiv, toCLM_dotPairing_apply]
/-- Augmented constitutive flux $\mathbf{J} = (\mathsf{D} + \mathsf{L})\mathbf{X}$. -/
def augmentedFlux (D L : Matrix n n ℝ) (X : n → ℝ) : n → ℝ := (D + L) *ᵥ X
theorem augmentedFlux_def (D L : Matrix n n ℝ) (X : n → ℝ) :
    augmentedFlux D L X = (D + L) *ᵥ X := by rfl
@[simp] theorem augmentedFlux_apply (D L : Matrix n n ℝ) (X : n → ℝ) (i : n) :
    augmentedFlux D L X i = ((D + L) *ᵥ X) i := by rfl
/-- Additive split of `augmentedFlux` into `D *ᵥ X` and gyroscopic drift `L *ᵥ X`. -/
theorem augmentedFlux_eq_add (D L : Matrix n n ℝ) (X : n → ℝ) :
    augmentedFlux D L X = D *ᵥ X + L *ᵥ X := add_mulVec D L X
/-- Work-free drift: `X ⬝ᵥ augmentedFlux D L X = 2 * quadDualPotential D X` when `Lᵀ = -L`. -/
theorem dotProduct_augmentedFlux_eq_two_mul_quadDualPotential {D L : Matrix n n ℝ}
    (hL : Lᵀ = -L) (X : n → ℝ) :
    dotProduct X (augmentedFlux D L X) = 2 * quadDualPotential D X := by
  rw [augmentedFlux_eq_add, dotProduct_add, dotProduct_mulVec_self_eq_zero_of_skew hL X,
    add_zero, quadDualPotential_def]; ring
section PrimalDuality
variable [DecidableEq n]
/-- Primal dissipation potential $\frac{1}{2}\mathbf{J}^T\mathsf{D}^{-1}\mathbf{J}$ on fluxes. -/
noncomputable def quadPrimalPotential (D : Matrix n n ℝ) (J : n → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * dotProduct J (D⁻¹ *ᵥ J)
theorem quadPrimalPotential_def (D : Matrix n n ℝ) (J : n → ℝ) :
    quadPrimalPotential D J = (2⁻¹ : ℝ) * dotProduct J (D⁻¹ *ᵥ J) := by rfl
@[simp] theorem quadPrimalPotential_zero (D : Matrix n n ℝ) : quadPrimalPotential D 0 = 0 := by
  simp [quadPrimalPotential]
/-- Nonnegativity $\Phi(\mathbf{J}) \ge 0$ of the primal potential for $\mathsf{D} \succ 0$. -/
theorem quadPrimalPotential_nonneg {D : Matrix n n ℝ} (hD : D.PosDef) (J : n → ℝ) :
    0 ≤ quadPrimalPotential D J := by
  have hnn : 0 ≤ dotProduct J (D⁻¹ *ᵥ J) := by simpa using hD.inv.posSemidef.re_dotProduct_nonneg J
  rw [quadPrimalPotential_def]; linarith
/-- Strict positivity $\Phi(\mathbf{J}) > 0$ for $\mathbf{J} \neq \mathbf{0}$ when `D.PosDef`. -/
theorem quadPrimalPotential_pos {D : Matrix n n ℝ} (hD : D.PosDef) {J : n → ℝ} (hJ : J ≠ 0) :
    0 < quadPrimalPotential D J := by
  have hpos : 0 < dotProduct J (D⁻¹ *ᵥ J) := by simpa using hD.inv.re_dotProduct_pos hJ
  rw [quadPrimalPotential_def]; linarith
private theorem quadFenchelResidual_identity {D : Matrix n n ℝ} (hD : D.PosDef) (J X : n → ℝ) :
    quadDualPotential D X - (dotPairing n J X - quadPrimalPotential D J) =
      (2⁻¹ : ℝ) * dotProduct (J - D *ᵥ X) (D⁻¹ *ᵥ (J - D *ᵥ X)) := by
  have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
  have hsymm : Dᵀ = D := isSymm_of_posSemidef_real hD.posSemidef
  have hinv_mul : D⁻¹ *ᵥ (D *ᵥ X) = X := by rw [mulVec_mulVec, nonsing_inv_mul D hdet, one_mulVec]
  have hcross : dotProduct (D *ᵥ X) (D⁻¹ *ᵥ J) = dotProduct J X := by
    calc dotProduct (D *ᵥ X) (D⁻¹ *ᵥ J)
        = dotProduct ((D⁻¹ *ᵥ J) ᵥ* D) X := by rw [dotProduct_comm, dotProduct_mulVec]
      _ = dotProduct ((D * D⁻¹) *ᵥ J) X := by rw [← mulVec_transpose, hsymm, mulVec_mulVec]
      _ = dotProduct J X := by rw [mul_nonsing_inv D hdet, one_mulVec]
  rw [mulVec_sub, hinv_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
    dotProduct_comm (D *ᵥ X) X, quadDualPotential_def, quadPrimalPotential_def, dotPairing_apply]
  ring
/-- Sharp Fenchel-Young bound $\langle \mathbf{J}, \mathbf{X} \rangle - \Phi(\mathbf{J}) \le
\Phi^*(\mathbf{X})$, with equality iff $\mathbf{J} = \mathsf{D}\mathbf{X}$. -/
theorem dotPairing_sub_quadPrimalPotential_le_and_eq_iff {D : Matrix n n ℝ} (hD : D.PosDef)
    (J X : n → ℝ) :
    dotPairing n J X - quadPrimalPotential D J ≤ quadDualPotential D X ∧
      (dotPairing n J X - quadPrimalPotential D J = quadDualPotential D X ↔ J = D *ᵥ X) := by
  have hid := quadFenchelResidual_identity hD J X
  have hnn := quadPrimalPotential_nonneg hD (J - D *ᵥ X); rw [quadPrimalPotential_def] at hnn
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hJ ↦ ?_⟩⟩
  · by_contra hne; have hpos := quadPrimalPotential_pos hD (sub_ne_zero.mpr hne)
    rw [quadPrimalPotential_def] at hpos; linarith
  · subst hJ; simp only [sub_self, mulVec_zero, dotProduct_zero, mul_zero] at hid; linarith
/-- Exact Legendre-Fenchel transform of `quadPrimalPotential` via `TauCeti.fenchelConjugate`. -/
theorem fenchelConjugate_quadPrimalPotential {D : Matrix n n ℝ} (hD : D.PosDef) (X : n → ℝ) :
    TauCeti.fenchelConjugate (dotPairing n) (fun J ↦ (quadPrimalPotential D J : EReal)) X =
      (quadDualPotential D X : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (dotPairing n) fun J ↦ ?_) ?_
  · rw [← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (dotPairing_sub_quadPrimalPotential_le_and_eq_iff hD J X).1
  · have hlow := TauCeti.sub_le_fenchelConjugate (dotPairing n)
      (fun J ↦ (quadPrimalPotential D J : EReal)) (D *ᵥ X) X
    have hatt := (dotPairing_sub_quadPrimalPotential_le_and_eq_iff hD (D *ᵥ X) X).2.mpr rfl
    rwa [← EReal.coe_sub, hatt] at hlow
/-- Involutive Fenchel-Moreau biconjugacy $\Phi^{**} = \Phi$ under `(dotPairing n).flip`. -/
theorem fenchelBiconjugate_quadPrimalPotential {D : Matrix n n ℝ} (hD : D.PosDef) (J : n → ℝ) :
    TauCeti.fenchelConjugate (dotPairing n).flip
        (TauCeti.fenchelConjugate (dotPairing n) (fun J' ↦ (quadPrimalPotential D J' : EReal))) J =
      (quadPrimalPotential D J : EReal) := by
  have hconj : TauCeti.fenchelConjugate (dotPairing n)
      (fun J' ↦ (quadPrimalPotential D J' : EReal)) =
        fun X ↦ (quadPrimalPotential D⁻¹ X : EReal) := by
    ext X; rw [fenchelConjugate_quadPrimalPotential hD X]; congr 1
    have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
    rw [quadDualPotential_def, quadPrimalPotential_def, nonsing_inv_nonsing_inv D hdet]
  rw [dotPairing_flip, hconj, fenchelConjugate_quadPrimalPotential hD.inv J, quadDualPotential_def,
    ← quadPrimalPotential_def]
/-- Fréchet derivative $\nabla_{\mathbf{J}}\Phi(\mathbf{J}) = \mathsf{D}^{-1}\mathbf{J}$. -/
theorem hasFDerivAt_quadPrimalPotential {D : Matrix n n ℝ} (hD : D.PosDef) (J : n → ℝ) :
    HasFDerivAt (quadPrimalPotential D) (dotPairing n (D⁻¹ *ᵥ J)).toContinuousLinearMap J :=
  hasFDerivAt_quadDualPotential (isSymm_of_posSemidef_real hD.inv.posSemidef) J
end PrimalDuality
end LegendreFenchelBridge

/-! ### 4. Love-Weber Stress Mapping, Compliance Singularity, and Lyapunov Decay -/
section LoveWeberAndCompliance
/-- Hydrostatic mean stress $\frac{1}{3}\mathrm{tr}(\boldsymbol{\sigma})$ of a spatial tensor. -/
noncomputable def meanStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := σ.trace / 3
theorem meanStress_def (σ : Matrix (Fin 3) (Fin 3) ℝ) : meanStress σ = σ.trace / 3 := by rfl
@[simp] theorem meanStress_zero : meanStress 0 = 0 := by simp [meanStress]
/-- Deviatoric part $\boldsymbol{\sigma} - \mathrm{meanStress}(\boldsymbol{\sigma})\mathbf{I}$. -/
noncomputable def devTensor (σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σ - meanStress σ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem devTensor_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    devTensor σ = σ - meanStress σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp] theorem devTensor_apply (σ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    devTensor σ i j = σ i j - meanStress σ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp [devTensor]
/-- Every deviatoric $3 \times 3$ tensor has zero trace. -/
@[simp] theorem trace_devTensor (σ : Matrix (Fin 3) (Fin 3) ℝ) : (devTensor σ).trace = 0 := by
  rw [devTensor_def, trace_sub, trace_smul, trace_one, Fintype.card_fin, meanStress_def]; norm_num
/-- Additive hydrostatic-deviatoric decomposition of a $3 \times 3$ tensor. -/
theorem hydrostatic_add_devTensor (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    meanStress σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + devTensor σ = σ := by
  rw [devTensor_def, add_sub_cancel]
/-- Love-Weber Cauchy stress scaling and force-moment recovery for $V \neq 0$ and traceless
$\mathbf{A}_{\mathrm{conf}}$. -/
theorem loveWeber_stress_mapping {V A_v : ℝ} {A_conf : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A_conf.trace = 0) (hV : V ≠ 0) :
    let σ := (V⁻¹ : ℝ) • (-A_v • (1 : Matrix (Fin 3) (Fin 3) ℝ) + A_conf)
    meanStress σ = -A_v / V ∧ devTensor σ = (V⁻¹ : ℝ) • A_conf ∧
      V * meanStress σ = -A_v ∧ V • devTensor σ = A_conf := by
  intro σ
  have hm : meanStress σ = -A_v / V := by
    rw [meanStress_def, trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin, hA]
    simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  have hd : devTensor σ = (V⁻¹ : ℝ) • A_conf := by
    rw [devTensor_def, hm]; ext i j
    simp only [σ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  exact ⟨hm, hd, by rw [hm]; field_simp [hV], by rw [hd, smul_smul, mul_inv_cancel₀ hV, one_smul]⟩

/-- Sign discrepancy in `Paper1_Foundations_Supplement.tex` Eq. `\label{eq:stress_mapping}`
(lines 118--122): for $V \neq 0$, $A_v \neq 0$, and traceless $\mathbf{A}_{\mathrm{conf}}$, no
$3 \times 3$ tensor $\boldsymbol{\sigma}$ simultaneously satisfies
$\mathrm{tr}(\boldsymbol{\sigma})/3 = A_v/V$, $\mathrm{dev}(\boldsymbol{\sigma}) =
\mathbf{A}_{\mathrm{conf}}/V$, and $\boldsymbol{\sigma} = -(A_v/V)\mathbf{I} +
\mathbf{A}_{\mathrm{conf}}/V$. -/
theorem not_exists_loveWeber_stress_pos_meanStress {V A_v : ℝ}
    {A_conf : Matrix (Fin 3) (Fin 3) ℝ} (hA : A_conf.trace = 0) (hV : V ≠ 0) (hAv : A_v ≠ 0) :
    ¬ ∃ σ : Matrix (Fin 3) (Fin 3) ℝ,
        meanStress σ = A_v / V ∧ devTensor σ = (V⁻¹ : ℝ) • A_conf ∧
          σ = -(A_v / V) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (V⁻¹ : ℝ) • A_conf := by
  rintro ⟨σ, hm_pos, _, hσ⟩
  have hconv : σ = (V⁻¹ : ℝ) • (-A_v • (1 : Matrix (Fin 3) (Fin 3) ℝ) + A_conf) := by
    rw [hσ]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
  have hm_neg : meanStress σ = -(A_v / V) := by
    rw [hconv, (loveWeber_stress_mapping hA hV).1, neg_div]
  have hzero : A_v / V = 0 := by linarith
  exact div_ne_zero hAv hV hzero

/-- Concrete non-degenerate $3 \times 3$ instantiation of the Love-Weber hydrostatic sign
discrepancy on $V = 1$, $A_v = 1$, and symmetric traceless $\mathbf{A}_{\mathrm{conf}} =
\mathrm{diag}(1, -1, 0)$. -/
theorem loveWeber_stress_mapping_sign_counterexample :
    let V : ℝ := 1
    let A_v : ℝ := 1
    let A_conf : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 0]
    let p : ℝ := A_v / V
    let s : Matrix (Fin 3) (Fin 3) ℝ := (V⁻¹ : ℝ) • A_conf
    let σ : Matrix (Fin 3) (Fin 3) ℝ := -p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s
    0 < V ∧ 0 < A_v ∧ A_conf.IsSymm ∧ A_conf.trace = 0 ∧ A_conf ≠ 0 ∧
      devTensor σ = s ∧ meanStress σ = -A_v / V ∧ meanStress σ ≠ A_v / V ∧
      ¬ ∃ σ' : Matrix (Fin 3) (Fin 3) ℝ,
          meanStress σ' = A_v / V ∧ devTensor σ' = s ∧
            σ' = -p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s := by
  intro V A_v A_conf p s σ
  have hsymm : A_conf.IsSymm := isSymm_diagonal ![1, -1, 0]
  have htr : A_conf.trace = 0 := by
    simp [A_conf, trace_diagonal, Fin.sum_univ_three]
  have hne : A_conf ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [A_conf] at h00
  have hσ_eq : σ = (V⁻¹ : ℝ) • (-A_v • (1 : Matrix (Fin 3) (Fin 3) ℝ) + A_conf) := by
    ext i j; simp [σ, p, s, V, A_v]
  have hmap := loveWeber_stress_mapping (V := V) (A_v := A_v) htr one_ne_zero
  have hm_σ : meanStress σ = -A_v / V := by rw [hσ_eq]; exact hmap.1
  have hd_σ : devTensor σ = s := by rw [hσ_eq]; exact hmap.2.1
  refine ⟨zero_lt_one, zero_lt_one, hsymm, htr, hne, hd_σ, hm_σ, ?_,
    not_exists_loveWeber_stress_pos_meanStress htr one_ne_zero one_ne_zero⟩
  rw [hm_σ]; norm_num

/-- Green-Lagrangian finite strain $\frac{1}{2}(\mathbf{F}^T\mathbf{F} - \mathbf{I})$. -/
noncomputable def greenStrain (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2⁻¹ : ℝ) • (Fᵀ * F - 1)
theorem greenStrain_def (F : Matrix (Fin 3) (Fin 3) ℝ) : greenStrain F = (2⁻¹ : ℝ) • (Fᵀ * F - 1) :=
  by rfl
@[simp] theorem greenStrain_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    greenStrain F i j = (2⁻¹ : ℝ) * ((Fᵀ * F) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  simp [greenStrain]
/-- Symmetry $\mathbf{E}^T = \mathbf{E}$ of the Green-Lagrangian strain tensor. -/
@[simp] theorem transpose_greenStrain (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (greenStrain F)ᵀ = greenStrain F := by
  rw [greenStrain_def, transpose_smul, transpose_sub, transpose_mul, transpose_transpose,
    transpose_one]
/-- Kinematic pullback of volumetric, compliance, and frictional rates to $\dot{\mathbf{E}}$. -/
noncomputable def lagrangianStrainRate (F : Matrix (Fin 3) (Fin 3) ℝ) (V δv : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (Ac Ef : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fᵀ * ((3⁻¹ * δv) • 1 + (V⁻¹ : ℝ) • S Ac + Ef) * F
theorem lagrangianStrainRate_def (F : Matrix (Fin 3) (Fin 3) ℝ) (V δv : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (Ac Ef : Matrix (Fin 3) (Fin 3) ℝ) :
    lagrangianStrainRate F V δv S Ac Ef = Fᵀ * ((3⁻¹ * δv) • 1 + (V⁻¹ : ℝ) • S Ac + Ef) * F := by
  rfl
@[simp] theorem lagrangianStrainRate_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (V δv : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (Ac Ef : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    lagrangianStrainRate F V δv S Ac Ef i j =
      (Fᵀ * ((3⁻¹ * δv) • 1 + (V⁻¹ : ℝ) • S Ac + Ef) * F) i j := by rfl
/-- Symmetry of `lagrangianStrainRate` whenever `S Ac` and `Ef` are symmetric. -/
theorem isSymm_lagrangianStrainRate {F : Matrix (Fin 3) (Fin 3) ℝ} {V δv : ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {Ac Ef : Matrix (Fin 3) (Fin 3) ℝ} (hS : (S Ac).IsSymm) (hF : Ef.IsSymm) :
    (lagrangianStrainRate F V δv S Ac Ef).IsSymm := by
  have hST : (S Ac)ᵀ = S Ac := hS; have hFT : Efᵀ = Ef := hF
  change (lagrangianStrainRate F V δv S Ac Ef)ᵀ = _
  rw [lagrangianStrainRate_def, transpose_mul, transpose_mul, transpose_transpose, transpose_add,
    transpose_add, transpose_smul, transpose_one, transpose_smul, hST, hFT, Matrix.mul_assoc]
/-- Green-Lagrangian strain-rate pullback: for $\det \mathbf{F} \neq 0$ and $V \neq 0$, pulling back
$\mathbf{D}_{\mathrm{spat}} = \mathrm{symmBlock}(\dot{\mathbf{F}}\mathbf{F}^{-1})$ yields
$\mathrm{symmBlock}(\mathbf{F}^T\dot{\mathbf{F}}) = \mathrm{lagrangianStrainRate}$. -/
theorem symmBlock_mul_eq_lagrangianStrainRate {F Fdot : Matrix (Fin 3) (Fin 3) ℝ} {V δv : ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {Ac Ef : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) (hV : V ≠ 0)
    (hvol : (symmBlock (Fdot * F⁻¹)).trace = δv)
    (hdev : V • devTensor (symmBlock (Fdot * F⁻¹)) = S Ac + V • Ef) :
    symmBlock (Fᵀ * Fdot) = lagrangianStrainRate F V δv S Ac Ef := by
  let Dsp := symmBlock (Fdot * F⁻¹); have hu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hdev' : devTensor Dsp = (V⁻¹ : ℝ) • S Ac + Ef := by
    simpa [Dsp, smul_add, inv_smul_smul₀ hV] using congr_arg ((V⁻¹ : ℝ) • ·) hdev
  have hDsp : Dsp = (3⁻¹ * δv) • 1 + (V⁻¹ : ℝ) • S Ac + Ef := by
    have hm : meanStress Dsp = 3⁻¹ * δv := by rw [meanStress_def, hvol]; ring
    rw [← hydrostatic_add_devTensor Dsp, hm, hdev', ← add_assoc]
  have h1 : Fᵀ * (Fdot * F⁻¹) * F = Fᵀ * Fdot := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul F hu, Matrix.mul_one]
  have h2 : Fᵀ * (Fdot * F⁻¹)ᵀ * F = Fdotᵀ * F := by
    have hFi : Fᵀ * (F⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul F hu, transpose_one]
    rw [transpose_mul, ← Matrix.mul_assoc Fᵀ, hFi, Matrix.one_mul]
  rw [lagrangianStrainRate_def, ← hDsp]; dsimp only [Dsp]
  rw [symmBlock_def, symmBlock_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, h1, h2, transpose_mul, transpose_transpose]
/-- Stiffness $\mathbb{C}_{\mathrm{dev}}$ has a two-sided compliance inverse iff $\det \neq 0$. -/
theorem exists_twoSided_compliance_iff_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (C_dev : Matrix m m ℝ) :
    (∃ S_dev : Matrix m m ℝ, C_dev * S_dev = 1 ∧ S_dev * C_dev = 1) ↔ C_dev.det ≠ 0 := by
  refine ⟨fun ⟨S_dev, hCS, _⟩ ↦ det_ne_zero_of_right_inverse hCS, fun hdet ↦ ?_⟩
  have hu : IsUnit C_dev.det := isUnit_iff_ne_zero.mpr hdet
  exact ⟨C_dev⁻¹, mul_nonsing_inv C_dev hu, nonsing_inv_mul C_dev hu⟩
/-- Reciprocal determinant law $\det(\mathbb{S}_{\mathrm{dev}}) = (\det \mathbb{C})^{-1}$. -/
theorem compliance_det_eq_inv {m : Type*} [Fintype m] [DecidableEq m]
    {C_dev S_dev : Matrix m m ℝ} (hCS : C_dev * S_dev = 1) :
    C_dev.det ≠ 0 ∧ S_dev = C_dev⁻¹ ∧ S_dev.det = (C_dev.det)⁻¹ :=
  ⟨det_ne_zero_of_right_inverse hCS, (inv_eq_right_inv hCS).symm,
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, hCS, det_one])⟩
/-- Loss of controllability at $\det(\mathbb{C}_{\mathrm{dev}}) = 0$: nonzero null-work strain. -/
theorem exists_null_strain_of_det_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {C_dev : Matrix m m ℝ} (hdet : C_dev.det = 0) :
    ∃ e : m → ℝ, e ≠ 0 ∧ C_dev *ᵥ e = 0 ∧ dotProduct e (C_dev *ᵥ e) = 0 := by
  have hnu : ¬ IsUnit C_dev := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact not_not.mpr hdet
  have hninj : ¬ Function.Injective C_dev.mulVec := by rwa [mulVec_injective_iff_isUnit]
  rw [Function.Injective] at hninj; push Not at hninj; obtain ⟨x, y, hxy, hne⟩ := hninj
  exact ⟨x - y, sub_ne_zero.mpr hne, by rw [mulVec_sub, hxy, sub_self],
    by rw [mulVec_sub, hxy, sub_self, dotProduct_zero]⟩
/-- Lyapunov dissipation rate $-\mathbf{x} \cdot \mathsf{D}\mathbf{x}$ along
$\dot{\mathbf{x}} = -(\mathsf{D} + \mathsf{L})\mathbf{x}$ for $\mathsf{L}^T = -\mathsf{L}$. -/
theorem hasDerivAt_quadraticLyapunov_of_relaxation {n : Type*} [Fintype n]
    {D L : Matrix n n ℝ} (hL : Lᵀ = -L) {x : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-((D + L) *ᵥ x t)) t) :
    HasDerivAt (fun s ↦ (2⁻¹ : ℝ) * dotProduct (x s) (x s)) (-dotProduct (x t) (D *ᵥ x t)) t := by
  refine ((hasDerivAt_dotProduct_pair hx hx).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
  rw [dotProduct_comm (-((D + L) *ᵥ x t)) (x t), dotProduct_neg, add_mulVec, dotProduct_add,
    dotProduct_mulVec_self_eq_zero_of_skew hL (x t), add_zero]; ring
/-- Strict Lyapunov decay at every $\mathbf{x}(t) \neq \mathbf{0}$ for $\mathsf{D} \succ 0$. -/
theorem quadraticLyapunov_deriv_neg_of_posDef {n : Type*} [Fintype n]
    {D L : Matrix n n ℝ} (hD : D.PosDef) (hL : Lᵀ = -L) {x : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-((D + L) *ᵥ x t)) t) (hxt : x t ≠ 0) :
    -dotProduct (x t) (D *ᵥ x t) < 0 ∧
      deriv (fun s ↦ (2⁻¹ : ℝ) * dotProduct (x s) (x s)) t < 0 := by
  have hpos : 0 < dotProduct (x t) (D *ᵥ x t) := by simpa using hD.re_dotProduct_pos hxt
  have hV := hasDerivAt_quadraticLyapunov_of_relaxation hL hx
  exact ⟨neg_lt_zero.mpr hpos, by rw [hV.deriv]; exact neg_lt_zero.mpr hpos⟩
private theorem rayleigh_lower_bound_minEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (v : n → ℝ) :
    0 < minEig hD.isHermitian ∧ minEig hD.isHermitian * dotProduct v v ≤ dotProduct v (D *ᵥ v) := by
  refine ⟨by rw [minEig_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hD.eigenvalues_pos i, ?_⟩
  let eigs : n → ℝ := hD.isHermitian.eigenvalues
  let U : Matrix n n ℝ := (hD.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hD.isHermitian.eigenvectorUnitary.2
  have hspec : D = U * diagonal eigs * Uᵀ := by
    simpa [U, eigs, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.spectral_theorem
  let w : n → ℝ := Uᵀ *ᵥ v
  have hvv : dotProduct v v = dotProduct w w := by
    calc dotProduct v v = dotProduct v ((U * Uᵀ) *ᵥ v) := by rw [hU_mul, one_mulVec]
      _ = dotProduct w w := by rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hvDv : dotProduct v (D *ᵥ v) = ∑ i : n, eigs i * (w i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [w, dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hvv, hvDv]; simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : minEig hD.isHermitian ≤ eigs i := by
    rw [minEig_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
  nlinarith [sq_nonneg (w i)]
/-- Exponential Lyapunov decay of $\dot{\mathbf{x}} = -(\mathsf{D} + \mathsf{L})\mathbf{x}$ at rate
$2\lambda_{\min}(\mathsf{D}) > 0$ on $[t_0, \infty)$ for skew-symmetric $\mathsf{L}$. -/
theorem lyapunov_exponential_decay_of_relaxation {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {D L : Matrix n n ℝ} (hD : D.PosDef) (hL : Lᵀ = -L)
    {x : ℝ → n → ℝ} (hx : ∀ s, HasDerivAt x (-((D + L) *ᵥ x s)) s) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    dotProduct (x t) (x t) ≤
      Real.exp (-2 * minEig hD.isHermitian * (t - t₀)) * dotProduct (x t₀) (x t₀) := by
  let μ := minEig hD.isHermitian
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * ((2⁻¹ : ℝ) * dotProduct (x s) (x s))
  have hg_deriv : ∀ s, HasDerivAt g
      (Real.exp (2 * μ * s) * (μ * dotProduct (x s) (x s) - dotProduct (x s) (D *ᵥ x s))) s :=
    fun s ↦ ((HasDerivAt.exp ((hasDerivAt_id s).const_mul (2 * μ))).mul
      (hasDerivAt_quadraticLyapunov_of_relaxation hL (hx s))).congr_deriv (by dsimp only [id]; ring)
  have hgt : g t ≤ g t₀ := image_le_of_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (B := fun _ ↦ g t₀) (B' := fun _ ↦ 0) le_rfl
    continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (g t₀))
    (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (rayleigh_lower_bound_minEig hD (x s)).2)) ⟨ht, le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-(2 * μ * t))).le
  have h1 : Real.exp (-(2 * μ * t)) * g t = (2⁻¹ : ℝ) * dotProduct (x t) (x t) := by
    simp only [g, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h2 : Real.exp (-(2 * μ * t)) * g t₀ =
      (2⁻¹ : ℝ) * (Real.exp (-2 * μ * (t - t₀)) * dotProduct (x t₀) (x t₀)) := by
    simp only [g]; rw [← mul_assoc, ← Real.exp_add]
    have hexp : -(2 * μ * t) + 2 * μ * t₀ = -2 * μ * (t - t₀) := by ring
    rw [hexp]; ring
  rw [h1, h2] at hmul; linarith
end LoveWeberAndCompliance
end Papers.arxiv_2607_18995
