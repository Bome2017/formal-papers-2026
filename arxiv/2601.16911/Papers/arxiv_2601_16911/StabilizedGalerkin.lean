module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Dmitri Kuzmin, "Cell-vertex
   WENO schemes with shock-capturing quadrature for high-order finite element discretizations of
   hyperbolic problems", arXiv:2601.16911, https://arxiv.org/abs/2601.16911. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2601_16911.Foundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stabilized Finite Element Formulation, Riemann Solvers, and Dissipative Properties

Formalization in Lean with standard Lean axioms of the semi-discrete Galerkin formulation,
Riemann solvers, and dissipative nonlinear stabilization framework of Vedral and Kuzmin
(`arXiv:2601.16911v1`):

1. **DG and CG finite element spaces & nodal expansion**: discontinuous and continuous broken
   polynomial spaces `dgPolySpace` ($V_{h,p}^d$), `cgPolySpace` ($V_{h,p}^c$), `dgTensorSpace`,
   and `cgTensorSpace` for $\mathbb{P}_p$ and $\mathbb{Q}_p$, inclusions
   `cgPolySpace_le_dgPolySpace` and `cgTensorSpace_le_dgTensorSpace`, and nodal basis expansions
   `nodalBasisExpansion` with linearity, Kronecker-delta interpolation, and subspace closure.
2. **Semi-discrete Galerkin formulation & Riemann solvers**: broken $L^2$ inner product
   `galerkinInnerProd`, convective operator `galerkinConvectiveOp`, global stabilization
   `stabilizedGlobalStab`, semi-discrete residual `stabilizedSemiDiscreteRes`, CG inter-element
   flux cancellation `cg_interface_flux_cancellation`, and scalar local Lax–Friedrichs
   (`llfNumericalFlux`) and system Harten–Lax–van Leer (`hllNumericalFlux`) Riemann solvers with
   exact diagonal consistency and interface conservativity.
3. **Global dissipative stabilization properties, system extension & erratum witness**: discrete
   global mass conservation (`stabilizedGlobalStab_const_right`), DG projection specialization,
   global symmetry and positive semi-definiteness of the consistent-mass $L^2$-orthogonal
   projection high-order operator (`highOrderStab_sum_eq_proj_fluctuation`,
   `highOrderStab_sum_comm`, `highOrderStab_sum_self_nonneg`), hyperbolic-system stabilization
   using the density smoothness indicator (`systemBlendedStabElem`) with componentwise
   conservation, and the concrete affine witness `blendedStabElem_one_ne_lowOrderStabElem_witness`
   showing that $\gamma_e = 1$ recovers the high-order operator ($0$ on affine states) rather
   than the low-order artificial diffusion operator ($\nu_e > 0$).

## Main declarations

* Finite element spaces & nodal expansion: `Papers.arxiv_2601_16911.dgPolySpace`,
  `Papers.arxiv_2601_16911.cgPolySpace`, `Papers.arxiv_2601_16911.dgTensorSpace`,
  `Papers.arxiv_2601_16911.cgTensorSpace`, `Papers.arxiv_2601_16911.cgPolySpace_le_dgPolySpace`,
  `Papers.arxiv_2601_16911.cgTensorSpace_le_dgTensorSpace`,
  `Papers.arxiv_2601_16911.nodalBasisExpansion`.
* Semi-discrete Galerkin & Riemann solvers: `Papers.arxiv_2601_16911.galerkinInnerProd`,
  `Papers.arxiv_2601_16911.galerkinConvectiveOp`,
  `Papers.arxiv_2601_16911.stabilizedGlobalStab`,
  `Papers.arxiv_2601_16911.stabilizedSemiDiscreteRes`,
  `Papers.arxiv_2601_16911.cg_interface_flux_cancellation`,
  `Papers.arxiv_2601_16911.llfNumericalFlux`, `Papers.arxiv_2601_16911.hllNumericalFlux`.
* Global stabilization properties, systems & erratum:
  `Papers.arxiv_2601_16911.stabilizedGlobalStab_const_right`,
  `Papers.arxiv_2601_16911.blendedStabElem_dg_eq`,
  `Papers.arxiv_2601_16911.highOrderStab_sum_eq_proj_fluctuation`,
  `Papers.arxiv_2601_16911.highOrderStab_sum_comm`,
  `Papers.arxiv_2601_16911.highOrderStab_sum_self_nonneg`,
  `Papers.arxiv_2601_16911.systemBlendedStabElem`,
  `Papers.arxiv_2601_16911.systemBlendedStabElem_single_right`,
  `Papers.arxiv_2601_16911.blendedStabElem_one_ne_lowOrderStabElem_witness`.

## Source correspondence

* `cell_vertex_weno_arxiv.tex`:
  $V_{h,p}^d(\mathcal{T}_h), V_{h,p}^c(\mathcal{T}_h)$, Eq. (2), Eqs. (3)–(15),
  `\label{eq:stab}`–`\label{eq:sdstab}` (lines 118–223).
* `cell_vertex_weno_arxiv.tex` (Section 5.1, line 716): density-based
  smoothness sensor $\gamma_e$ applied uniformly across system components.
* `cell_vertex_weno_arxiv.tex` (Section 5.2, line 607 vs Section 2.2,
  line 195): `blendedStabElem_one_ne_lowOrderStabElem_witness` supports
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_16911

open MeasureTheory

/-! ### 1. DG and CG Finite Element Spaces and Nodal Basis Expansion -/

section FiniteElementSpaces

variable {d E_h : ℕ}

/-- Discontinuous Galerkin broken total-degree polynomial space
$V_{h,p}^d(\mathcal{T}_h) = \{v_h \in L^2(\Omega) : v_h|_{K_e} \in \mathbb{P}_p(K_e)\ \forall e\}$.
-/
noncomputable def dgPolySpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d)) (p : ℕ) :
    Submodule ℝ (ESpace d → ℝ) where
  carrier := {v | MemLp v 2 (volume.restrict Ω) ∧
    ∀ e : Fin E_h, ∃ q ∈ Module.polyFunSubmodule (ESpace d) p, Set.EqOn v q (K e)}
  zero_mem' := ⟨MemLp.zero, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} hu hv ↦ ⟨hu.1.add hv.1, fun e ↦ by
    obtain ⟨qu, hqu, hequ⟩ := hu.2 e
    obtain ⟨qv, hqv, heqv⟩ := hv.2 e
    exact ⟨qu + qv, Submodule.add_mem _ hqu hqv, fun x hx ↦ by
      simp [Pi.add_apply, hequ hx, heqv hx]⟩⟩
  smul_mem' := fun c {_} hv ↦ ⟨hv.1.const_smul c, fun e ↦ by
    obtain ⟨qv, hqv, heqv⟩ := hv.2 e
    exact ⟨c • qv, Submodule.smul_mem _ c hqv, fun x hx ↦ by
      simp [Pi.smul_apply, smul_eq_mul, heqv hx]⟩⟩

/-- Continuous Galerkin broken total-degree polynomial space
$V_{h,p}^c(\mathcal{T}_h) = V_{h,p}^d(\mathcal{T}_h) \cap C^0(\bar{\Omega})$. -/
noncomputable def cgPolySpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d)) (p : ℕ) :
    Submodule ℝ (ESpace d → ℝ) where
  carrier := {v | v ∈ dgPolySpace Ω K p ∧ ContinuousOn v (closure Ω)}
  zero_mem' := ⟨Submodule.zero_mem _, continuousOn_const⟩
  add_mem' := fun {_ _} hu hv ↦ ⟨Submodule.add_mem _ hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' := fun c {_} hv ↦ ⟨Submodule.smul_mem _ c hv.1, hv.2.const_smul c⟩

/-- Discontinuous Galerkin broken tensor-product polynomial space
$V_{h,p}^d(\mathcal{T}_h) = \{v_h \in L^2(\Omega) : v_h|_{K_e} \in \mathbb{Q}_p(K_e)\ \forall e\}$.
-/
noncomputable def dgTensorSpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d)) (p : ℕ) :
    Submodule ℝ (ESpace d → ℝ) where
  carrier := {v | MemLp v 2 (volume.restrict Ω) ∧
    ∀ e : Fin E_h, ∃ q ∈ tensorPolyFunSubmodule d p, Set.EqOn v q (K e)}
  zero_mem' := ⟨MemLp.zero, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} hu hv ↦ ⟨hu.1.add hv.1, fun e ↦ by
    obtain ⟨qu, hqu, hequ⟩ := hu.2 e
    obtain ⟨qv, hqv, heqv⟩ := hv.2 e
    exact ⟨qu + qv, Submodule.add_mem _ hqu hqv, fun x hx ↦ by
      simp [Pi.add_apply, hequ hx, heqv hx]⟩⟩
  smul_mem' := fun c {_} hv ↦ ⟨hv.1.const_smul c, fun e ↦ by
    obtain ⟨qv, hqv, heqv⟩ := hv.2 e
    exact ⟨c • qv, Submodule.smul_mem _ c hqv, fun x hx ↦ by
      simp [Pi.smul_apply, smul_eq_mul, heqv hx]⟩⟩

/-- Continuous Galerkin broken tensor-product polynomial space
$V_{h,p}^c(\mathcal{T}_h) = V_{h,p}^d(\mathcal{T}_h) \cap C^0(\bar{\Omega})$ for $\mathbb{Q}_p$.
-/
noncomputable def cgTensorSpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d)) (p : ℕ) :
    Submodule ℝ (ESpace d → ℝ) where
  carrier := {v | v ∈ dgTensorSpace Ω K p ∧ ContinuousOn v (closure Ω)}
  zero_mem' := ⟨Submodule.zero_mem _, continuousOn_const⟩
  add_mem' := fun {_ _} hu hv ↦ ⟨Submodule.add_mem _ hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' := fun c {_} hv ↦ ⟨Submodule.smul_mem _ c hv.1, hv.2.const_smul c⟩

@[simp, grind =] theorem mem_dgPolySpace_iff (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) (v : ESpace d → ℝ) :
    v ∈ dgPolySpace Ω K p ↔ MemLp v 2 (volume.restrict Ω) ∧
      ∀ e : Fin E_h, ∃ q ∈ Module.polyFunSubmodule (ESpace d) p, Set.EqOn v q (K e) :=
  Iff.rfl

@[simp, grind =] theorem mem_cgPolySpace_iff (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) (v : ESpace d → ℝ) :
    v ∈ cgPolySpace Ω K p ↔ v ∈ dgPolySpace Ω K p ∧ ContinuousOn v (closure Ω) :=
  Iff.rfl

@[simp, grind =] theorem mem_dgTensorSpace_iff (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) (v : ESpace d → ℝ) :
    v ∈ dgTensorSpace Ω K p ↔ MemLp v 2 (volume.restrict Ω) ∧
      ∀ e : Fin E_h, ∃ q ∈ tensorPolyFunSubmodule d p, Set.EqOn v q (K e) :=
  Iff.rfl

@[simp, grind =] theorem mem_cgTensorSpace_iff (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) (v : ESpace d → ℝ) :
    v ∈ cgTensorSpace Ω K p ↔ v ∈ dgTensorSpace Ω K p ∧ ContinuousOn v (closure Ω) :=
  Iff.rfl

/-- Continuous Galerkin total-degree space is a subspace of the DG space:
$V_{h,p}^c(\mathcal{T}_h) \subseteq V_{h,p}^d(\mathcal{T}_h)$. -/
theorem cgPolySpace_le_dgPolySpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d)) (p : ℕ) :
    cgPolySpace Ω K p ≤ dgPolySpace Ω K p :=
  fun _ hv ↦ hv.1

/-- Continuous Galerkin tensor-product space is a subspace of the DG tensor-product space:
$V_{h,p}^c(\mathcal{T}_h) \subseteq V_{h,p}^d(\mathcal{T}_h)$ for $\mathbb{Q}_p$. -/
theorem cgTensorSpace_le_dgTensorSpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) : cgTensorSpace Ω K p ≤ dgTensorSpace Ω K p :=
  fun _ hv ↦ hv.1

/-- Broken $\mathbb{P}_p$ spaces embed into broken $\mathbb{Q}_p$ spaces. -/
theorem dgPolySpace_le_dgTensorSpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) : dgPolySpace Ω K p ≤ dgTensorSpace Ω K p := fun _ hv ↦
  ⟨hv.1, fun e ↦ let ⟨q, hq, heq⟩ := hv.2 e
    ⟨q, polyFunSubmodule_le_tensorPolyFunSubmodule d p hq, heq⟩⟩

/-- Continuous $\mathbb{P}_p$ spaces embed into continuous $\mathbb{Q}_p$ spaces. -/
theorem cgPolySpace_le_cgTensorSpace (Ω : Set (ESpace d)) (K : Fin E_h → Set (ESpace d))
    (p : ℕ) : cgPolySpace Ω K p ≤ cgTensorSpace Ω K p := fun _ hv ↦
  ⟨dgPolySpace_le_dgTensorSpace Ω K p hv.1, hv.2⟩

/-- Nodal finite element expansion
$u_h(\mathbf{x}, t) = \sum_{j=1}^{N_h} u_j(t) \varphi_j(\mathbf{x})$. -/
def nodalBasisExpansion {N_h : ℕ} (u : Fin N_h → ℝ → ℝ) (φ : Fin N_h → ESpace d → ℝ)
    (x : ESpace d) (t : ℝ) : ℝ :=
  ∑ j : Fin N_h, u j t * φ j x

theorem nodalBasisExpansion_def {N_h : ℕ} (u : Fin N_h → ℝ → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) :
    nodalBasisExpansion u φ = fun x t ↦ ∑ j : Fin N_h, u j t * φ j x := rfl

@[simp, grind =] theorem nodalBasisExpansion_apply {N_h : ℕ} (u : Fin N_h → ℝ → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) (x : ESpace d) (t : ℝ) :
    nodalBasisExpansion u φ x t = ∑ j : Fin N_h, u j t * φ j x := rfl

theorem nodalBasisExpansion_eq_sum_smul {N_h : ℕ} (u : Fin N_h → ℝ → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) (t : ℝ) :
    (fun x ↦ nodalBasisExpansion u φ x t) = ∑ j : Fin N_h, u j t • φ j := by
  ext x; simp [nodalBasisExpansion_apply, Finset.sum_apply, smul_eq_mul]

theorem nodalBasisExpansion_add_coeff {N_h : ℕ} (u v : Fin N_h → ℝ → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) (x : ESpace d) (t : ℝ) :
    nodalBasisExpansion (u + v) φ x t =
      nodalBasisExpansion u φ x t + nodalBasisExpansion v φ x t := by
  simp [nodalBasisExpansion_apply, add_mul, Finset.sum_add_distrib]

theorem nodalBasisExpansion_smul_coeff {N_h : ℕ} (c : ℝ) (u : Fin N_h → ℝ → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) (x : ESpace d) (t : ℝ) :
    nodalBasisExpansion (c • u) φ x t = c * nodalBasisExpansion u φ x t := by
  simp [nodalBasisExpansion_apply, mul_assoc, Finset.mul_sum]

/-- Kronecker-delta nodal interpolation property: if $\varphi_j(\mathbf{x}_i) = \delta_{ij}$, then
$u_h(\mathbf{x}_i, t) = u_i(t)$. -/
theorem nodalBasisExpansion_node {N_h : ℕ} (u : Fin N_h → ℝ → ℝ) (φ : Fin N_h → ESpace d → ℝ)
    (x_node : Fin N_h → ESpace d)
    (hcard : ∀ i j : Fin N_h, φ j (x_node i) = if j = i then 1 else 0)
    (i : Fin N_h) (t : ℝ) : nodalBasisExpansion u φ (x_node i) t = u i t := by
  simp [nodalBasisExpansion_apply, hcard]

theorem nodalBasisExpansion_mem_dgPolySpace {N_h : ℕ} (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (p : ℕ) (u : Fin N_h → ℝ → ℝ) {φ : Fin N_h → ESpace d → ℝ}
    (hφ : ∀ j : Fin N_h, φ j ∈ dgPolySpace Ω K p) (t : ℝ) :
    (fun x ↦ nodalBasisExpansion u φ x t) ∈ dgPolySpace Ω K p := by
  rw [nodalBasisExpansion_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j t) (hφ j)

theorem nodalBasisExpansion_mem_cgPolySpace {N_h : ℕ} (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (p : ℕ) (u : Fin N_h → ℝ → ℝ) {φ : Fin N_h → ESpace d → ℝ}
    (hφ : ∀ j : Fin N_h, φ j ∈ cgPolySpace Ω K p) (t : ℝ) :
    (fun x ↦ nodalBasisExpansion u φ x t) ∈ cgPolySpace Ω K p := by
  rw [nodalBasisExpansion_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j t) (hφ j)

theorem nodalBasisExpansion_mem_dgTensorSpace {N_h : ℕ} (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (p : ℕ) (u : Fin N_h → ℝ → ℝ) {φ : Fin N_h → ESpace d → ℝ}
    (hφ : ∀ j : Fin N_h, φ j ∈ dgTensorSpace Ω K p) (t : ℝ) :
    (fun x ↦ nodalBasisExpansion u φ x t) ∈ dgTensorSpace Ω K p := by
  rw [nodalBasisExpansion_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j t) (hφ j)

theorem nodalBasisExpansion_mem_cgTensorSpace {N_h : ℕ} (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (p : ℕ) (u : Fin N_h → ℝ → ℝ) {φ : Fin N_h → ESpace d → ℝ}
    (hφ : ∀ j : Fin N_h, φ j ∈ cgTensorSpace Ω K p) (t : ℝ) :
    (fun x ↦ nodalBasisExpansion u φ x t) ∈ cgTensorSpace Ω K p := by
  rw [nodalBasisExpansion_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j t) (hφ j)

end FiniteElementSpaces

/-! ### 2. Semi-Discrete Galerkin Formulation, CG Flux Cancellation, and Riemann Solvers -/

section SemiDiscreteGalerkin

variable {d E_h : ℕ}

/-- Broken elementwise $L^2$ inner product
$(u_h, v_h) = \sum_{e=1}^{E_h} \int_{K_e} v_h u_h \, \mathrm{d}\mathbf{x}$. -/
noncomputable def galerkinInnerProd (K : Fin E_h → Set (ESpace d))
    (u_h v_h : ESpace d → ℝ) : ℝ :=
  ∑ e : Fin E_h, ∫ x in K e, v_h x * u_h x

theorem galerkinInnerProd_def (K : Fin E_h → Set (ESpace d)) (u_h v_h : ESpace d → ℝ) :
    galerkinInnerProd K u_h v_h = ∑ e : Fin E_h, ∫ x in K e, v_h x * u_h x := rfl

theorem galerkinInnerProd_comm (K : Fin E_h → Set (ESpace d)) (u_h v_h : ESpace d → ℝ) :
    galerkinInnerProd K u_h v_h = galerkinInnerProd K v_h u_h := by
  simp only [galerkinInnerProd_def, mul_comm]

theorem galerkinInnerProd_self_nonneg (K : Fin E_h → Set (ESpace d)) (u_h : ESpace d → ℝ) :
    0 ≤ galerkinInnerProd K u_h u_h :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ mul_self_nonneg _

theorem galerkinInnerProd_add_left (K : Fin E_h → Set (ESpace d)) {u₁ u₂ v : ESpace d → ℝ}
    (hu₁ : ∀ e : Fin E_h, IntegrableOn (fun x ↦ v x * u₁ x) (K e) volume)
    (hu₂ : ∀ e : Fin E_h, IntegrableOn (fun x ↦ v x * u₂ x) (K e) volume) :
    galerkinInnerProd K (u₁ + u₂) v =
      galerkinInnerProd K u₁ v + galerkinInnerProd K u₂ v := by
  simp only [galerkinInnerProd_def, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ integral_add (hu₁ e) (hu₂ e)

theorem galerkinInnerProd_add_right (K : Fin E_h → Set (ESpace d)) {u v₁ v₂ : ESpace d → ℝ}
    (hv₁ : ∀ e : Fin E_h, IntegrableOn (fun x ↦ u x * v₁ x) (K e) volume)
    (hv₂ : ∀ e : Fin E_h, IntegrableOn (fun x ↦ u x * v₂ x) (K e) volume) :
    galerkinInnerProd K u (v₁ + v₂) =
      galerkinInnerProd K u v₁ + galerkinInnerProd K u v₂ := by
  rw [galerkinInnerProd_comm K u (v₁ + v₂), galerkinInnerProd_add_left K hv₁ hv₂,
    galerkinInnerProd_comm K v₁ u, galerkinInnerProd_comm K v₂ u]

theorem galerkinInnerProd_smul_left (K : Fin E_h → Set (ESpace d)) (c : ℝ)
    (u v : ESpace d → ℝ) :
    galerkinInnerProd K (c • u) v = c * galerkinInnerProd K u v := by
  simp only [galerkinInnerProd_def, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    integral_const_mul, Finset.mul_sum]

theorem galerkinInnerProd_smul_right (K : Fin E_h → Set (ESpace d)) (c : ℝ)
    (u v : ESpace d → ℝ) :
    galerkinInnerProd K u (c • v) = c * galerkinInnerProd K u v := by
  rw [galerkinInnerProd_comm, galerkinInnerProd_smul_left, galerkinInnerProd_comm]

/-- Semi-discrete Galerkin convective operator
$a(u_h, v_h) = -\sum_{e=1}^{E_h} \int_{K_e} \nabla v_h \cdot \mathbf{f}(u_h)\,\mathrm{d}\mathbf{x}
+ \sum_{e=1}^{E_h} \int_{\partial K_e} v_h \mathbf{f}(u_h) \cdot \mathbf{n}\,\mathrm{d}s$. -/
noncomputable def galerkinConvectiveOp (K : Fin E_h → Set (ESpace d))
    (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d)) (u_h v_h : ESpace d → ℝ) : ℝ :=
  -(∑ e : Fin E_h, ∫ x in K e, inner ℝ (euclidGrad v_h x) (f (u_h x))) +
    ∑ e : Fin E_h, ∫ x in frontier (K e), v_h x * inner ℝ (f (u_h x)) (n e x) ∂μ_bdry

theorem galerkinConvectiveOp_def (K : Fin E_h → Set (ESpace d))
    (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d)) (u_h v_h : ESpace d → ℝ) :
    galerkinConvectiveOp K f n μ_bdry u_h v_h =
      -(∑ e : Fin E_h, ∫ x in K e, inner ℝ (euclidGrad v_h x) (f (u_h x))) +
        ∑ e : Fin E_h, ∫ x in frontier (K e), v_h x * inner ℝ (f (u_h x)) (n e x) ∂μ_bdry := rfl

/-- **CG interface flux cancellation**: on a conforming mesh whose element boundary integrals
decompose into interior faces $F_\alpha$ shared by elements $e^+(\alpha), e^-(\alpha)$ with
opposite outward unit normals $\mathbf{n}_{e^+(\alpha)} = -\mathbf{n}_{e^-(\alpha)}$ and
exterior faces whose net boundary flux vanishes (as under periodic or homogeneous boundary
conditions), continuous functions $u_h, v_h$ have matching traces across interior faces so the
boundary sum in `galerkinConvectiveOp` vanishes identically. -/
theorem cg_interface_flux_cancellation {N_int N_ext : ℕ}
    (K : Fin E_h → Set (ESpace d)) (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d))
    (ePlus eMinus : Fin N_int → Fin E_h) (FInt : Fin N_int → Set (ESpace d))
    (hFInt : ∀ α : Fin N_int, MeasurableSet (FInt α))
    (eExt : Fin N_ext → Fin E_h) (FExt : Fin N_ext → Set (ESpace d))
    (hdecomp : ∀ u_h v_h : ESpace d → ℝ,
      (∑ e : Fin E_h, ∫ x in frontier (K e), v_h x * inner ℝ (f (u_h x)) (n e x) ∂μ_bdry) =
        (∑ α : Fin N_int,
          ((∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (ePlus α) x) ∂μ_bdry) +
           (∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (eMinus α) x) ∂μ_bdry))) +
        ∑ β : Fin N_ext, ∫ x in FExt β, v_h x * inner ℝ (f (u_h x)) (n (eExt β) x) ∂μ_bdry)
    (hnormal : ∀ (α : Fin N_int), ∀ x ∈ FInt α, n (ePlus α) x = -n (eMinus α) x)
    (u_h v_h : ESpace d → ℝ)
    (hext : (∑ β : Fin N_ext,
      ∫ x in FExt β, v_h x * inner ℝ (f (u_h x)) (n (eExt β) x) ∂μ_bdry) = 0) :
    galerkinConvectiveOp K f n μ_bdry u_h v_h =
      -(∑ e : Fin E_h, ∫ x in K e, inner ℝ (euclidGrad v_h x) (f (u_h x))) := by
  rw [galerkinConvectiveOp_def, hdecomp u_h v_h, hext, add_zero]
  have hint0 : (∑ α : Fin N_int,
      ((∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (ePlus α) x) ∂μ_bdry) +
       (∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (eMinus α) x) ∂μ_bdry))) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hneg : (∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (ePlus α) x) ∂μ_bdry) =
        -(∫ x in FInt α, v_h x * inner ℝ (f (u_h x)) (n (eMinus α) x) ∂μ_bdry) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (hFInt α) fun x hx ↦ ?_
      simp [hnormal α x hx]
    rw [hneg, neg_add_cancel]
  rw [hint0, add_zero]

/-- Global dissipative stabilization operator
$s_h(u_h, v_h) = \sum_{e=1}^{E_h} s_h^e(u_h, v_h)$. -/
noncomputable def stabilizedGlobalStab (K : Fin E_h → Set (ESpace d))
    (ν γ : Fin E_h → ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h v_h : ESpace d → ℝ) : ℝ :=
  ∑ e : Fin E_h, blendedStabElem (K e) (ν e) (γ e) P_h u_h v_h

theorem stabilizedGlobalStab_def (K : Fin E_h → Set (ESpace d))
    (ν γ : Fin E_h → ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h v_h : ESpace d → ℝ) :
    stabilizedGlobalStab K ν γ P_h u_h v_h =
      ∑ e : Fin E_h, blendedStabElem (K e) (ν e) (γ e) P_h u_h v_h := rfl

/-- Semi-discrete stabilized Galerkin residual
$R_h(u_h, v_h; t) = \frac{\mathrm{d}}{\mathrm{d}t}(u_h, v_h) + a(u_h, v_h) + s_h(u_h, v_h)$. -/
noncomputable def stabilizedSemiDiscreteRes (K : Fin E_h → Set (ESpace d))
    (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d)) (ν γ : ℝ → Fin E_h → ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ℝ → ESpace d → ℝ) (v_h : ESpace d → ℝ) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ galerkinInnerProd K (u_h τ) v_h) t +
    galerkinConvectiveOp K f n μ_bdry (u_h t) v_h +
    stabilizedGlobalStab K (ν t) (γ t) P_h (u_h t) v_h

theorem stabilizedSemiDiscreteRes_def (K : Fin E_h → Set (ESpace d))
    (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d)) (ν γ : ℝ → Fin E_h → ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ℝ → ESpace d → ℝ) (v_h : ESpace d → ℝ) (t : ℝ) :
    stabilizedSemiDiscreteRes K f n μ_bdry ν γ P_h u_h v_h t =
      deriv (fun τ ↦ galerkinInnerProd K (u_h τ) v_h) t +
        galerkinConvectiveOp K f n μ_bdry (u_h t) v_h +
        stabilizedGlobalStab K (ν t) (γ t) P_h (u_h t) v_h := rfl

/-- Scalar local Lax–Friedrichs (Rusanov) numerical flux along unit normal $\mathbf{n}$:
$\hat{f}_{\mathrm{LLF}}(u^-, u^+, \mathbf{n}) =
\frac{1}{2}(\mathbf{f}(u^-) \cdot \mathbf{n} + \mathbf{f}(u^+) \cdot \mathbf{n} -
\lambda (u^+ - u^-))$. -/
noncomputable def llfNumericalFlux (f : ℝ → ESpace d) (lam uMinus uPlus : ℝ)
    (n : ESpace d) : ℝ :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (fun u ↦ inner ℝ (f u) n) lam uMinus uPlus

theorem llfNumericalFlux_def (f : ℝ → ESpace d) (lam uMinus uPlus : ℝ) (n : ESpace d) :
    llfNumericalFlux f lam uMinus uPlus n =
      (1 / 2 : ℝ) * (inner ℝ (f uMinus) n + inner ℝ (f uPlus) n - lam * (uPlus - uMinus)) := rfl

/-- Exact diagonal consistency of the local Lax–Friedrichs numerical flux:
$\hat{f}_{\mathrm{LLF}}(u, u, \mathbf{n}) = \mathbf{f}(u) \cdot \mathbf{n}$. -/
@[simp, grind =] theorem llfNumericalFlux_self (f : ℝ → ESpace d) (lam u : ℝ) (n : ESpace d) :
    llfNumericalFlux f lam u u n = inner ℝ (f u) n := by
  simp [llfNumericalFlux]

/-- Exact interface conservativity of the local Lax–Friedrichs numerical flux:
$\hat{f}_{\mathrm{LLF}}(u^-, u^+, \mathbf{n}) + \hat{f}_{\mathrm{LLF}}(u^+, u^-, -\mathbf{n}) = 0$.
-/
theorem llfNumericalFlux_conservative (f : ℝ → ESpace d) (lam uMinus uPlus : ℝ)
    (n : ESpace d) :
    llfNumericalFlux f lam uMinus uPlus n + llfNumericalFlux f lam uPlus uMinus (-n) = 0 := by
  simp only [llfNumericalFlux_def, inner_neg_right]
  ring

/-- System Harten–Lax–van Leer (HLL) numerical flux along normal $\mathbf{n}$ with bounding wave
speeds $s_L, s_R$ and normal physical flux $\mathbf{F}(U)\mathbf{n}$. -/
noncomputable def hllNumericalFlux {m : ℕ} (F : (Fin m → ℝ) → ESpace d → (Fin m → ℝ))
    (sL sR : ℝ) (uMinus uPlus : Fin m → ℝ) (n : ESpace d) : Fin m → ℝ :=
  NumericalAnalysis.FiniteVolume.hllFlux sL sR uMinus uPlus (F uMinus n) (F uPlus n)

theorem hllNumericalFlux_def {m : ℕ} (F : (Fin m → ℝ) → ESpace d → (Fin m → ℝ))
    (sL sR : ℝ) (uMinus uPlus : Fin m → ℝ) (n : ESpace d) :
    hllNumericalFlux F sL sR uMinus uPlus n =
      NumericalAnalysis.FiniteVolume.hllFlux sL sR uMinus uPlus (F uMinus n) (F uPlus n) := rfl

/-- Exact diagonal consistency of the HLL numerical flux for $s_L < s_R$:
$\hat{\mathbf{F}}_{\mathrm{HLL}}(s_L, s_R, U, U, \mathbf{n}) = \mathbf{F}(U)\mathbf{n}$. -/
theorem hllNumericalFlux_self {m : ℕ} (F : (Fin m → ℝ) → ESpace d → (Fin m → ℝ))
    {sL sR : ℝ} (hs : sL < sR) (u : Fin m → ℝ) (n : ESpace d) :
    hllNumericalFlux F sL sR u u n = F u n :=
  NumericalAnalysis.FiniteVolume.hllFlux_self hs u (F u n)

/-- Exact interface conservativity of the HLL numerical flux for $s_L < s_R$ when
$\mathbf{F}(U)(-\mathbf{n}) = -\mathbf{F}(U)\mathbf{n}$:
$\hat{\mathbf{F}}_{\mathrm{HLL}}(s_L, s_R, U^-, U^+, \mathbf{n}) +
\hat{\mathbf{F}}_{\mathrm{HLL}}(-s_R, -s_L, U^+, U^-, -\mathbf{n}) = 0$. -/
theorem hllNumericalFlux_conservative {m : ℕ} (F : (Fin m → ℝ) → ESpace d → (Fin m → ℝ))
    (n : ESpace d) (hF_neg : ∀ u : Fin m → ℝ, F u (-n) = -F u n)
    {sL sR : ℝ} (hs : sL < sR) (uMinus uPlus : Fin m → ℝ) :
    hllNumericalFlux F sL sR uMinus uPlus n +
      hllNumericalFlux F (-sR) (-sL) uPlus uMinus (-n) = 0 := by
  simp only [hllNumericalFlux_def, hF_neg]
  rw [NumericalAnalysis.FiniteVolume.hllFlux_reverse hs, add_neg_cancel]

end SemiDiscreteGalerkin

/-! ### 3. Global Dissipative Stabilization Properties, Systems, and Erratum Witness -/

section GlobalStabilization

variable {d E_h : ℕ}

/-- **Discrete global mass conservation**: testing the global stabilization operator against any
constant function yields $s_h(u_h, c) = 0$. -/
theorem stabilizedGlobalStab_const_right (K : Fin E_h → Set (ESpace d))
    (ν γ : Fin E_h → ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ) (c : ℝ) :
    stabilizedGlobalStab K ν γ P_h u_h (fun _ ↦ c) = 0 :=
  Finset.sum_eq_zero fun e _ ↦ blendedStabElem_const_right (K e) (ν e) (γ e) P_h u_h c

/-- Testing `stabilizedGlobalStab` against the constant function $1$ yields $s_h(u_h, 1) = 0$. -/
@[simp, grind =] theorem stabilizedGlobalStab_one_right (K : Fin E_h → Set (ESpace d))
    (ν γ : Fin E_h → ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ) :
    stabilizedGlobalStab K ν γ P_h u_h (fun _ ↦ 1) = 0 :=
  stabilizedGlobalStab_const_right K ν γ P_h u_h 1

/-- When the convective boundary flux vanishes at test function $v_h = 1$ and the semi-discrete
residual vanishes at $v_h = 1$, total discrete mass is conserved:
$\frac{\mathrm{d}}{\mathrm{d}t}(u_h, 1) = 0$. -/
theorem stabilized_global_mass_conservation (K : Fin E_h → Set (ESpace d))
    (f : ℝ → ESpace d) (n : Fin E_h → ESpace d → ESpace d)
    (μ_bdry : Measure (ESpace d)) (ν γ : ℝ → Fin E_h → ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ℝ → ESpace d → ℝ) (t : ℝ)
    (hres : stabilizedSemiDiscreteRes K f n μ_bdry ν γ P_h u_h (fun _ ↦ 1) t = 0)
    (hbdry : (∑ e : Fin E_h,
      ∫ x in frontier (K e), inner ℝ (f (u_h t x)) (n e x) ∂μ_bdry) = 0) :
    deriv (fun τ ↦ galerkinInnerProd K (u_h τ) (fun _ ↦ 1)) t = 0 := by
  rw [stabilizedSemiDiscreteRes_def, stabilizedGlobalStab_one_right, galerkinConvectiveOp_def,
    euclidGrad_const] at hres
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, Finset.sum_const_zero, neg_zero,
    one_mul, hbdry, add_zero] at hres
  exact hres

/-- **DG specialization**: when $P_h \nabla u_h = \nabla u_h$ on $K_e$, the high-order operator
vanishes and $s_h^e(u_h, v_h) = (1 - \gamma_e) s_h^{e,L}(u_h, v_h)$. -/
theorem blendedStabElem_dg_eq {K_e : Set (ESpace d)} (hK : MeasurableSet K_e)
    (ν_e γ_e : ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    {u_h : ESpace d → ℝ} (hproj : ∀ x ∈ K_e, P_h (euclidGrad u_h) x = euclidGrad u_h x)
    (v_h : ESpace d → ℝ) :
    blendedStabElem K_e ν_e γ_e P_h u_h v_h =
      (1 - γ_e) * lowOrderStabElem K_e ν_e u_h v_h := by
  rw [blendedStabElem_def, highOrderStabElem_eq_zero_of_proj_eq hK ν_e P_h hproj v_h,
    mul_zero, zero_add]

/-- Nonnegativity of the diagonal DG blended stabilization $0 \le s_h^e(u_h, u_h)$ for
$\gamma_e \in [0, 1]$ and $0 \le \nu_e$ when $P_h \nabla u_h = \nabla u_h$ on $K_e$. -/
theorem blendedStabElem_dg_self_nonneg {K_e : Set (ESpace d)} (hK : MeasurableSet K_e)
    {ν_e γ_e : ℝ} (hν : 0 ≤ ν_e) (hγ : γ_e ∈ Set.Icc 0 1)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    {u_h : ESpace d → ℝ} (hproj : ∀ x ∈ K_e, P_h (euclidGrad u_h) x = euclidGrad u_h x) :
    0 ≤ blendedStabElem K_e ν_e γ_e P_h u_h u_h := by
  rw [blendedStabElem_dg_eq hK ν_e γ_e P_h hproj u_h]
  exact mul_nonneg (sub_nonneg.mpr hγ.2) (lowOrderStabElem_self_nonneg K_e hν u_h)

/-- **Consistent-mass $L^2$-orthogonal projection fluctuation identity**: when $\nu_e = \nu$ across
a measurable partition $\Omega = \bigsqcup_{e=1}^{E_h} K_e$ and $P_h$ is self-adjoint and
idempotent on $L^2(\Omega; \mathbb{R}^d)$,
$\sum_{e=1}^{E_h} s_h^{e,H}(u_h, v_h) =
\nu \int_\Omega (\nabla v_h - P_h \nabla v_h) \cdot (\nabla u_h - P_h \nabla u_h)
\,\mathrm{d}\mathbf{x}$. -/
theorem highOrderStab_sum_eq_proj_fluctuation (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (hK_meas : ∀ e : Fin E_h, MeasurableSet (K e))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hΩ : (⋃ e : Fin E_h, K e) = Ω)
    (ν : ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h v_h : ESpace d → ℝ)
    (hint_gg : IntegrableOn (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x)) Ω volume)
    (hint_gp : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hint_pg : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) Ω volume)
    (hint_pp : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hP_symm : (∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) =
      ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x))
    (hP_idem : (∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)) =
      ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x)) :
    (∑ e : Fin E_h, highOrderStabElem (K e) ν P_h u_h v_h) =
      ν * ∫ x in Ω,
        inner ℝ (euclidGrad v_h x - P_h (euclidGrad v_h) x)
          (euclidGrad u_h x - P_h (euclidGrad u_h) x) := by
  have hint_top : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x))
      Ω volume := by
    have hfun : (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x)) =
        fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x) -
          inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x) := by
      ext x; exact inner_sub_right _ _ _
    rw [hfun]; exact hint_gg.sub hint_gp
  have hsum_Ω : (∑ e : Fin E_h, highOrderStabElem (K e) ν P_h u_h v_h) =
      ν * ∫ x in Ω,
        inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x) := by
    simp only [highOrderStabElem_def, ← Finset.mul_sum]
    have htop' : IntegrableOn
        (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x))
        (⋃ e : Fin E_h, K e) volume := hΩ ▸ hint_top
    rw [← integral_iUnion_fintype hK_meas hK_disj
      (fun e ↦ htop'.mono_set (Set.subset_iUnion K e)), hΩ]
  have h1 : (∫ x in Ω, inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x)) =
      (∫ x in Ω, inner ℝ (euclidGrad v_h x) (euclidGrad u_h x)) -
        ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x) := by
    have hfun : (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x - P_h (euclidGrad u_h) x)) =
        fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x) -
          inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x) := by
      ext x; exact inner_sub_right _ _ _
    rw [hfun]; exact integral_sub hint_gg hint_gp
  have h2 : (∫ x in Ω, inner ℝ (euclidGrad v_h x - P_h (euclidGrad v_h) x)
        (euclidGrad u_h x - P_h (euclidGrad u_h) x)) =
      ((∫ x in Ω, inner ℝ (euclidGrad v_h x) (euclidGrad u_h x)) -
        ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x)) -
      ((∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) -
        ∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)) := by
    let f1 : ESpace d → ℝ := fun x ↦
      inner ℝ (euclidGrad v_h x) (euclidGrad u_h x) -
        inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x)
    let f2 : ESpace d → ℝ := fun x ↦
      inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x) -
        inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)
    have hfun : (fun x ↦ inner ℝ (euclidGrad v_h x - P_h (euclidGrad v_h) x)
          (euclidGrad u_h x - P_h (euclidGrad u_h) x)) = fun x ↦ f1 x - f2 x := by
      ext x; dsimp only [f1, f2]; rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hf1 : (∫ x in Ω, f1 x) =
        (∫ x in Ω, inner ℝ (euclidGrad v_h x) (euclidGrad u_h x)) -
          ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x) :=
      integral_sub hint_gg hint_gp
    have hf2 : (∫ x in Ω, f2 x) =
        (∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) -
          ∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x) :=
      integral_sub hint_pg hint_pp
    have hf12 : (∫ x in Ω, f1 x - f2 x) = (∫ x in Ω, f1 x) - ∫ x in Ω, f2 x :=
      integral_sub (hint_gg.sub hint_gp) (hint_pg.sub hint_pp)
    rw [hfun, hf12, hf1, hf2]
  rw [hsum_Ω, h1, h2, hP_symm, hP_idem, sub_self, sub_zero]

/-- **Global symmetry of the consistent-mass $L^2$-projection high-order operator**:
$\sum_{e=1}^{E_h} s_h^{e,H}(u_h, v_h) = \sum_{e=1}^{E_h} s_h^{e,H}(v_h, u_h)$. -/
theorem highOrderStab_sum_comm (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (hK_meas : ∀ e : Fin E_h, MeasurableSet (K e))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hΩ : (⋃ e : Fin E_h, K e) = Ω)
    (ν : ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h v_h : ESpace d → ℝ)
    (hint_gg : IntegrableOn (fun x ↦ inner ℝ (euclidGrad v_h x) (euclidGrad u_h x)) Ω volume)
    (hint_gp : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hint_pg : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) Ω volume)
    (hint_pp : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hP_symm : (∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (euclidGrad u_h x)) =
      ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x))
    (hP_idem_u : (∫ x in Ω, inner ℝ (P_h (euclidGrad v_h) x) (P_h (euclidGrad u_h) x)) =
      ∫ x in Ω, inner ℝ (euclidGrad v_h x) (P_h (euclidGrad u_h) x))
    (hP_idem_v : (∫ x in Ω, inner ℝ (P_h (euclidGrad u_h) x) (P_h (euclidGrad v_h) x)) =
      ∫ x in Ω, inner ℝ (euclidGrad u_h x) (P_h (euclidGrad v_h) x)) :
    (∑ e : Fin E_h, highOrderStabElem (K e) ν P_h u_h v_h) =
      ∑ e : Fin E_h, highOrderStabElem (K e) ν P_h v_h u_h := by
  have hint_gg' : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad u_h x) (euclidGrad v_h x)) Ω volume := by
    simpa only [real_inner_comm] using hint_gg
  have hint_gp' : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad u_h x) (P_h (euclidGrad v_h) x)) Ω volume := by
    simpa only [real_inner_comm] using hint_pg
  have hint_pg' : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad u_h) x) (euclidGrad v_h x)) Ω volume := by
    simpa only [real_inner_comm] using hint_gp
  have hint_pp' : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad u_h) x) (P_h (euclidGrad v_h) x)) Ω volume := by
    simpa only [real_inner_comm] using hint_pp
  have hP_symm' : (∫ x in Ω, inner ℝ (P_h (euclidGrad u_h) x) (euclidGrad v_h x)) =
      ∫ x in Ω, inner ℝ (euclidGrad u_h x) (P_h (euclidGrad v_h) x) := by
    simpa only [real_inner_comm] using hP_symm.symm
  rw [highOrderStab_sum_eq_proj_fluctuation Ω K hK_meas hK_disj hΩ ν P_h u_h v_h
        hint_gg hint_gp hint_pg hint_pp hP_symm hP_idem_u,
      highOrderStab_sum_eq_proj_fluctuation Ω K hK_meas hK_disj hΩ ν P_h v_h u_h
        hint_gg' hint_gp' hint_pg' hint_pp' hP_symm' hP_idem_v]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- **Global positive semi-definiteness of the consistent-mass $L^2$-projection high-order
operator**: for $0 \le \nu$, $0 \le \sum_{e=1}^{E_h} s_h^{e,H}(u_h, u_h)$. -/
theorem highOrderStab_sum_self_nonneg (Ω : Set (ESpace d))
    (K : Fin E_h → Set (ESpace d)) (hK_meas : ∀ e : Fin E_h, MeasurableSet (K e))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hΩ : (⋃ e : Fin E_h, K e) = Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ)
    (hint_gg : IntegrableOn (fun x ↦ inner ℝ (euclidGrad u_h x) (euclidGrad u_h x)) Ω volume)
    (hint_gp : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hint_pg : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad u_h) x) (euclidGrad u_h x)) Ω volume)
    (hint_pp : IntegrableOn
      (fun x ↦ inner ℝ (P_h (euclidGrad u_h) x) (P_h (euclidGrad u_h) x)) Ω volume)
    (hP_symm : (∫ x in Ω, inner ℝ (P_h (euclidGrad u_h) x) (euclidGrad u_h x)) =
      ∫ x in Ω, inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x))
    (hP_idem : (∫ x in Ω, inner ℝ (P_h (euclidGrad u_h) x) (P_h (euclidGrad u_h) x)) =
      ∫ x in Ω, inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x)) :
    0 ≤ ∑ e : Fin E_h, highOrderStabElem (K e) ν P_h u_h u_h := by
  rw [highOrderStab_sum_eq_proj_fluctuation Ω K hK_meas hK_disj hΩ ν P_h u_h u_h
    hint_gg hint_gp hint_pg hint_pp hP_symm hP_idem]
  exact mul_nonneg hν (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- Density-based smoothness sensor $\gamma_e$ for an $(m + 1)$-component hyperbolic system,
computed from the first component $\varrho_h = U_0$. -/
noncomputable def systemDensitySensor {m : ℕ} (p : ℕ) (q h_e : ℝ)
    (K_e : Set (ESpace d)) (U U_star : ESpace d → (Fin (m + 1) → ℝ)) : ℝ :=
  smoothnessSensor p q h_e K_e (fun x ↦ U x 0) (fun x ↦ U_star x 0)

theorem systemDensitySensor_def {m : ℕ} (p : ℕ) (q h_e : ℝ)
    (K_e : Set (ESpace d)) (U U_star : ESpace d → (Fin (m + 1) → ℝ)) :
    systemDensitySensor p q h_e K_e U U_star =
      smoothnessSensor p q h_e K_e (fun x ↦ U x 0) (fun x ↦ U_star x 0) := rfl

theorem systemDensitySensor_mem_Icc {m : ℕ} (p : ℕ) {q : ℝ} (hq : 0 < q) (h_e : ℝ)
    (K_e : Set (ESpace d)) (U U_star : ESpace d → (Fin (m + 1) → ℝ)) :
    systemDensitySensor p q h_e K_e U U_star ∈ Set.Icc 0 1 :=
  smoothnessSensor_mem_Icc p hq h_e K_e _ _

/-- Elementwise blended stabilization operator for $(m + 1)$-component hyperbolic systems where the
scalar smoothness sensor $\gamma_e$ is evaluated on the first component (density $\varrho_h$) and
applied uniformly to all conserved variables. -/
noncomputable def systemBlendedStabElem {m : ℕ} (p : ℕ) (q h_e ν_e : ℝ)
    (K_e : Set (ESpace d)) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (U U_star V : ESpace d → (Fin (m + 1) → ℝ)) : ℝ :=
  let γ_e := systemDensitySensor p q h_e K_e U U_star
  ∑ k : Fin (m + 1), blendedStabElem K_e ν_e γ_e P_h (fun x ↦ U x k) (fun x ↦ V x k)

theorem systemBlendedStabElem_def {m : ℕ} (p : ℕ) (q h_e ν_e : ℝ)
    (K_e : Set (ESpace d)) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (U U_star V : ESpace d → (Fin (m + 1) → ℝ)) :
    systemBlendedStabElem p q h_e ν_e K_e P_h U U_star V =
      ∑ k : Fin (m + 1), blendedStabElem K_e ν_e (systemDensitySensor p q h_e K_e U U_star)
        P_h (fun x ↦ U x k) (fun x ↦ V x k) := rfl

/-- **Componentwise conservation of `systemBlendedStabElem`**: testing against any scalar multiple
$c\,\mathbf{e}_{k_0}$ of the $k_0$-th canonical basis vector yields zero. -/
theorem systemBlendedStabElem_single_right {m : ℕ} (p : ℕ) (q h_e ν_e : ℝ)
    (K_e : Set (ESpace d)) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (U U_star : ESpace d → (Fin (m + 1) → ℝ)) (k₀ : Fin (m + 1)) (c : ℝ) :
    systemBlendedStabElem p q h_e ν_e K_e P_h U U_star (fun _ ↦ Pi.single k₀ c) = 0 := by
  rw [systemBlendedStabElem_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hconst : (fun _ : ESpace d ↦ (Pi.single k₀ c : Fin (m + 1) → ℝ) k) =
        fun _ ↦ (Pi.single k₀ c : Fin (m + 1) → ℝ) k := rfl
    rw [hconst, blendedStabElem_const_right]

/-! #### Source Erratum Witness ($\gamma_e = 1$ vs $\gamma_e = 0$ in `blendedStabElem`) -/

/-- Unit hypercube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (ESpace d) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1}

theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : ESpace d} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1 := Iff.rfl

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, {x : ESpace d | x.ofLp i ∈ Set.Icc 0 1} := by
    ext x; simp [unitCube_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  let g : (Fin d → ℝ) → ESpace d := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hg : Continuous g := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have himg : g '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      simpa [g] using hy i (Set.mem_univ i)
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun i _ ↦ ?_, by simp [g]⟩
      simpa using hx i
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hg

theorem interior_unitCube_nonempty (d : ℕ) : (interior (unitCube d)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ 1 / 2), ?_⟩
  let U : Set (ESpace d) := ⋂ i : Fin d, {x : ESpace d | x.ofLp i ∈ Set.Ioo (0 : ℝ) 1}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ unitCube d := fun x hx ↦ by
    rw [mem_unitCube_iff]
    intro i
    exact Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hx i)
  have hmem : WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) ∈ U :=
    Set.mem_iInter.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  exact interior_maximal hU_sub hU_open hmem

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, unitCube,
      Set.mem_ofPred_eq]
    rfl
  rw [← hpre, hmp.measure_preimage_equiv]
  simp [Real.volume_Icc_pi]

theorem euclidGrad_coordZero [NeZero d] :
    euclidGrad (fun x : ESpace d ↦ x.ofLp 0) = fun _ ↦ EuclideanSpace.single 0 1 := by
  ext x i
  have hlin : (fun y : ESpace d ↦ y.ofLp 0) =
      (fun y : ESpace d ↦ inner ℝ (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) y) +
        fun _ : ESpace d ↦ (0 : ℝ) := by
    ext y; simp [EuclideanSpace.inner_single_left]
  rw [euclidGrad_apply, WithLp.ofLp_toLp, hlin, coordPartial_add_const]
  have hfd : HasFDerivAt (fun y : ESpace d ↦ inner ℝ (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) y)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin d) (1 : ℝ))).hasFDerivAt
  rw [coordPartial_apply, hfd.fderiv]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- **Erratum witness ($\gamma_e = 1$ recovers $s_h^{e,H}$, not $s_h^{e,L}$)**: for $d \ge 1$,
$\nu_e > 0$, $u(\mathbf{x}) = x_0$ on $K_e = [0, 1]^d$, and any projection $P_h$ reproducing the
constant gradient $\nabla u = \mathbf{e}_0$ on $K_e$, setting $\gamma_e = 1$ yields
$s_h^e(u, u) = s_h^{e,H}(u, u) = 0 \ne \nu_e = s_h^{e,L}(u, u)$. -/
theorem blendedStabElem_one_ne_lowOrderStabElem_witness [NeZero d] {ν_e : ℝ} (hν : 0 < ν_e)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (hP : ∀ x ∈ unitCube d,
      P_h (euclidGrad (fun y : ESpace d ↦ y.ofLp 0)) x =
        euclidGrad (fun y : ESpace d ↦ y.ofLp 0) x) :
    let K_e := unitCube d
    let u : ESpace d → ℝ := fun x ↦ x.ofLp 0
    blendedStabElem K_e ν_e 1 P_h u u = 0 ∧
      lowOrderStabElem K_e ν_e u u = ν_e ∧
      blendedStabElem K_e ν_e 1 P_h u u ≠ lowOrderStabElem K_e ν_e u u := by
  dsimp only
  have hblend : blendedStabElem (unitCube d) ν_e 1 P_h
      (fun x ↦ x.ofLp 0) (fun x ↦ x.ofLp 0) = 0 := by
    rw [blendedStabElem_one_gamma,
      highOrderStabElem_eq_zero_of_proj_eq (measurableSet_unitCube d) ν_e P_h hP]
  have hlow : lowOrderStabElem (unitCube d) ν_e
      (fun x ↦ x.ofLp 0) (fun x ↦ x.ofLp 0) = ν_e := by
    rw [lowOrderStabElem_self_eq, euclidGrad_coordZero]
    simp [volume_unitCube, Measure.real]
  exact ⟨hblend, hlow, by rw [hblend, hlow]; exact hν.ne⟩

/-- Concrete specialization of `blendedStabElem_one_ne_lowOrderStabElem_witness` with
$P_h = \mathrm{id}$. -/
theorem blendedStabElem_one_ne_lowOrderStabElem_id_witness [NeZero d] {ν_e : ℝ} (hν : 0 < ν_e) :
    let K_e := unitCube d
    let u : ESpace d → ℝ := fun x ↦ x.ofLp 0
    blendedStabElem K_e ν_e 1 id u u = 0 ∧
      lowOrderStabElem K_e ν_e u u = ν_e ∧
      blendedStabElem K_e ν_e 1 id u u ≠ lowOrderStabElem K_e ν_e u u :=
  blendedStabElem_one_ne_lowOrderStabElem_witness hν id (fun _ _ ↦ rfl)

end GlobalStabilization

end Papers.arxiv_2601_16911
