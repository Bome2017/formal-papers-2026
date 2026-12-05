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

public import Papers.arxiv_2605_11721.MetricStabilization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unified Continuous Dual-SAV Formulation and Orthogonal SAV Energy Dissipation

Formalization of the reference constrained dual-energy gradient flow, the modified continuous
dual-SAV formulation, exact consistency of the geometric auxiliary variable with the physical
constrained normal evolution, continuous orthogonal SAV energy dissipation, and smooth planar-curve
instantiations (`arXiv:2605.11721v1`, Sections 3, 4, and 7.2) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11721.IsConstrainedDualEnergyFlowAt`,
  `Papers.arxiv_2605_11721.IsContinuousDualSAVAt`,
  `Papers.arxiv_2605_11721.IsContinuousDualSAVInitial`,
  `Papers.arxiv_2605_11721.IsContinuousDualSAVOn`.
* `Papers.arxiv_2605_11721.continuous_constraint_coupling_eq_zero`,
  `Papers.arxiv_2605_11721.continuous_constraint_eq_on`,
  `Papers.arxiv_2605_11721.continuous_rg_eq_savScalar`,
  `Papers.arxiv_2605_11721.isConstrainedDualEnergyFlowAt_zero_of_initial`.
* `Papers.arxiv_2605_11721.continuous_geometric_sav_dissipation`,
  `Papers.arxiv_2605_11721.continuous_mesh_sav_dissipation`,
  `Papers.arxiv_2605_11721.continuous_orthogonal_sav_dissipation`,
  `Papers.arxiv_2605_11721.continuous_sav_energy_antitoneOn`.
* `Papers.arxiv_2605_11721.csfCircleRadius`, `Papers.arxiv_2605_11721.csfCircleCurve`,
  `Papers.arxiv_2605_11721.isContinuousDualSAVOn_csfCircle`,
  `Papers.arxiv_2605_11721.csfCircle_virtualMeshSAV_ne_meshSAV`,
  `Papers.arxiv_2605_11721.curveEnclosedArea`, `Papers.arxiv_2605_11721.apcsfCircleCurve`,
  `Papers.arxiv_2605_11721.isContinuousDualSAVOn_apcsfCircle`.

## Source correspondence

* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 3 (`\label{sec:continuous_dual_sav}`,
    Remark 3.1, Equations `(3.1a)`--`(3.1e)`, Remark 3.2,
    lines 727--953): `IsConstrainedDualEnergyFlowAt`, `IsContinuousDualSAVAt`,
    `IsContinuousDualSAVInitial`, `IsContinuousDualSAVOn`,
    `continuous_constraint_coupling_eq_zero`, `IsContinuousDualSAVAt.hasDerivAt_rg_reduced`,
    `continuous_constraint_eq_on`, `continuous_rg_eq_savScalar`,
    `isConstrainedDualEnergyFlowAt_zero_of_initial`, `csfCircle_virtualMeshSAV_ne_meshSAV`.
  - Section 4 (`\label{sec:dissipation}`, Theorem 4.1
    `\label{thm:continuous_orthogonal_sav_dissipation}`, Remark 4.2, lines 956--1083):
    `continuous_geometric_sav_dissipation`, `continuous_mesh_sav_dissipation`,
    `continuous_orthogonal_sav_dissipation`, `continuous_sav_energy_antitoneOn`,
    `continuous_sav_energy_le_of_le`.
  - Sections 7.2 and 7.3 (`\label{subsec:csf_accuracy}`,
    lines 2965--2987, 3041--3069): `csfCircleRadius`, `csfCircleCurve`,
    `hasDerivAt_csfCircleCurve_time`, `isContinuousDualSAVOn_csfCircle`, `curveEnclosedArea`,
    `apcsfCircleCurve`, `hasDerivAt_apcsfCircleCurve_time`, `isContinuousDualSAVOn_apcsfCircle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11721

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

/-! ### 1. Reference Constrained Dual-Energy Flow and Modified Continuous Dual-SAV Formulation -/

/-- Pointwise constrained dual-energy gradient flow at time `t` prior to introducing scalar
auxiliary variables, with `K` global geometric constraints and Lagrange multipliers. -/
def IsConstrainedDualEnergyFlowAt {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    (Wν Wτ : ℝ → Submodule ℝ V) (Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V)
    (wg wm : ℝ → V) (g : Fin K → ℝ → V) (C : ℝ → Fin K → ℝ)
    (Vν Vτ : ℝ → V) (lam : Fin K → ℝ → ℝ) (t : ℝ) : Prop :=
  Vν t ∈ Wν t ∧ Vτ t ∈ Wτ t ∧
    (∀ φν ∈ Wν t, Gν t (Vν t) φν = -L2 t (wg t) φν - ∑ i : Fin K, lam i t * L2 t (g i t) φν) ∧
    (∀ φτ ∈ Wτ t, Gτ t (Vτ t) φτ = -L2 t (wm t) φτ) ∧
    (∀ i : Fin K, HasDerivAt (fun s ↦ C s i) (L2 t (g i t) (Vν t)) t ∧ L2 t (g i t) (Vν t) = 0)

/-- Characterization of `IsConstrainedDualEnergyFlowAt` at time `t`. -/
@[simp]
theorem isConstrainedDualEnergyFlowAt_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {wg wm : ℝ → V}
    {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {lam : Fin K → ℝ → ℝ} {t : ℝ} :
    IsConstrainedDualEnergyFlowAt Wν Wτ Gν Gτ L2 wg wm g C Vν Vτ lam t ↔
      Vν t ∈ Wν t ∧ Vτ t ∈ Wτ t ∧
        (∀ φν ∈ Wν t, Gν t (Vν t) φν = -L2 t (wg t) φν - ∑ i : Fin K, lam i t * L2 t (g i t) φν) ∧
        (∀ φτ ∈ Wτ t, Gτ t (Vτ t) φτ = -L2 t (wm t) φτ) ∧
        (∀ i : Fin K, HasDerivAt (fun s ↦ C s i) (L2 t (g i t) (Vν t)) t ∧
          L2 t (g i t) (Vν t) = 0) := by rfl

/-- Pointwise modified continuous dual-SAV formulation at time `t`, coupling velocities
$V_\nu, V_\tau$, auxiliary scalars $r_{\mathrm{g}}, r_{\mathrm{m}}$, and $K$ constraints. -/
def IsContinuousDualSAVAt {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    (Wν Wτ : ℝ → Submodule ℝ V) (Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V)
    (Sg Sm : ℝ → ℝ) (wg wm : ℝ → V) (g : Fin K → ℝ → V) (C : ℝ → Fin K → ℝ)
    (Vν Vτ : ℝ → V) (rg rm : ℝ → ℝ) (lam : Fin K → ℝ → ℝ) (t : ℝ) : Prop :=
  Vν t ∈ Wν t ∧ Vτ t ∈ Wτ t ∧
    (∀ φν ∈ Wν t,
      Gν t (Vν t) φν = -(rg t / Sg t) * L2 t (wg t) φν - ∑ i : Fin K, lam i t * L2 t (g i t) φν) ∧
    HasDerivAt rg ((1 / (2 * Sg t)) * L2 t (wg t) (Vν t) +
      ∑ i : Fin K, (lam i t / (2 * rg t)) * L2 t (g i t) (Vν t)) t ∧
    (∀ φτ ∈ Wτ t, Gτ t (Vτ t) φτ = -(rm t / Sm t) * L2 t (wm t) φτ) ∧
    HasDerivAt rm ((1 / (2 * Sm t)) * L2 t (wm t) (Vτ t)) t ∧
    (∀ i : Fin K, HasDerivAt (fun s ↦ C s i) (L2 t (g i t) (Vν t)) t ∧ L2 t (g i t) (Vν t) = 0)

/-- Characterization of `IsContinuousDualSAVAt` at time `t`. -/
@[simp]
theorem isContinuousDualSAVAt_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {t : ℝ} :
    IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam t ↔
      Vν t ∈ Wν t ∧ Vτ t ∈ Wτ t ∧
        (∀ φν ∈ Wν t, Gν t (Vν t) φν =
          -(rg t / Sg t) * L2 t (wg t) φν - ∑ i : Fin K, lam i t * L2 t (g i t) φν) ∧
        HasDerivAt rg ((1 / (2 * Sg t)) * L2 t (wg t) (Vν t) +
          ∑ i : Fin K, (lam i t / (2 * rg t)) * L2 t (g i t) (Vν t)) t ∧
        (∀ φτ ∈ Wτ t, Gτ t (Vτ t) φτ = -(rm t / Sm t) * L2 t (wm t) φτ) ∧
        HasDerivAt rm ((1 / (2 * Sm t)) * L2 t (wm t) (Vτ t)) t ∧
        (∀ i : Fin K, HasDerivAt (fun s ↦ C s i) (L2 t (g i t) (Vν t)) t ∧
          L2 t (g i t) (Vν t) = 0) := by rfl

/-- Initial conditions $\bm{\gamma}(0) = \bm{\gamma}_0$, $r_{\mathrm{g}}(0) = S_{\mathrm{g}}(0)$,
and $r_{\mathrm{m}}(0) = S_{\mathrm{m}}(0)$ for the continuous dual-SAV formulation. -/
def IsContinuousDualSAVInitial {α : Type*} (γ : ℝ → α) (γ₀ : α) (Sg Sm rg rm : ℝ → ℝ) : Prop :=
  γ 0 = γ₀ ∧ rg 0 = Sg 0 ∧ rm 0 = Sm 0

/-- Characterization of `IsContinuousDualSAVInitial`. -/
@[simp]
theorem isContinuousDualSAVInitial_iff {α : Type*} {γ : ℝ → α} {γ₀ : α} {Sg Sm rg rm : ℝ → ℝ} :
    IsContinuousDualSAVInitial γ γ₀ Sg Sm rg rm ↔ γ 0 = γ₀ ∧ rg 0 = Sg 0 ∧ rm 0 = Sm 0 := by rfl

/-- Continuous dual-SAV evolution on `I : Set ℝ` with $S_{\mathrm{g}}(t), S_{\mathrm{m}}(t) > 0$. -/
def IsContinuousDualSAVOn {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    (Wν Wτ : ℝ → Submodule ℝ V) (Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V)
    (Sg Sm : ℝ → ℝ) (wg wm : ℝ → V) (g : Fin K → ℝ → V) (C : ℝ → Fin K → ℝ)
    (Vν Vτ : ℝ → V) (rg rm : ℝ → ℝ) (lam : Fin K → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, 0 < Sg t ∧ 0 < Sm t ∧
    IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam t

/-- Characterization of `IsContinuousDualSAVOn` on `I`. -/
@[simp]
theorem isContinuousDualSAVOn_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {I : Set ℝ} :
    IsContinuousDualSAVOn Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam I ↔
      ∀ t ∈ I, 0 < Sg t ∧ 0 < Sm t ∧
        IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam t := by rfl

/-! ### 2. Constraint-Consistent Coupling and Exact Geometric SAV Consistency -/

private lemma antitoneOn_convex_of_hasDerivAt_nonpos {I : Set ℝ} (hI : Convex ℝ I)
    {f f' : ℝ → ℝ} (hf : ∀ s ∈ I, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ I, f' s ≤ 0) :
    AntitoneOn f I :=
  antitoneOn_of_hasDerivWithinAt_nonpos hI (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hf' s (interior_subset hs))

private lemma eq_on_convex_of_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ := by
  have hmono : MonotoneOn f I := monotoneOn_of_hasDerivWithinAt_nonneg hI
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn f I := antitoneOn_convex_of_hasDerivAt_nonpos hI hf (fun _ _ ↦ le_rfl)
  rcases le_total t₁ t₂ with hle | hge
  · exact le_antisymm (hmono ht₁ ht₂ hle) (hanti ht₁ ht₂ hle)
  · exact le_antisymm (hanti ht₂ ht₁ hge) (hmono ht₂ ht₁ hge)

/-- Vanishing of $\sum_{i=1}^K \frac{\lambda_i}{2 r_{\mathrm{g}}} (g_i, V_\nu)_{L^2(\bm{\gamma})}$
whenever $(g_i, V_\nu)_{L^2(\bm{\gamma})} = 0$ for every constraint index `i`. -/
theorem continuous_constraint_coupling_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : ℕ} {L2 : LinearMap.BilinForm ℝ V} {g : Fin K → V} {v : V}
    (lam : Fin K → ℝ) (rg : ℝ) (hC : ∀ i : Fin K, L2 (g i) v = 0) :
    ∑ i : Fin K, (lam i / (2 * rg)) * L2 (g i) v = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [hC i, mul_zero]

/-- Reduction of $\frac{\mathrm{d}r_{\mathrm{g}}}{\mathrm{d}t}$ to
$\frac{1}{2 S_{\mathrm{g}}(t)} (w_{\mathrm{g}}, V_\nu)_{L^2(\bm{\gamma})}$ along solutions. -/
theorem IsContinuousDualSAVAt.hasDerivAt_rg_reduced {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : ℕ} {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {t : ℝ}
    (hsav : IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam t) :
    HasDerivAt rg ((1 / (2 * Sg t)) * L2 t (wg t) (Vν t)) t := by
  rcases isContinuousDualSAVAt_iff.mp hsav with ⟨_, _, _, hrg, _, _, hC⟩
  rwa [continuous_constraint_coupling_eq_zero (fun i ↦ lam i t) (rg t) (fun i ↦ (hC i).2),
    add_zero] at hrg

/-- Conservation of each global constraint functional $t \mapsto C(t, i)$ on a convex interval. -/
theorem continuous_constraint_eq_on {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hsav : IsContinuousDualSAVOn Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam I)
    (i : Fin K) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : C t₁ i = C t₂ i := by
  refine eq_on_convex_of_hasDerivAt_zero (f := fun s ↦ C s i) hI (fun s hs ↦ ?_) ht₁ ht₂
  rcases isContinuousDualSAVAt_iff.mp (((isContinuousDualSAVOn_iff.mp hsav) s hs).2.2) with
    ⟨_, _, _, _, _, _, hC⟩
  have hd := (hC i).1; rwa [(hC i).2] at hd

/-- Exact geometric SAV consistency on $[0, T)$: under $r_{\mathrm{g}}(0) =
S_{\mathrm{g}}(\bm{\gamma}(0))$ and $\frac{\mathrm{d}}{\mathrm{d}t} E_{\mathrm{geom}}(\bm{\gamma})
= (w_{\mathrm{g}}, V_\nu)_{L^2(\bm{\gamma})}$, $r_{\mathrm{g}}(t) =
S_{\mathrm{g}}(\bm{\gamma}(t))$, $r_{\mathrm{g}}(t) / S_{\mathrm{g}}(t) = 1$, and the scaled normal
equation reduces identically to the original constrained normal gradient-flow equation. -/
theorem continuous_rg_eq_savScalar {α V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Egeom : α → ℝ}
    {Cg T : ℝ} {γ : ℝ → α} {Sg Sm : ℝ → ℝ} {wg wm : ℝ → V} {g : Fin K → ℝ → V}
    {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ} {lam : Fin K → ℝ → ℝ}
    (hpos : ∀ s ∈ Set.Ico 0 T, 0 < Egeom (γ s) + Cg)
    (hSg : ∀ s ∈ Set.Ico 0 T, Sg s = savScalar Egeom Cg (γ s))
    (hchain : ∀ s ∈ Set.Ico 0 T, HasDerivAt (fun τ ↦ Egeom (γ τ)) (L2 s (wg s) (Vν s)) s)
    (hsav : ∀ s ∈ Set.Ico 0 T,
      IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam s)
    (hrg0 : rg 0 = savScalar Egeom Cg (γ 0)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    rg t = savScalar Egeom Cg (γ t) ∧ rg t / Sg t = 1 ∧
      (∀ φν ∈ Wν t,
        Gν t (Vν t) φν = -L2 t (wg t) φν - ∑ i : Fin K, lam i t * L2 t (g i t) φν) := by
  have hdiff : ∀ s ∈ Set.Ico 0 T, HasDerivAt (fun τ ↦ rg τ - savScalar Egeom Cg (γ τ)) 0 s :=
    fun s hs ↦ by
      convert (hsav s hs).hasDerivAt_rg_reduced.sub
        (hasDerivAt_savScalar (hchain s hs) (hpos s hs)) using 1
      rw [hSg s hs]; ring
  have heq0 := eq_on_convex_of_hasDerivAt_zero (convex_Ico 0 T) hdiff ht
    ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  have hrg_eq : rg t = savScalar Egeom Cg (γ t) := by linarith [hrg0]
  have hdiv : rg t / Sg t = 1 := by
    rw [hrg_eq, hSg t ht]; exact div_self (savScalar_ne_zero (hpos t ht))
  refine ⟨hrg_eq, hdiv, fun φν hφν ↦ ?_⟩
  have hnorm := (isContinuousDualSAVAt_iff.mp (hsav t ht)).2.2.1 φν hφν
  rwa [hdiv, neg_one_mul] at hnorm

/-- Exact reduction of `IsContinuousDualSAVAt` to `IsConstrainedDualEnergyFlowAt` at $t = 0$. -/
theorem isConstrainedDualEnergyFlowAt_zero_of_initial {α V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : ℕ} {γ : ℝ → α} {γ₀ : α} {Wν Wτ : ℝ → Submodule ℝ V}
    {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ} {wg wm : ℝ → V}
    {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ} {lam : Fin K → ℝ → ℝ}
    (hinit : IsContinuousDualSAVInitial γ γ₀ Sg Sm rg rm) (hSg0 : 0 < Sg 0) (hSm0 : 0 < Sm 0)
    (hsav0 : IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam 0) :
    IsConstrainedDualEnergyFlowAt Wν Wτ Gν Gτ L2 wg wm g C Vν Vτ lam 0 := by
  rcases isContinuousDualSAVInitial_iff.mp hinit with ⟨_, hrg0, hrm0⟩
  rcases isContinuousDualSAVAt_iff.mp hsav0 with ⟨hVν, hVτ, hnorm, _, htan, _, hC⟩
  rw [isConstrainedDualEnergyFlowAt_iff]
  have hg1 : rg 0 / Sg 0 = 1 := by rw [hrg0]; exact div_self hSg0.ne'
  have hm1 : rm 0 / Sm 0 = 1 := by rw [hrm0]; exact div_self hSm0.ne'
  refine ⟨hVν, hVτ, fun φν hφν ↦ ?_, fun φτ hφτ ↦ ?_, hC⟩
  · have hn := hnorm φν hφν; rwa [hg1, neg_one_mul] at hn
  · have ht := htan φτ hφτ; rwa [hm1, neg_one_mul] at ht

/-! ### 3. Continuous Orthogonal SAV Dissipation and Interval Monotonicity -/

/-- Normal geometric SAV dissipation identity:
$\frac{\mathrm{d}}{\mathrm{d}t} r_{\mathrm{g}}^2(t) = -\mathcal{G}_\nu(V_\nu, V_\nu) \le 0$. -/
theorem continuous_geometric_sav_dissipation {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν : Submodule ℝ V} {Gν L2 : LinearMap.BilinForm ℝ V} {Sg : ℝ} {wg : V} {g : Fin K → V}
    {vν : V} {rg : ℝ → ℝ} {lam : Fin K → ℝ} {t : ℝ}
    (hGν : IsPosDefOn Gν Wν) (hvν : vν ∈ Wν) (hSg : 0 < Sg) (hrg : rg t ≠ 0)
    (hnorm : ∀ φν ∈ Wν, Gν vν φν = -(rg t / Sg) * L2 wg φν - ∑ i : Fin K, lam i * L2 (g i) φν)
    (hrg_deriv : HasDerivAt rg
      ((1 / (2 * Sg)) * L2 wg vν + ∑ i : Fin K, (lam i / (2 * rg t)) * L2 (g i) vν) t) :
    HasDerivAt (fun s ↦ rg s ^ 2) (-Gν vν vν) t ∧ -Gν vν vν ≤ 0 ∧ (vν ≠ 0 → -Gν vν vν < 0) := by
  have hsq : HasDerivAt (fun s ↦ rg s ^ 2) (-Gν vν vν) t := by
    have hpow := hrg_deriv.pow 2
    rw [show rg ^ 2 = fun s ↦ rg s ^ 2 by rfl] at hpow
    convert hpow using 1
    have hSg_ne : Sg ≠ 0 := hSg.ne'
    have hsum : (2 : ℝ) * rg t * ∑ i : Fin K, (lam i / (2 * rg t)) * L2 (g i) vν =
        ∑ i : Fin K, lam i * L2 (g i) vν := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hrg]
    have hforce : (2 : ℝ) * rg t * ((1 / (2 * Sg)) * L2 wg vν) = (rg t / Sg) * L2 wg vν := by
      field_simp [hSg_ne]
    have hexp : ((2 : ℕ) : ℝ) * rg t ^ (2 - 1) *
        ((1 / (2 * Sg)) * L2 wg vν + ∑ i : Fin K, (lam i / (2 * rg t)) * L2 (g i) vν) =
        (2 : ℝ) * rg t * ((1 / (2 * Sg)) * L2 wg vν) +
          (2 : ℝ) * rg t * ∑ i : Fin K, (lam i / (2 * rg t)) * L2 (g i) vν := by push_cast; ring
    rw [hexp, hforce, hsum, hnorm vν hvν]; ring
  exact ⟨hsq, neg_nonpos.mpr (hGν.nonneg hvν), fun hne ↦ neg_lt_zero.mpr (hGν.pos hvν hne)⟩

/-- Tangential mesh SAV dissipation identity:
$\frac{\mathrm{d}}{\mathrm{d}t} r_{\mathrm{m}}^2(t) = -\mathcal{G}_\tau(V_\tau, V_\tau) \le 0$. -/
theorem continuous_mesh_sav_dissipation {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Wτ : Submodule ℝ V} {Gτ L2 : LinearMap.BilinForm ℝ V} {Sm : ℝ} {wm vτ : V} {rm : ℝ → ℝ}
    {t : ℝ} (hGτ : IsPosDefOn Gτ Wτ) (hvτ : vτ ∈ Wτ) (hSm : 0 < Sm)
    (htan : ∀ φτ ∈ Wτ, Gτ vτ φτ = -(rm t / Sm) * L2 wm φτ)
    (hrm_deriv : HasDerivAt rm ((1 / (2 * Sm)) * L2 wm vτ) t) :
    HasDerivAt (fun s ↦ rm s ^ 2) (-Gτ vτ vτ) t ∧ -Gτ vτ vτ ≤ 0 ∧ (vτ ≠ 0 → -Gτ vτ vτ < 0) := by
  have hsq : HasDerivAt (fun s ↦ rm s ^ 2) (-Gτ vτ vτ) t := by
    have hpow := hrm_deriv.pow 2
    rw [show rm ^ 2 = fun s ↦ rm s ^ 2 by rfl] at hpow
    convert hpow using 1
    have hSm_ne : Sm ≠ 0 := hSm.ne'
    have hforce : ((2 : ℕ) : ℝ) * rm t ^ (2 - 1) * ((1 / (2 * Sm)) * L2 wm vτ) =
        (rm t / Sm) * L2 wm vτ := by push_cast; field_simp [hSm_ne]
    rw [hforce, htan vτ hvτ]; ring
  exact ⟨hsq, neg_nonpos.mpr (hGτ.nonneg hvτ), fun hne ↦ neg_lt_zero.mpr (hGτ.pos hvτ hne)⟩

/-- Continuous orthogonal SAV dissipation: independent dissipation of $r_{\mathrm{g}}^2$ and
$r_{\mathrm{m}}^2$ under positive-definite metric forms, $S_{\mathrm{g}}(t), S_{\mathrm{m}}(t) > 0$,
and $r_{\mathrm{g}}(t) \neq 0$, with strict decay for nonzero velocities. -/
theorem continuous_orthogonal_sav_dissipation {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {t : ℝ}
    (hGν : IsPosDefOn (Gν t) (Wν t)) (hGτ : IsPosDefOn (Gτ t) (Wτ t))
    (hSg : 0 < Sg t) (hSm : 0 < Sm t) (hrg : rg t ≠ 0)
    (hsav : IsContinuousDualSAVAt Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam t) :
    HasDerivAt (fun s ↦ rg s ^ 2) (-Gν t (Vν t) (Vν t)) t ∧ -Gν t (Vν t) (Vν t) ≤ 0 ∧
      HasDerivAt (fun s ↦ rm s ^ 2) (-Gτ t (Vτ t) (Vτ t)) t ∧ -Gτ t (Vτ t) (Vτ t) ≤ 0 ∧
      (Vν t ≠ 0 → -Gν t (Vν t) (Vν t) < 0) ∧ (Vτ t ≠ 0 → -Gτ t (Vτ t) (Vτ t) < 0) := by
  rcases isContinuousDualSAVAt_iff.mp hsav with ⟨hVν, hVτ, hnorm, hrg_d, htan, hrm_d, _⟩
  obtain ⟨hdg, hleg, hltg⟩ := continuous_geometric_sav_dissipation hGν hVν hSg hrg hnorm hrg_d
  obtain ⟨hdm, hlem, hltm⟩ := continuous_mesh_sav_dissipation hGτ hVτ hSm htan hrm_d
  exact ⟨hdg, hleg, hdm, hlem, hltg, hltm⟩

/-- Antitonicity of both modified SAV energies $r_{\mathrm{g}}^2$ and $r_{\mathrm{m}}^2$ on any
convex time interval `I`. -/
theorem continuous_sav_energy_antitoneOn {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hGν : ∀ t ∈ I, IsPosDefOn (Gν t) (Wν t)) (hGτ : ∀ t ∈ I, IsPosDefOn (Gτ t) (Wτ t))
    (hsav : IsContinuousDualSAVOn Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam I)
    (hrg : ∀ t ∈ I, rg t ≠ 0) :
    AntitoneOn (fun t ↦ rg t ^ 2) I ∧ AntitoneOn (fun t ↦ rm t ^ 2) I := by
  rw [isContinuousDualSAVOn_iff] at hsav
  have hall : ∀ t ∈ I, HasDerivAt (fun s ↦ rg s ^ 2) (-Gν t (Vν t) (Vν t)) t ∧
      -Gν t (Vν t) (Vν t) ≤ 0 ∧ HasDerivAt (fun s ↦ rm s ^ 2) (-Gτ t (Vτ t) (Vτ t)) t ∧
      -Gτ t (Vτ t) (Vτ t) ≤ 0 := fun t ht ↦ by
    rcases hsav t ht with ⟨hSg, hSm, hsav_t⟩
    rcases continuous_orthogonal_sav_dissipation (hGν t ht) (hGτ t ht) hSg hSm (hrg t ht) hsav_t
      with ⟨hdg, hleg, hdm, hlem, _, _⟩
    exact ⟨hdg, hleg, hdm, hlem⟩
  exact ⟨antitoneOn_convex_of_hasDerivAt_nonpos hI (fun t ht ↦ (hall t ht).1)
      (fun t ht ↦ (hall t ht).2.1),
    antitoneOn_convex_of_hasDerivAt_nonpos hI (fun t ht ↦ (hall t ht).2.2.1)
      (fun t ht ↦ (hall t ht).2.2.2)⟩

/-- Pairwise SAV energy decay $r_{\mathrm{g}}(t_2)^2 \le r_{\mathrm{g}}(t_1)^2$ and
$r_{\mathrm{m}}(t_2)^2 \le r_{\mathrm{m}}(t_1)^2$ for $t_1 \le t_2$ in `[a, b]`. -/
theorem continuous_sav_energy_le_of_le {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
    {Wν Wτ : ℝ → Submodule ℝ V} {Gν Gτ L2 : ℝ → LinearMap.BilinForm ℝ V} {Sg Sm : ℝ → ℝ}
    {wg wm : ℝ → V} {g : Fin K → ℝ → V} {C : ℝ → Fin K → ℝ} {Vν Vτ : ℝ → V} {rg rm : ℝ → ℝ}
    {lam : Fin K → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hGν : ∀ t ∈ Set.Icc a b, IsPosDefOn (Gν t) (Wν t))
    (hGτ : ∀ t ∈ Set.Icc a b, IsPosDefOn (Gτ t) (Wτ t))
    (hsav : IsContinuousDualSAVOn Wν Wτ Gν Gτ L2 Sg Sm wg wm g C Vν Vτ rg rm lam (Set.Icc a b))
    (hrg : ∀ t ∈ Set.Icc a b, rg t ≠ 0)
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (hle : t₁ ≤ t₂) :
    rg t₂ ^ 2 ≤ rg t₁ ^ 2 ∧ rm t₂ ^ 2 ≤ rm t₁ ^ 2 := by
  obtain ⟨hag, ham⟩ := continuous_sav_energy_antitoneOn (convex_Icc a b) hGν hGτ hsav hrg
  exact ⟨hag ht₁ ht₂ hle, ham ht₁ ht₂ hle⟩

/-! ### 4. Concrete Smooth Planar Curve Instantiations -/

/-- Exact shrinking-circle radius $R(t) = \sqrt{1 - 2t}$ under planar curve shortening flow. -/
noncomputable def csfCircleRadius (t : ℝ) : ℝ := Real.sqrt (1 - 2 * t)

/-- Definitional unfolding of `csfCircleRadius`. -/
theorem csfCircleRadius_def (t : ℝ) : csfCircleRadius t = Real.sqrt (1 - 2 * t) := by rfl

/-- Initial unit radius $R(0) = 1$ of the shrinking circle. -/
@[simp]
theorem csfCircleRadius_zero : csfCircleRadius 0 = 1 := by simp [csfCircleRadius_def]

/-- Strict positivity $R(t) > 0$ prior to extinction $t < 1/2$. -/
theorem csfCircleRadius_pos {t : ℝ} (ht : t < 1 / 2) : 0 < csfCircleRadius t := by
  rw [csfCircleRadius_def]; exact Real.sqrt_pos_of_pos (by linarith)

/-- Exact radius ODE $\frac{\mathrm{d}R}{\mathrm{d}t}(t) = -R(t)^{-1}$ for $t < 1/2$. -/
theorem hasDerivAt_csfCircleRadius {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt csfCircleRadius (-(csfCircleRadius t)⁻¹) t := by
  have hrad : 0 < 1 - 2 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
    convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ) using 1; ring
  have hsqrt := (Real.hasDerivAt_sqrt hrad.ne').comp t hlin
  rw [show ((fun x ↦ Real.sqrt x) ∘ fun s ↦ 1 - 2 * s) = csfCircleRadius by rfl,
    ← csfCircleRadius_def t] at hsqrt
  have hne : csfCircleRadius t ≠ 0 := (csfCircleRadius_pos ht).ne'
  convert hsqrt using 1; field_simp [hne]

/-- Exact shrinking circle $\bm{\gamma}_{\mathrm{csf}}(t, \rho) =
\bm{\gamma}_{\sqrt{1 - 2t}}(\rho)$ under curve shortening flow. -/
noncomputable def csfCircleCurve (t : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  closedCircleCurve (csfCircleRadius t)

/-- Definitional unfolding of `csfCircleCurve`. -/
theorem csfCircleCurve_def (t : ℝ) :
    csfCircleCurve t = closedCircleCurve (csfCircleRadius t) := by rfl

/-- Pointwise evaluation of `csfCircleCurve`. -/
@[simp]
theorem csfCircleCurve_apply (t ρ : ℝ) :
    csfCircleCurve t ρ = closedCircleCurve (csfCircleRadius t) ρ := by rfl

/-- Regularity of `csfCircleCurve t` for $t < 1/2$. -/
theorem isClosedRegularCurve_csfCircleCurve {t : ℝ} (ht : t < 1 / 2) :
    IsClosedRegularCurve (csfCircleCurve t) :=
  isClosedRegularCurve_closedCircleCurve (csfCircleRadius_pos ht)

/-- Pointwise kinematic evolution $\partial_t \bm{\gamma}_{\mathrm{csf}}(t, \rho) =
R(t)^{-1}\bm{\nu} = \kappa\bm{\nu}$ for $t < 1/2$. -/
theorem hasDerivAt_csfCircleCurve_time {t : ℝ} (ht : t < 1 / 2) (ρ : ℝ) :
    HasDerivAt (fun s ↦ csfCircleCurve s ρ)
      ((csfCircleRadius t)⁻¹ • EuclideanGeometry.planarUnitNormal (csfCircleCurve t) ρ) t := by
  have hR' := hasDerivAt_csfCircleRadius ht
  have hcurve : (fun s ↦ csfCircleCurve s ρ) = fun s ↦
      (csfCircleRadius s * Real.cos (2 * Real.pi * ρ)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (csfCircleRadius s * Real.sin (2 * Real.pi * ρ)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [closedCircleCurve_def, EuclideanSpace.basisFun_apply]
  rw [hcurve]
  convert ((hR'.mul_const _).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
    ((hR'.mul_const _).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)) using 1
  rw [csfCircleCurve_def t, planarUnitNormal_closedCircleCurve (csfCircleRadius_pos ht) ρ]
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Time-indexed $L^2(\bm{\gamma}_{\mathrm{csf}}(t))$ bilinear form on `C(ℝ, ℝ)`. -/
noncomputable def csfCircleL2Form (t : ℝ) : LinearMap.BilinForm ℝ C(ℝ, ℝ) :=
  csfCircleRadius t • curveL2BilinForm (isClosedRegularCurve_closedCircleCurve one_pos)

/-- Definitional unfolding of `csfCircleL2Form`. -/
theorem csfCircleL2Form_def (t : ℝ) :
    csfCircleL2Form t =
      csfCircleRadius t • curveL2BilinForm (isClosedRegularCurve_closedCircleCurve one_pos) := by
  rfl

/-- Equality of `csfCircleL2Form t` with `curveL2BilinForm` on `csfCircleCurve t` for $t < 1/2$. -/
theorem csfCircleL2Form_eq_curveL2BilinForm {t : ℝ} (ht : t < 1 / 2) :
    csfCircleL2Form t = curveL2BilinForm (isClosedRegularCurve_csfCircleCurve ht) := by
  ext u v
  rw [csfCircleL2Form_def, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    curveL2BilinForm_apply, curveL2BilinForm_apply, curveL2Inner_def, curveL2Inner_def,
    csfCircleCurve_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [curveSpeed_closedCircleCurve one_pos ρ,
    curveSpeed_closedCircleCurve (csfCircleRadius_pos ht) ρ]; ring

private lemma curveL2Inner_const_left (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (φ : ℝ → ℝ) :
    curveL2Inner γ (Function.const ℝ c) φ = c * curveIntegralDs γ φ := by
  rw [curveL2Inner_def, curveIntegralDs_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ρ _ ↦ by simp only [Function.const_apply]; ring

private lemma curveL2Inner_const_of_speed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hsp : ∀ ρ, curveSpeed γ ρ = s) (a b : ℝ) :
    curveL2Inner γ (Function.const ℝ a) (Function.const ℝ b) = s * a * b := by
  rw [curveL2Inner_def]
  have hc : (fun ρ ↦ Function.const ℝ a ρ * Function.const ℝ b ρ * curveSpeed γ ρ) =
      fun _ ↦ a * b * s := funext fun ρ ↦ by simp only [Function.const_apply, hsp ρ]
  rw [hc]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

private lemma meshDirichletEnergy_one_of_speed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hsp : ∀ ρ, curveSpeed γ ρ = s) : meshDirichletEnergy (fun _ ↦ 1) γ = s ^ 2 / 2 := by
  rw [meshDirichletEnergy_def]
  have hc : (fun ρ ↦ 1 * curveSpeed γ ρ ^ 2) = fun _ ↦ s ^ 2 :=
    funext fun ρ ↦ by rw [one_mul, hsp]
  rw [hc]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

/-- Concrete smooth shrinking-circle instantiation on `C(ℝ, ℝ)` (`periodicContinuousSubmodule`,
`curveL2BilinForm`) over $[0, 1/2)$ with $K = 0$, $E_{\mathrm{geom}} = L$, $w = 1$, and
$C_{\mathrm{g}} = C_{\mathrm{m}} = 1$, exhibiting strict dissipation
$\frac{\mathrm{d}}{\mathrm{d}t} r_{\mathrm{g}}(t)^2 = -2\pi / \sqrt{1 - 2t} < 0$. -/
theorem isContinuousDualSAVOn_csfCircle :
    let Sg := fun t ↦ savScalar curveLength 1 (csfCircleCurve t)
    let Sm := fun t ↦ savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (csfCircleCurve t)
    let rm := fun _ : ℝ ↦ Sm 0; let wg := fun t ↦ ContinuousMap.const ℝ (-(csfCircleRadius t)⁻¹)
    let Vν := fun t ↦ ContinuousMap.const ℝ (csfCircleRadius t)⁻¹
    IsContinuousDualSAVInitial csfCircleCurve (closedCircleCurve 1) Sg Sm Sg rm ∧
      IsContinuousDualSAVOn (fun _ ↦ periodicContinuousSubmodule)
        (fun _ ↦ periodicContinuousSubmodule) csfCircleL2Form csfCircleL2Form csfCircleL2Form
        Sg Sm wg 0 Fin.elim0 (fun _ ↦ Fin.elim0) Vν 0 Sg rm Fin.elim0 (Set.Ico 0 (1 / 2)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
        IsPosDefOn (csfCircleL2Form t) periodicContinuousSubmodule ∧ 0 < Sg t ∧
          HasDerivAt (fun s ↦ Sg s ^ 2) (-2 * Real.pi / Real.sqrt (1 - 2 * t)) t ∧
          -2 * Real.pi / Real.sqrt (1 - 2 * t) < 0) := by
  intro Sg Sm rm wg Vν
  have hsav_at : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), 0 < Sg t ∧ 0 < Sm t ∧
      IsContinuousDualSAVAt (fun _ ↦ periodicContinuousSubmodule)
        (fun _ ↦ periodicContinuousSubmodule) csfCircleL2Form csfCircleL2Form csfCircleL2Form
        Sg Sm wg 0 Fin.elim0 (fun _ ↦ Fin.elim0) Vν 0 Sg rm Fin.elim0 t := by
    intro t ht
    have hR : 0 < csfCircleRadius t := csfCircleRadius_pos ht.2
    have hL_pos : 0 < curveLength (csfCircleCurve t) + 1 := by
      rw [csfCircleCurve_def t, curveLength_closedCircleCurve hR]; positivity
    have hM_pos : 0 < meshDirichletEnergy (fun _ ↦ 1) (csfCircleCurve t) + 1 := by
      rw [csfCircleCurve_def t,
        meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR)]; positivity
    have hSg_pos : 0 < Sg t := savScalar_pos hL_pos
    refine ⟨hSg_pos, savScalar_pos hM_pos, isContinuousDualSAVAt_iff.mpr
      ⟨(mem_periodicContinuousSubmodule_iff _).mpr fun _ ↦ rfl, Submodule.zero_mem _,
        ?_, ?_, fun _ _ ↦ by simp, ?_, fun i ↦ Fin.elim0 i⟩⟩
    · intro φν _
      rw [div_self hSg_pos.ne', Fin.sum_univ_zero, sub_zero,
        csfCircleL2Form_eq_curveL2BilinForm ht.2, curveL2BilinForm_apply, curveL2BilinForm_apply]
      dsimp only [Vν, wg]; rw [ContinuousMap.coe_const, ContinuousMap.coe_const,
        curveL2Inner_const_left, curveL2Inner_const_left]; ring
    · have hL_ev : (fun s ↦ curveLength (csfCircleCurve s)) =ᶠ[𝓝 t]
          fun s ↦ 2 * Real.pi * csfCircleRadius s := by
        filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
        rw [csfCircleCurve_def s, curveLength_closedCircleCurve (csfCircleRadius_pos hs)]
      have hL_d : HasDerivAt (fun s ↦ curveLength (csfCircleCurve s))
          (-2 * Real.pi * (csfCircleRadius t)⁻¹) t := HasDerivAt.congr_of_eventuallyEq
        (by convert (hasDerivAt_csfCircleRadius ht.2).const_mul (2 * Real.pi) using 1; ring) hL_ev
      have hl2 : csfCircleL2Form t (wg t) (Vν t) = -2 * Real.pi * (csfCircleRadius t)⁻¹ := by
        rw [csfCircleL2Form_eq_curveL2BilinForm ht.2, curveL2BilinForm_apply, csfCircleCurve_def t]
        dsimp only [wg, Vν]; rw [ContinuousMap.coe_const, ContinuousMap.coe_const,
          curveL2Inner_const_of_speed (curveSpeed_closedCircleCurve hR)]; field_simp [hR.ne']
      convert hasDerivAt_savScalar hL_d hL_pos using 1; rw [Fin.sum_univ_zero, add_zero, hl2]; ring
    · simp only [Pi.zero_apply, map_zero, mul_zero]; exact hasDerivAt_const t (Sm 0)
  refine ⟨isContinuousDualSAVInitial_iff.mpr ⟨by ext ρ i; simp, rfl, rfl⟩,
    isContinuousDualSAVOn_iff.mpr hsav_at, fun t ht ↦ ?_⟩
  rcases hsav_at t ht with ⟨hSg_pos, hSm_pos, hsav_t⟩
  have hR : 0 < csfCircleRadius t := csfCircleRadius_pos ht.2
  have hpd : IsPosDefOn (csfCircleL2Form t) periodicContinuousSubmodule :=
    csfCircleL2Form_eq_curveL2BilinForm ht.2 ▸
      isPosDefOn_curveL2BilinForm (isClosedRegularCurve_csfCircleCurve ht.2)
  rcases continuous_orthogonal_sav_dissipation hpd hpd hSg_pos hSm_pos hSg_pos.ne' hsav_t with
    ⟨hdg, _, _, _, hltg, _⟩
  have hVν_ne : Vν t ≠ 0 := fun h0 ↦
    (inv_pos.mpr hR).ne' (by simpa [Vν] using DFunLike.congr_fun h0 0)
  have hG_val : -csfCircleL2Form t (Vν t) (Vν t) = -2 * Real.pi / Real.sqrt (1 - 2 * t) := by
    rw [csfCircleL2Form_eq_curveL2BilinForm ht.2, curveL2BilinForm_apply, csfCircleCurve_def t]
    dsimp only [Vν]; rw [ContinuousMap.coe_const,
      curveL2Inner_const_of_speed (curveSpeed_closedCircleCurve hR)]
    have hR_ne : csfCircleRadius t ≠ 0 := hR.ne'
    rw [show -(2 * Real.pi * csfCircleRadius t * (csfCircleRadius t)⁻¹ * (csfCircleRadius t)⁻¹) =
      -2 * Real.pi / csfCircleRadius t by field_simp [hR_ne], csfCircleRadius_def]
  rw [hG_val] at hdg; exact ⟨hpd, hSg_pos, hdg, hG_val ▸ hltg hVν_ne⟩

/-- Strict separation $r_{\mathrm{m}}(t) = S_{\mathrm{m}}(\bm{\gamma}(0)) \neq
S_{\mathrm{m}}(\bm{\gamma}_{\mathrm{csf}}(t))$ on $(0, 1/2)$ along the shrinking circle. -/
theorem csfCircle_virtualMeshSAV_ne_meshSAV {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (csfCircleCurve 0) ≠
      savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (csfCircleCurve t) := by
  intro heq
  have hR : 0 < csfCircleRadius t := csfCircleRadius_pos ht
  have hR0 : 0 < csfCircleRadius 0 := by simp [csfCircleRadius_zero]
  have hp0 : 0 ≤ meshDirichletEnergy (fun _ ↦ 1) (closedCircleCurve (csfCircleRadius 0)) + 1 := by
    rw [meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR0)]; positivity
  have hpt : 0 ≤ meshDirichletEnergy (fun _ ↦ 1) (closedCircleCurve (csfCircleRadius t)) + 1 := by
    rw [meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR)]; positivity
  have hsq0 : savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (csfCircleCurve 0) ^ 2 =
      (2 * Real.pi * 1) ^ 2 / 2 + 1 := by
    rw [csfCircleCurve_def 0, sq_savScalar hp0,
      meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR0), csfCircleRadius_zero]
  have hsqt : savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (csfCircleCurve t) ^ 2 =
      4 * Real.pi ^ 2 * (1 - 2 * t) / 2 + 1 := by
    rw [csfCircleCurve_def t, sq_savScalar hpt,
      meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR), csfCircleRadius_def]
    rw [show (2 * Real.pi * Real.sqrt (1 - 2 * t)) ^ 2 =
      4 * Real.pi ^ 2 * Real.sqrt (1 - 2 * t) ^ 2 by ring, Real.sq_sqrt (by linarith)]
  rw [heq] at hsq0; nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Signed enclosed area $A(\bm{\gamma}) = \frac{1}{2} \int_0^1
(\gamma_1(\rho)\gamma_2'(\rho) - \gamma_2(\rho)\gamma_1'(\rho))\,\mathrm{d}\rho$ of a `1`-periodic
planar curve. -/
noncomputable def curveEnclosedArea (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..1, EuclideanGeometry.planarCross (γ ρ) (deriv γ ρ)

/-- Definitional unfolding of `curveEnclosedArea`. -/
theorem curveEnclosedArea_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveEnclosedArea γ =
      (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..1, EuclideanGeometry.planarCross (γ ρ) (deriv γ ρ) := by rfl

/-- Enclosed area $A(\bm{\gamma}) = \pi R^2$ of any tangentially shifted circle
$\rho \mapsto \bm{\gamma}_R(\rho + \varphi)$. -/
theorem curveEnclosedArea_closedCircleCurve_shift (R φ : ℝ) :
    curveEnclosedArea (fun ρ ↦ closedCircleCurve R (ρ + φ)) = Real.pi * R ^ 2 := by
  rw [curveEnclosedArea_def]
  have hcongr : (fun ρ ↦ EuclideanGeometry.planarCross (closedCircleCurve R (ρ + φ))
      (deriv (fun s ↦ closedCircleCurve R (s + φ)) ρ)) = fun _ ↦ 2 * Real.pi * R ^ 2 := by
    ext ρ
    rw [deriv_comp_add_const (closedCircleCurve R) φ ρ,
      (hasDerivAt_closedCircleCurve R (ρ + φ)).deriv, closedCircleCurve_def,
      EuclideanGeometry.planarCross_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * Real.pi * R ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * (ρ + φ))
  rw [hcongr]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

private noncomputable def apcsfShift (R₀ t : ℝ) : ℝ :=
  let S₀ := savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (closedCircleCurve R₀)
  (S₀ ^ 2 / (2 * Real.pi ^ 2 * R₀ ^ 2)) * (Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t) - 1)

/-- Smooth closed planar curve $\bm{\gamma}_{\mathrm{ap}}(t, \rho) =
\bm{\gamma}_{R_0}(\rho + \alpha(t))$ evolving by active tangential redistribution while conserving
enclosed area $\pi R_0^2$. -/
noncomputable def apcsfCircleCurve (R₀ t : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun ρ ↦ closedCircleCurve R₀ (ρ + apcsfShift R₀ t)

/-- Definitional unfolding of `apcsfCircleCurve`. -/
theorem apcsfCircleCurve_def (R₀ t : ℝ) :
    apcsfCircleCurve R₀ t = fun ρ ↦
      let S₀ := savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (closedCircleCurve R₀)
      closedCircleCurve R₀ (ρ + (S₀ ^ 2 / (2 * Real.pi ^ 2 * R₀ ^ 2)) *
        (Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t) - 1)) := by rfl

/-- Evaluation of `apcsfCircleCurve` at `t = 0`. -/
@[simp]
theorem apcsfCircleCurve_zero (R₀ : ℝ) : apcsfCircleCurve R₀ 0 = closedCircleCurve R₀ := by
  ext ρ i; simp [apcsfCircleCurve_def]

private lemma deriv_apcsfCircleCurve (R₀ t ρ : ℝ) :
    deriv (apcsfCircleCurve R₀ t) ρ = deriv (closedCircleCurve R₀) (ρ + apcsfShift R₀ t) :=
  deriv_comp_add_const (closedCircleCurve R₀) (apcsfShift R₀ t) ρ

/-- Regularity of `apcsfCircleCurve R₀ t` for every $t \in \mathbb{R}$ when $R_0 > 0$. -/
theorem isClosedRegularCurve_apcsfCircleCurve {R₀ : ℝ} (hR₀ : 0 < R₀) (t : ℝ) :
    IsClosedRegularCurve (apcsfCircleCurve R₀ t) := by
  rw [isClosedRegularCurve_iff]
  refine ⟨fun ρ ↦ ?_, (contDiff_closedCircleCurve R₀).comp (contDiff_id.add contDiff_const),
    fun ρ ↦ ?_⟩
  · simp only [apcsfCircleCurve_def]; convert periodic_closedCircleCurve R₀ _ using 2; ring
  · rw [deriv_apcsfCircleCurve R₀ t ρ]
    exact (isClosedRegularCurve_closedCircleCurve hR₀).deriv_ne_zero _

private lemma curveSpeed_apcsfCircleCurve {R₀ : ℝ} (hR₀ : 0 < R₀) (t ρ : ℝ) :
    curveSpeed (apcsfCircleCurve R₀ t) ρ = 2 * Real.pi * R₀ := by
  rw [curveSpeed_def, deriv_apcsfCircleCurve R₀ t ρ, ← curveSpeed_def,
    curveSpeed_closedCircleCurve hR₀]

/-- Pointwise purely tangential velocity $\partial_t \bm{\gamma}_{\mathrm{ap}}(t, \rho) =
V_\tau(t)\,\bm{\tau}(\rho)$ of `apcsfCircleCurve R₀` for $R_0 > 0$. -/
theorem hasDerivAt_apcsfCircleCurve_time {R₀ : ℝ} (hR₀ : 0 < R₀) (t ρ : ℝ) :
    let S₀ := savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (closedCircleCurve R₀)
    HasDerivAt (fun s ↦ apcsfCircleCurve R₀ s ρ)
      ((-Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t)) •
        EuclideanGeometry.planarUnitTangent (apcsfCircleCurve R₀ t) ρ) t := by
  intro S₀
  have hS₀_pos : 0 < S₀ := savScalar_pos (by
    rw [meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR₀)]; positivity)
  have hshift : HasDerivAt (fun s ↦ ρ + apcsfShift R₀ s)
      (-(Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t) / (2 * Real.pi * R₀))) t := by
    have hexp := (((Real.hasDerivAt_exp (-(Real.pi * R₀ / S₀ ^ 2) * t)).comp t
      ((hasDerivAt_id' t).const_mul (-(Real.pi * R₀ / S₀ ^ 2)))).sub_const 1).const_mul
      (S₀ ^ 2 / (2 * Real.pi ^ 2 * R₀ ^ 2))
    convert (hasDerivAt_const t ρ).add hexp using 1
    · rfl
    · have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'; have hR₀_ne : R₀ ≠ 0 := hR₀.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hS₀_ne, hR₀_ne, hpi_ne]; ring
  convert (hasDerivAt_closedCircleCurve R₀ (ρ + apcsfShift R₀ t)).scomp t hshift using 1
  · rfl
  · rw [EuclideanGeometry.planarUnitTangent_def, deriv_apcsfCircleCurve R₀ t ρ, ← curveSpeed_def,
      curveSpeed_closedCircleCurve hR₀, (hasDerivAt_closedCircleCurve R₀ _).deriv, smul_smul]
    congr 1; have h2piR : 2 * Real.pi * R₀ ≠ 0 := by positivity
    field_simp [h2piR]

/-- Constrained single-multiplier ($K = 1$) planar circle evolution conserving enclosed area
$C_1(\bm{\gamma}(t)) = A(\bm{\gamma}(t)) - \pi R_0^2 = 0$ with $g_1 = -1$, nonzero Lagrange
multiplier $\lambda_1 = -R_0^{-1} \neq 0$, and active tangential velocity $V_\tau(t) \neq 0$. -/
theorem isContinuousDualSAVOn_apcsfCircle {R₀ : ℝ} (hR₀ : 0 < R₀) :
    let hreg := isClosedRegularCurve_apcsfCircleCurve hR₀
    let L2 := fun t ↦ curveL2BilinForm (hreg t)
    let S₀ := savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (closedCircleCurve R₀)
    let Sg := fun t ↦ savScalar curveLength 1 (apcsfCircleCurve R₀ t)
    let Sm := fun t ↦ savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 (apcsfCircleCurve R₀ t)
    let rm := fun t ↦ S₀ * Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t)
    let wg := fun _ : ℝ ↦ ContinuousMap.const ℝ (-R₀⁻¹)
    let wm := fun _ : ℝ ↦ ContinuousMap.const ℝ (1 : ℝ)
    let Vτ := fun t ↦ ContinuousMap.const ℝ (-Real.exp (-(Real.pi * R₀ / S₀ ^ 2) * t))
    let g : Fin 1 → ℝ → C(ℝ, ℝ) := fun _ _ ↦ ContinuousMap.const ℝ (-1 : ℝ)
    let C : ℝ → Fin 1 → ℝ := fun t _ ↦ curveEnclosedArea (apcsfCircleCurve R₀ t) - Real.pi * R₀ ^ 2
    let lam : Fin 1 → ℝ → ℝ := fun _ _ ↦ -R₀⁻¹
    IsContinuousDualSAVInitial (apcsfCircleCurve R₀) (closedCircleCurve R₀) Sg Sm Sg rm ∧
      IsContinuousDualSAVOn (fun _ ↦ periodicContinuousSubmodule)
        (fun _ ↦ periodicContinuousSubmodule) L2 L2 L2 Sg Sm wg wm g C 0 Vτ Sg rm lam Set.univ ∧
      (∀ t : ℝ, lam 0 t ≠ 0 ∧ Vτ t ≠ 0 ∧ C t 0 = 0 ∧
        HasDerivAt (fun s ↦ rm s ^ 2) (-L2 t (Vτ t) (Vτ t)) t ∧ -L2 t (Vτ t) (Vτ t) < 0) := by
  intro hreg L2 S₀ Sg Sm rm wg wm Vτ g C lam
  have hL_eq : ∀ t : ℝ, curveLength (apcsfCircleCurve R₀ t) = 2 * Real.pi * R₀ := fun t ↦ by
    rw [curveLength_def]; simp [curveSpeed_apcsfCircleCurve hR₀ t]
  have hM_eq : ∀ t : ℝ, meshDirichletEnergy (fun _ ↦ 1) (apcsfCircleCurve R₀ t) =
      meshDirichletEnergy (fun _ ↦ 1) (closedCircleCurve R₀) := fun t ↦ by
    rw [meshDirichletEnergy_one_of_speed (curveSpeed_apcsfCircleCurve hR₀ t),
      meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR₀)]
  have hSg_pos : ∀ t : ℝ, 0 < Sg t := fun t ↦ savScalar_pos (by rw [hL_eq t]; positivity)
  have hS₀_pos : 0 < S₀ := savScalar_pos (by
    rw [meshDirichletEnergy_one_of_speed (curveSpeed_closedCircleCurve hR₀)]; positivity)
  have hSm_eq : ∀ t : ℝ, Sm t = S₀ := fun t ↦ by
    dsimp only [Sm, S₀]; rw [savScalar_def, savScalar_def, hM_eq t]
  have hC_zero : ∀ t : ℝ, C t 0 = 0 := fun t ↦ by
    dsimp only [C]; rw [apcsfCircleCurve_def, curveEnclosedArea_closedCircleCurve_shift, sub_self]
  have hsav_at : ∀ t ∈ (Set.univ : Set ℝ), 0 < Sg t ∧ 0 < Sm t ∧
      IsContinuousDualSAVAt (fun _ ↦ periodicContinuousSubmodule)
        (fun _ ↦ periodicContinuousSubmodule) L2 L2 L2 Sg Sm wg wm g C 0 Vτ Sg rm lam t := by
    intro t _
    refine ⟨hSg_pos t, hSm_eq t ▸ hS₀_pos, isContinuousDualSAVAt_iff.mpr
      ⟨Submodule.zero_mem _, (mem_periodicContinuousSubmodule_iff _).mpr fun _ ↦ rfl,
        ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro φν _
      rw [div_self (hSg_pos t).ne', Fin.sum_univ_one]
      simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply, L2, curveL2BilinForm_apply]
      dsimp only [wg, g, lam]; rw [ContinuousMap.coe_const, ContinuousMap.coe_const,
        curveL2Inner_const_left, curveL2Inner_const_left]; ring
    · have hSg_c : Sg = fun _ ↦ Real.sqrt (2 * Real.pi * R₀ + 1) := by
        ext s; dsimp only [Sg]; rw [savScalar_def, hL_eq s]
      rw [Fin.sum_univ_one]; simp only [Pi.zero_apply, map_zero, mul_zero, add_zero]
      rw [hSg_c]; exact hasDerivAt_const t _
    · intro φτ _
      rw [hSm_eq t]; simp only [L2, curveL2BilinForm_apply]
      dsimp only [Vτ, wm, rm]; rw [ContinuousMap.coe_const, ContinuousMap.coe_const,
        curveL2Inner_const_left, curveL2Inner_const_left]
      have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'; field_simp [hS₀_ne]
    · have hexp := ((Real.hasDerivAt_exp (-(Real.pi * R₀ / S₀ ^ 2) * t)).comp t
        ((hasDerivAt_id' t).const_mul (-(Real.pi * R₀ / S₀ ^ 2)))).const_mul S₀
      convert hexp using 1
      · rfl
      · rw [hSm_eq t]; simp only [L2, curveL2BilinForm_apply]
        dsimp only [wm, Vτ]; rw [ContinuousMap.coe_const, ContinuousMap.coe_const,
          curveL2Inner_const_of_speed (curveSpeed_apcsfCircleCurve hR₀ t)]
        have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'; field_simp [hS₀_ne]
    · intro i; fin_cases i
      simp only [Pi.zero_apply, map_zero, and_true]
      rw [show (fun s ↦ C s 0) = fun _ ↦ 0 from funext hC_zero]; exact hasDerivAt_const t 0
  refine ⟨isContinuousDualSAVInitial_iff.mpr
      ⟨apcsfCircleCurve_zero R₀, rfl, by simp [rm, hSm_eq 0]⟩,
    isContinuousDualSAVOn_iff.mpr hsav_at, fun t ↦ ?_⟩
  rcases hsav_at t trivial with ⟨hSg_t, hSm_t, hsav_t⟩
  have hpd := isPosDefOn_curveL2BilinForm (hreg t)
  rcases continuous_orthogonal_sav_dissipation hpd hpd hSg_t hSm_t hSg_t.ne' hsav_t with
    ⟨_, _, hdm, _, _, hltm⟩
  have hvτ_ne : Vτ t ≠ 0 := fun h0 ↦ by simpa [Vτ] using DFunLike.congr_fun h0 0
  exact ⟨neg_ne_zero.mpr (inv_ne_zero hR₀.ne'), hvτ_ne, hC_zero t, hdm, hltm hvτ_ne⟩

end Papers.arxiv_2605_11721
