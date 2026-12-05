module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint
public import Papers.arxiv_2605_17664.DepthOne
public import Papers.arxiv_2605_17664.GeneralDepth

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Navier–Stokes Specialization and Mixed FEM Pressure Recovery

Discrete Navier–Stokes specialization of the constrained `AAg(m)` convergence theory on
inf–sup stable mixed finite-element spaces `(Xh, Qh)` and their discretely divergence-free
velocity subspaces `Vh := divFreeVelocitySubmodule Xh Qh`, together with mixed Oseen–Picard
and steady Navier–Stokes velocity–pressure recovery and stability bounds under
`IsGradBabuskaBrezziWith`, all proved under standard Lean axioms.

## Main declarations

- **Discretely divergence-free mixed FEM subspace & `AAg(m)` convergence**:
  `divFreeVelocitySubmodule`, `divFreeVelocitySubmodule_def`, `mem_divFreeVelocitySubmodule_iff`,
  `divFreeVelocitySubmodule_le`, `divFreeVelocityInclusion`, `divFreeVelocityInclusion_def`,
  `divFreeVelocityInclusion_apply`, `divFreeVelocityInclusion_mem_discretelyDivFree`,
  `mem_divFreeVelocitySubmodule_of_mem_discretelyDivFree`,
  `finiteDimensional_divFreeVelocitySubmodule`,
  `formNorm_galerkinGradForm_divFreeVelocityInclusion`,
  `dualFormNorm_divFree_le`, `oseenKappa_divFree_le`, `exists_galerkinTemamBound`,
  `galerkinTemamForm_divFree_le`, `exists_isAAgConsDualTrajectory_divFreeOseen`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_depth_one_le`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min_effectiveDepth`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min_of_le`.
- **Mixed FEM pressure recovery & stability**:
  `existsUnique_pressure_divFreeOseenPicardMap`, `existsUnique_mixedSteadyNS_of_kappa_lt_one`,
  `mixedSteadyNS_bounds_of_sol`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`):
  - Section 2 (line 224): discretely divergence-free subspace `V_h` from an inf–sup stable
    mixed finite-element pair `(X_h, Q_h)` with skew-symmetric Temam convection `b^*`.
  - Section 3 (Theorems 3.1, 3.3, and Remark 3.2): specialized to `divFreeVelocitySubmodule Xh Qh`,
    together with mixed velocity–pressure recovery under the discrete inf–sup condition.

## Formalization Notes

None in Section 2 (line 224, definition of `V_h`); the discrete specializations of Theorems 3.1
and 3.3 carry forward the repaired trilinear factor `M` and explicit weight bound
`∀ j, |α k j| ≤ αBar` from Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open Bornology TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Module-local normed-group instance shortcut on `SobolevH10Vec Ω`. -/
local instance instDNSNormedAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Module-local inner-product instance shortcut on `SobolevH10Vec Ω`. -/
local instance instDNSInnerProductSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Module-local normed-space instance shortcut on `SobolevH10Vec Ω`. -/
local instance instDNSNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Module-local additive-group instance shortcut on `SobolevH10Vec Ω`. -/
local instance instDNSAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Module-local module instance shortcut on `SobolevH10Vec Ω`. -/
local instance instDNSModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

/-! ### Mixed FEM discretely divergence-free subspace and AAg convergence -/

section DiscretelyDivFreeMixedFEM

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Discretely divergence-free velocity subspace `V_h = {v ∈ X_h | ∀ q ∈ Q_h, ⟪div v, q⟫ = 0}`
embedded directly as a submodule of `SobolevH10Vec Ω`. -/
def divFreeVelocitySubmodule (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) : Submodule ℝ (SobolevH10Vec Ω) :=
  (discretelyDivFreeSubmodule Xh Qh).map Xh.subtype

/-- Explicit formula unfolding `divFreeVelocitySubmodule`. -/
theorem divFreeVelocitySubmodule_def (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    divFreeVelocitySubmodule Xh Qh = (discretelyDivFreeSubmodule Xh Qh).map Xh.subtype := by
  rfl

/-- Membership characterization for `divFreeVelocitySubmodule`. -/
@[simp, grind =]
theorem mem_divFreeVelocitySubmodule_iff (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (v : SobolevH10Vec Ω) :
    v ∈ divFreeVelocitySubmodule Xh Qh ↔
      v ∈ Xh ∧ ∀ q ∈ Qh, ⟪sobolevDivH10L v, q.1⟫_ℝ = 0 := by
  rw [divFreeVelocitySubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, (mem_discretelyDivFreeSubmodule_iff Xh Qh w).mp hw⟩
  · rintro ⟨hv, hdiv⟩
    exact ⟨⟨v, hv⟩, (mem_discretelyDivFreeSubmodule_iff Xh Qh ⟨v, hv⟩).mpr hdiv, rfl⟩

/-- Submodule inclusion `divFreeVelocitySubmodule Xh Qh ≤ Xh`. -/
theorem divFreeVelocitySubmodule_le (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    divFreeVelocitySubmodule Xh Qh ≤ Xh := fun v hv ↦
  ((mem_divFreeVelocitySubmodule_iff Xh Qh v).mp hv).1

/-- Canonical linear embedding `divFreeVelocitySubmodule Xh Qh →ₗ[ℝ] Xh`. -/
def divFreeVelocityInclusion (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    divFreeVelocitySubmodule Xh Qh →ₗ[ℝ] Xh :=
  Submodule.inclusion (divFreeVelocitySubmodule_le Xh Qh)

/-- Explicit formula unfolding `divFreeVelocityInclusion`. -/
theorem divFreeVelocityInclusion_def (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    divFreeVelocityInclusion Xh Qh = Submodule.inclusion (divFreeVelocitySubmodule_le Xh Qh) := by
  rfl

/-- Coercion preservation of `divFreeVelocityInclusion`. -/
@[simp, grind =]
theorem divFreeVelocityInclusion_apply (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (v : divFreeVelocitySubmodule Xh Qh) :
    (divFreeVelocityInclusion Xh Qh v).1 = v.1 := by
  rfl

/-- Every element of `divFreeVelocitySubmodule Xh Qh` maps into `discretelyDivFreeSubmodule Xh Qh`.
-/
theorem divFreeVelocityInclusion_mem_discretelyDivFree (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (v : divFreeVelocitySubmodule Xh Qh) :
    divFreeVelocityInclusion Xh Qh v ∈ discretelyDivFreeSubmodule Xh Qh :=
  (mem_discretelyDivFreeSubmodule_iff Xh Qh _).mpr
    ((mem_divFreeVelocitySubmodule_iff Xh Qh v.1).mp v.2).2

/-- Any vector in `discretelyDivFreeSubmodule Xh Qh` lies in `divFreeVelocitySubmodule Xh Qh`. -/
theorem mem_divFreeVelocitySubmodule_of_mem_discretelyDivFree
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)} {v : Xh}
    (hv : v ∈ discretelyDivFreeSubmodule Xh Qh) :
    v.1 ∈ divFreeVelocitySubmodule Xh Qh :=
  (mem_divFreeVelocitySubmodule_iff Xh Qh v.1).mpr
    ⟨v.2, (mem_discretelyDivFreeSubmodule_iff Xh Qh v).mp hv⟩

/-- Finite-dimensionality of `divFreeVelocitySubmodule Xh Qh` inherited from `Xh`. -/
instance finiteDimensional_divFreeVelocitySubmodule (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) [FiniteDimensional ℝ Xh] :
    FiniteDimensional ℝ (divFreeVelocitySubmodule Xh Qh) :=
  Submodule.finiteDimensional_of_le (divFreeVelocitySubmodule_le Xh Qh)

/-- `divFreeVelocityInclusion` preserves the Galerkin gradient form norm. -/
theorem formNorm_galerkinGradForm_divFreeVelocityInclusion (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (v : divFreeVelocitySubmodule Xh Qh) :
    formNorm (galerkinGradForm Xh) (divFreeVelocityInclusion Xh Qh v) =
      formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) v := by
  rw [formNorm_galerkinGradForm_eq, formNorm_galerkinGradForm_eq, divFreeVelocityInclusion_apply]

/-- Restriction monotonicity of the dual norm from `Xh` to `divFreeVelocitySubmodule Xh Qh`. -/
theorem dualFormNorm_divFree_le (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} [FiniteDimensional ℝ Xh]
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (f : Xh →ₗ[ℝ] ℝ) :
    dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (f.comp (divFreeVelocityInclusion Xh Qh)) ≤
      dualFormNorm (galerkinGradForm Xh) f := by
  refine dualFormNorm_le_of_forall_le (dualFormNorm_nonneg _ _) fun v ↦ ?_
  have h := abs_apply_le_dualFormNorm_mul_of_finiteDimensional
    (isInnerProductForm_galerkinGradForm hb Xh) f (divFreeVelocityInclusion Xh Qh v)
  simpa only [LinearMap.comp_apply, formNorm_galerkinGradForm_divFreeVelocityInclusion] using h

/-- Monotonicity of `oseenKappa` under restriction from `Xh` to `divFreeVelocitySubmodule Xh Qh`.
-/
theorem oseenKappa_divFree_le (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} [FiniteDimensional ℝ Xh]
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) {M ν : ℝ} (hM : 0 ≤ M) (f : Xh →ₗ[ℝ] ℝ) :
    oseenKappa M ν
        (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
          (f.comp (divFreeVelocityInclusion Xh Qh))) ≤
      oseenKappa M ν (dualFormNorm (galerkinGradForm Xh) f) := by
  rw [oseenKappa_def, oseenKappa_def]
  exact mul_le_mul_of_nonneg_left (dualFormNorm_divFree_le hb Qh f) (by positivity)

/-- Uniform Temam trilinear bound on ANY velocity subspace `Vh ≤ H¹₀(Ω; ℝ^d)` (`1 ≤ d ≤ 3`) on a
bounded open set `Ω`. -/
theorem exists_galerkinTemamBound (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    ∃ M > 0, ∀ x y z : Vh,
      |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
        M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
          formNorm (galerkinGradForm Vh) z := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  obtain ⟨M, hM_pos, _, hM⟩ := exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp
  refine ⟨M, hM_pos, fun x y z ↦ ?_⟩
  simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq] using hM x.1 y.1 z.1

/-- Restriction of a Temam trilinear bound from `Xh` to `divFreeVelocitySubmodule Xh Qh`. -/
theorem galerkinTemamForm_divFree_le (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {Xh : Submodule ℝ (SobolevH10Vec Ω)}
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) {M : ℝ}
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (x y z : divFreeVelocitySubmodule Xh Qh) :
    |galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) x y z| ≤
      M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) x *
        formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) y *
        formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) z := by
  simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq,
    divFreeVelocityInclusion_apply] using
    hbBound (divFreeVelocityInclusion Xh Qh x) (divFreeVelocityInclusion Xh Qh y)
      (divFreeVelocityInclusion Xh Qh z)

private theorem galerkinOseenPicardMap_fun_eq
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] {ν : ℝ} (hν : 0 < ν)
    (f : Vh →ₗ[ℝ] ℝ) :
    galerkinOseenPicardMap hb hd1 hd3 Vh hν f =
      oseenPicardMap (isInnerProductForm_galerkinGradForm hb Vh) hν
        (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f :=
  funext (galerkinOseenPicardMap_def hb hd1 hd3 Vh hν f)

section DivFreeAAgConvergence

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
  [FiniteDimensional ℝ Xh]

private theorem isAAgConsDualTrajectory_divFreeOseen_to_oseen
    {ν : ℝ} (hν : 0 < ν) (f : Xh →ₗ[ℝ] ℝ) {m : ℕ}
    {u : ℕ → divFreeVelocitySubmodule Xh Qh}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      m u α) :
    IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (oseenPicardMap
        (isInnerProductForm_galerkinGradForm hb (divFreeVelocitySubmodule Xh Qh)) hν
        (galerkinTemamForm_self_eq_zero hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh))
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      m u α := by
  rwa [← galerkinOseenPicardMap_fun_eq hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
    (f.comp (divFreeVelocityInclusion Xh Qh))]

/-- Unconditional existence of an infinite constrained `AAg(m)` trajectory in `dualFormNorm` for
the discrete Oseen–Picard operator `galerkinOseenPicardMap` on `divFreeVelocitySubmodule Xh Qh`.
-/
theorem exists_isAAgConsDualTrajectory_divFreeOseen {ν : ℝ} (hν : 0 < ν) (f : Xh →ₗ[ℝ] ℝ)
    (m : ℕ) (u₀ : divFreeVelocitySubmodule Xh Qh) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ), u 0 = u₀ ∧
      IsAAgConsDualTrajectory (galerkinGradForm Vh)
        (nsNonlinearResidual (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f_div)
        (galerkinOseenPicardMap hb hd1 hd3 Vh hν f_div) m u α := by
  intro Vh f_div
  rw [galerkinOseenPicardMap_fun_eq hb hd1 hd3 Vh hν f_div]
  exact exists_isAAgConsDualTrajectory_oseenPicardMap
    (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f_div m u₀

/-- Discrete depth-one (`m = 1`) convergence bound on `divFreeVelocitySubmodule Xh Qh` for
`galerkinOseenPicardMap` with skew-symmetric Temam convection. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_depth_one_le
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : divFreeVelocitySubmodule Xh Qh,
      |galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) x y z| ≤
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) x *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) y *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) z)
    {f : Xh →ₗ[ℝ] ℝ}
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1)
    {u : ℕ → divFreeVelocitySubmodule Xh Qh} {α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      1 u α)
    {k : ℕ} (hk : 1 < k) {αBar : ℝ} (hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let g := nsNonlinearResidual (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f_div
    let q := galerkinOseenPicardMap hb hd1 hd3 Vh hν f_div
    let κ := oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f_div)
    dualFormNorm (galerkinGradForm Vh) (g (u (k + 1))) ≤
        aagTheta (galerkinGradForm Vh) g q u 1 k (α k) * κ *
            dualFormNorm (galerkinGradForm Vh) (g (u k)) +
          2 * M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) *
            (dualFormNorm (galerkinGradForm Vh) (g (u k)) ^ 2 +
              dualFormNorm (galerkinGradForm Vh) (g (u (k - 1))) ^ 2) ∧
      dualFormNorm (galerkinGradForm Vh) (g (u (k + 1))) ≤
        aagGamma (galerkinGradForm Vh) g q u 1 k (α k) *
            dualFormNorm (galerkinGradForm Vh) (g (u k)) +
          2 * M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) *
            (dualFormNorm (galerkinGradForm Vh) (g (u k)) ^ 2 +
              dualFormNorm (galerkinGradForm Vh) (g (u (k - 1))) ^ 2) := by
  intro Vh f_div g q κ
  dsimp only [q]
  rw [galerkinOseenPicardMap_fun_eq hb hd1 hd3 Vh hν f_div]
  exact (isAAgConsDualTrajectory_divFreeOseen_to_oseen hb hd1 hd3 Xh Qh hν f
    hu).dualFormNorm_nsNonlinearResidual_depth_one_le
    (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound hκ hk hαBar

/-- Master discrete effective-depth convergence bound on `divFreeVelocitySubmodule Xh Qh` for
`galerkinOseenPicardMap`, valid for all `m k : ℕ` with `m_k = min k m`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min_effectiveDepth
    {ν M αBar : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : divFreeVelocitySubmodule Xh Qh,
      |galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) x y z| ≤
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) x *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) y *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) z)
    {f : Xh →ₗ[ℝ] ℝ}
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1)
    {m : ℕ} {u : ℕ → divFreeVelocitySubmodule Xh Qh}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      m u α)
    {k : ℕ} (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    let A := galerkinGradForm (divFreeVelocitySubmodule Xh Qh)
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let g := nsNonlinearResidual A (galerkinTemamForm hb hd1 hd3 _) ν f_div
    let q := galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν f_div
    let κ := oseenKappa M ν (dualFormNorm A f_div)
    dualFormNorm A (g (u (k + 1))) ≤
      min (aagTheta A g q u m k (α k) * κ) (aagGamma A g q u m k (α k)) *
          dualFormNorm A (g (u k)) +
        4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * κ ^ 2 /
          (ν ^ 2 * (1 - κ) ^ 2) * ∑ i ∈ Finset.range (min k m + 1),
            dualFormNorm A (g (u (k - i))) ^ 2 := by
  intro A f_div g q κ
  exact hu.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth
    (isInnerProductForm_galerkinGradForm hb _) hν hM (dualFormNorm_nonneg A f_div) hκ hbBound
    (abs_apply_le_dualFormNorm_mul_of_finiteDimensional
      (isInnerProductForm_galerkinGradForm hb _) f_div)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (fun v ↦ galerkinOseenPicardMap_spec hb hd1 hd3 _ hν f_div v) hαBar

/-- Discrete general-depth (`m < k`) convergence bound on `divFreeVelocitySubmodule Xh Qh` for
`galerkinOseenPicardMap`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min
    {ν M αBar : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : divFreeVelocitySubmodule Xh Qh,
      |galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) x y z| ≤
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) x *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) y *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) z)
    {f : Xh →ₗ[ℝ] ℝ}
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1)
    {m : ℕ} {u : ℕ → divFreeVelocitySubmodule Xh Qh}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      m u α)
    {k : ℕ} (hmk : m < k) (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let A := galerkinGradForm Vh
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let g := nsNonlinearResidual A (galerkinTemamForm hb hd1 hd3 Vh) ν f_div
    let q := galerkinOseenPicardMap hb hd1 hd3 Vh hν f_div
    let κ := oseenKappa M ν (dualFormNorm A f_div)
    dualFormNorm A (g (u (k + 1))) ≤
      min (aagTheta A g q u m k (α k) * κ) (aagGamma A g q u m k (α k)) *
          dualFormNorm A (g (u k)) +
        4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 * κ ^ 2 /
          (ν ^ 2 * (1 - κ) ^ 2) * ∑ i ∈ Finset.range (m + 1),
            dualFormNorm A (g (u (k - i))) ^ 2 := by
  intro Vh A f_div g q κ
  dsimp only [q]
  rw [galerkinOseenPicardMap_fun_eq hb hd1 hd3 Vh hν f_div]
  exact (isAAgConsDualTrajectory_divFreeOseen_to_oseen hb hd1 hd3 Xh Qh hν f
    hu).dualFormNorm_nsNonlinearResidual_le_min_oseenPicardMap
    (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound hκ hmk hαBar

/-- Discrete startup-regime (`k ≤ m`, effective depth `min k m = k`) convergence bound on
`divFreeVelocitySubmodule Xh Qh` for `galerkinOseenPicardMap`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_divFree_le_min_of_le
    {ν M αBar : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : divFreeVelocitySubmodule Xh Qh,
      |galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) x y z| ≤
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) x *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) y *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) z)
    {f : Xh →ₗ[ℝ] ℝ}
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1)
    {m : ℕ} {u : ℕ → divFreeVelocitySubmodule Xh Qh}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (nsNonlinearResidual (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      (galerkinOseenPicardMap hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
        (f.comp (divFreeVelocityInclusion Xh Qh)))
      m u α)
    {k : ℕ} (hkm : k ≤ m) (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let A := galerkinGradForm Vh
    let g := nsNonlinearResidual A (galerkinTemamForm hb hd1 hd3 Vh) ν f_div
    let q := galerkinOseenPicardMap hb hd1 hd3 Vh hν f_div
    let κ := oseenKappa M ν (dualFormNorm A f_div)
    dualFormNorm A (g (u (k + 1))) ≤
      min (aagTheta A g q u m k (α k) * κ) (aagGamma A g q u m k (α k)) *
          dualFormNorm A (g (u k)) +
        4 * M * (k + 1 : ℝ) * (k : ℝ) ^ 3 * αBar ^ 2 * κ ^ 2 /
          (ν ^ 2 * (1 - κ) ^ 2) * ∑ i ∈ Finset.range (k + 1),
            dualFormNorm A (g (u (k - i))) ^ 2 := by
  intro Vh f_div A g q κ
  have h := hu.dualFormNorm_nsNonlinearResidual_divFree_le_min_effectiveDepth hb hd1 hd3 Xh Qh
    hν hM hbBound hκ hαBar
  rwa [Nat.min_eq_left hkm] at h

end DivFreeAAgConvergence

section MixedPressureRecovery

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}

private def mixedResidual
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (ν : ℝ) (f : Xh →ₗ[ℝ] ℝ) (uPrev uNext : divFreeVelocitySubmodule Xh Qh) : Xh →ₗ[ℝ] ℝ :=
  f - ν • galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) -
    galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
      (divFreeVelocityInclusion Xh Qh uNext)

private theorem mixedResidual_apply (ν : ℝ) (f : Xh →ₗ[ℝ] ℝ)
    (uPrev uNext : divFreeVelocitySubmodule Xh Qh) (v : Xh) :
    mixedResidual hb hd1 hd3 ν f uPrev uNext v =
      f v - ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v -
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
          (divFreeVelocityInclusion Xh Qh uNext) v := by
  simp [mixedResidual]

private theorem babuskaBrezzi_dualNorm_mixedResidual_le
    {β ν : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (f : Xh →ₗ[ℝ] ℝ)
    {uPrev uNext : divFreeVelocitySubmodule Xh Qh} {p : Qh}
    (hp : ∀ v : Xh,
      ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
          (divFreeVelocityInclusion Xh Qh uNext) v -
        ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v) :
    β * ‖p‖ ≤ dualFormNorm (galerkinGradForm Xh) (mixedResidual hb hd1 hd3 ν f uPrev uNext) := by
  have hB_eq : ∀ v : Xh, -⟪sobolevDivH10L v.1, p.1.1⟫_ℝ =
      mixedResidual hb hd1 hd3 ν f uPrev uNext v := fun v ↦ by
    linarith only [hp v, mixedResidual_apply hb hd1 hd3 ν f uPrev uNext v]
  have hset :
      {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.1 ≤ 1 ∧
        r = |⟪sobolevDivH10L v.1, p.1.1⟫_ℝ|} =
      {r : ℝ | ∃ v : Xh, formNorm (galerkinGradForm Xh) v ≤ 1 ∧
        r = |mixedResidual hb hd1 hd3 ν f uPrev uNext v|} := by
    ext r
    exact exists_congr fun v ↦ and_congr
      (iff_of_eq (congrArg (· ≤ 1) (formNorm_galerkinGradForm_eq Xh v)).symm)
      (iff_of_eq (by rw [← hB_eq v, abs_neg]))
  rw [dualFormNorm_def, ← hset]
  exact ((isGradBabuskaBrezziWith_iff Xh Qh β).mp hBB).2 p

private theorem isOseenPicardStep_divFree_of_mixed
    {ν : ℝ} (f : Xh →ₗ[ℝ] ℝ) (uPrev uNext : divFreeVelocitySubmodule Xh Qh) {p : Qh}
    (h1 : ∀ v : Xh,
      ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
          (divFreeVelocityInclusion Xh Qh uNext) v -
        ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v) :
    IsOseenPicardStep (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uPrev uNext := by
  intro v_div
  have htest := h1 (divFreeVelocityInclusion Xh Qh v_div)
  have hdiv0 : ⟪sobolevDivH10L (divFreeVelocityInclusion Xh Qh v_div).1, p.1.1⟫_ℝ = 0 :=
    ((mem_divFreeVelocitySubmodule_iff Xh Qh v_div.1).mp v_div.2).2 p.1 p.2
  rw [hdiv0, sub_zero] at htest
  simpa only [galerkinGradForm_apply, galerkinTemamForm_apply, LinearMap.comp_apply,
    divFreeVelocityInclusion_apply] using htest

private theorem mixedResidual_eq_zero_of_step {ν : ℝ} (f : Xh →ₗ[ℝ] ℝ)
    {uPrev uNext : divFreeVelocitySubmodule Xh Qh}
    (hstep : IsOseenPicardStep (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uPrev uNext) :
    ∀ v ∈ discretelyDivFreeSubmodule Xh Qh,
      mixedResidual hb hd1 hd3 ν f uPrev uNext v = 0 := by
  intro v hv
  let v_div : divFreeVelocitySubmodule Xh Qh :=
    ⟨v.1, mem_divFreeVelocitySubmodule_of_mem_discretelyDivFree hv⟩
  have hv_eq : divFreeVelocityInclusion Xh Qh v_div = v := Subtype.ext rfl
  have hs := hstep v_div
  simp only [galerkinGradForm_apply, galerkinTemamForm_apply, LinearMap.comp_apply, hv_eq] at hs
  have hs' : ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
      galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
        (divFreeVelocityInclusion Xh Qh uNext) v = f v := by
    simpa only [galerkinGradForm_apply, galerkinTemamForm_apply,
      divFreeVelocityInclusion_apply] using hs
  rw [mixedResidual_apply]
  linarith only [hs']

private theorem mixed_eq_of_mixedResidual_eq (ν : ℝ) (f : Xh →ₗ[ℝ] ℝ)
    (uPrev uNext : divFreeVelocitySubmodule Xh Qh) (p : Qh)
    (hp : ∀ v : Xh, -⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = mixedResidual hb hd1 hd3 ν f uPrev uNext v)
    (v : Xh) :
    ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
      galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
        (divFreeVelocityInclusion Xh Qh uNext) v -
      ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v := by
  have h1 := hp v
  rw [mixedResidual_apply] at h1
  linarith only [h1]

private theorem mixedResidual_eq_of_mixed_eq (ν : ℝ) (f : Xh →ₗ[ℝ] ℝ)
    (uPrev uNext : divFreeVelocitySubmodule Xh Qh) (p : Qh)
    (hp : ∀ v : Xh,
      ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
          (divFreeVelocityInclusion Xh Qh uNext) v -
        ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v)
    (v : Xh) :
    -⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = mixedResidual hb hd1 hd3 ν f uPrev uNext v := by
  have h1 := hp v
  rw [mixedResidual_apply]
  linarith only [h1]

section FiniteDimVelocity

variable [FiniteDimensional ℝ Xh]

private theorem dualFormNorm_mixedResidual_le
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) (uPrev uNext : divFreeVelocitySubmodule Xh Qh) :
    dualFormNorm (galerkinGradForm Xh) (mixedResidual hb hd1 hd3 ν f uPrev uNext) ≤
      dualFormNorm (galerkinGradForm Xh) f +
        ν * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext +
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uPrev *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext := by
  have hA := isInnerProductForm_galerkinGradForm hb Xh
  have hnn : 0 ≤ dualFormNorm (galerkinGradForm Xh) f +
      ν * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext +
      M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uPrev *
        formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext :=
    add_nonneg (add_nonneg (dualFormNorm_nonneg _ _) (mul_nonneg hν.le (formNorm_nonneg _ _)))
      (mul_nonneg (mul_nonneg hM (formNorm_nonneg _ _)) (formNorm_nonneg _ _))
  refine dualFormNorm_le_of_forall_le hnn fun v ↦ ?_
  rw [mixedResidual_apply hb hd1 hd3 ν f uPrev uNext v]
  let uP := divFreeVelocityInclusion Xh Qh uPrev
  let uN := divFreeVelocityInclusion Xh Qh uNext
  have hf := abs_apply_le_dualFormNorm_mul_of_finiteDimensional hA f v
  have hAu := mul_le_mul_of_nonneg_left (abs_apply_le_formNorm_mul hA uN v) hν.le
  have hbu := hbBound uP uN v
  have h1 := abs_sub (f v - ν * galerkinGradForm Xh uN v) (galerkinTemamForm hb hd1 hd3 Xh uP uN v)
  have h2 := abs_sub (f v) (ν * galerkinGradForm Xh uN v)
  rw [abs_mul, abs_of_pos hν] at h2
  have huN : formNorm (galerkinGradForm Xh) uN =
      formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext :=
    formNorm_galerkinGradForm_divFreeVelocityInclusion Xh Qh uNext
  have huP : formNorm (galerkinGradForm Xh) uP =
      formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uPrev :=
    formNorm_galerkinGradForm_divFreeVelocityInclusion Xh Qh uPrev
  rw [← huN, ← huP]
  linarith only [hf, hAu, hbu, h1, h2]

private theorem pressure_norm_le_of_mixed_eq
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) {uPrev uNext : divFreeVelocitySubmodule Xh Qh} {p : Qh}
    (hp : ∀ v : Xh,
      ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
          (divFreeVelocityInclusion Xh Qh uNext) v -
        ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v) :
    ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) f +
      ν * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext +
      M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uPrev *
        formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext) :=
  (le_inv_mul_iff₀ ((isGradBabuskaBrezziWith_iff Xh Qh β).mp hBB).1).mpr
    ((babuskaBrezzi_dualNorm_mixedResidual_le hb hd1 hd3 hBB f
        (uPrev := uPrev) (uNext := uNext) (p := p) hp).trans
      (dualFormNorm_mixedResidual_le hb hd1 hd3 hν hM hbBound f uPrev uNext))

private theorem existsUnique_pressure_divFree_of_step [FiniteDimensional ℝ Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) {uPrev uNext : divFreeVelocitySubmodule Xh Qh}
    (hstep : IsOseenPicardStep (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uPrev uNext) :
    ∃! p : Qh,
      (∀ v : Xh,
        ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
          galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
            (divFreeVelocityInclusion Xh Qh uNext) v -
          ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) f +
        ν * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext +
        M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uPrev *
          formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uNext) := by
  have hBB' := (isGradBabuskaBrezziWith_iff Xh Qh β).mp hBB
  have hℓ_ker := mixedResidual_eq_zero_of_step hb hd1 hd3 f hstep
  have hℓ_dual := dualFormNorm_mixedResidual_le hb hd1 hd3 hν hM hbBound f uPrev uNext
  obtain ⟨p, ⟨hp_eq, hp_bd⟩, hp_uniq⟩ :=
    existsUnique_pressure_of_isGradBabuskaBrezziWith hBB
      (mixedResidual hb hd1 hd3 ν f uPrev uNext) hℓ_ker
  have hp_eq' := mixed_eq_of_mixedResidual_eq hb hd1 hd3 ν f uPrev uNext p hp_eq
  have hp_bd' := (le_inv_mul_iff₀ hBB'.1).mpr (hp_bd.trans hℓ_dual)
  refine ⟨p, ?_, ?_⟩
  · exact ⟨hp_eq', hp_bd'⟩
  · rintro p' ⟨hp'_eq, _⟩
    have hres := mixedResidual_eq_of_mixed_eq hb hd1 hd3 ν f uPrev uNext p' hp'_eq
    have hbd' := babuskaBrezzi_dualNorm_mixedResidual_le hb hd1 hd3 hBB f
      (uPrev := uPrev) (uNext := uNext) (p := p') hp'_eq
    exact hp_uniq p' ⟨hres, hbd'⟩

/-- **Mixed FEM Oseen–Picard pressure recovery**: at any Oseen–Picard step
`uNext = galerkinOseenPicardMap ... uPrev` in `divFreeVelocitySubmodule Xh Qh`, there exists a
unique discrete pressure `p ∈ Qh` solving the full mixed Oseen–Picard system on `Xh`. -/
theorem existsUnique_pressure_divFreeOseenPicardMap [FiniteDimensional ℝ Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) (uPrev : divFreeVelocitySubmodule Xh Qh) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let uNext := galerkinOseenPicardMap hb hd1 hd3 Vh hν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uPrev
    ∃! p : Qh,
      (∀ v : Xh,
        ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uNext) v +
          galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uPrev)
            (divFreeVelocityInclusion Xh Qh uNext) v -
          ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) f +
        ν * formNorm (galerkinGradForm Vh) uNext +
        M * formNorm (galerkinGradForm Vh) uPrev * formNorm (galerkinGradForm Vh) uNext) :=
  existsUnique_pressure_divFree_of_step hb hd1 hd3 hBB hν hM hbBound f
    (galerkinOseenPicardMap_spec hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh) hν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uPrev)

private theorem existsUnique_divFreeSteadyNS_of_kappa_lt_one
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ)
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1) :
    ∃! u : divFreeVelocitySubmodule Xh Qh,
      IsWeakSteadyNSSolution (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)) u :=
  existsUnique_galerkinSteadyNS_of_kappa_lt_one hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)
    hν hM (galerkinTemamForm_divFree_le hb hd1 hd3 Qh hbBound)
    (f.comp (divFreeVelocityInclusion Xh Qh)) hκ

private theorem mixedSteadyNS_eq_of_sol
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) {uStar : divFreeVelocitySubmodule Xh Qh} {pStar : Qh}
    (huStar_uniq : ∀ u' : divFreeVelocitySubmodule Xh Qh,
      IsWeakSteadyNSSolution (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)) u' → u' = uStar)
    (hpStar_uniq : ∀ p' : Qh,
      ((∀ v : Xh,
        ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uStar) v +
          galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uStar)
            (divFreeVelocityInclusion Xh Qh uStar) v -
          ⟪sobolevDivH10L v.1, p'.1.1⟫_ℝ = f v) ∧
        ‖p'‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) f +
          ν * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uStar +
          M * formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uStar *
            formNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh)) uStar)) →
      p' = pStar)
    {u' : Xh} {p' : Qh}
    (h1' : ∀ v : Xh, ν * galerkinGradForm Xh u' v + galerkinTemamForm hb hd1 hd3 Xh u' u' v -
      ⟪sobolevDivH10L v.1, p'.1.1⟫_ℝ = f v)
    (h2' : ∀ q ∈ Qh, ⟪sobolevDivH10L u'.1, q.1⟫_ℝ = 0) :
    (u', p') = (divFreeVelocityInclusion Xh Qh uStar, pStar) := by
  let u'_div : divFreeVelocitySubmodule Xh Qh :=
    ⟨u'.1, (mem_divFreeVelocitySubmodule_iff Xh Qh u'.1).mpr ⟨u'.2, h2'⟩⟩
  have hu'_sol : IsWeakSteadyNSSolution (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
      (f.comp (divFreeVelocityInclusion Xh Qh)) u'_div :=
    isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mpr
      (isOseenPicardStep_divFree_of_mixed hb hd1 hd3 f u'_div u'_div h1')
  have hu_eq_div : u'_div = uStar := huStar_uniq u'_div hu'_sol
  have hu_eq : u' = divFreeVelocityInclusion Xh Qh uStar :=
    Subtype.ext (congrArg (fun w : divFreeVelocitySubmodule Xh Qh ↦ w.1) hu_eq_div)
  have hp'_eq : ∀ v : Xh,
      ν * galerkinGradForm Xh (divFreeVelocityInclusion Xh Qh uStar) v +
        galerkinTemamForm hb hd1 hd3 Xh (divFreeVelocityInclusion Xh Qh uStar)
          (divFreeVelocityInclusion Xh Qh uStar) v -
        ⟪sobolevDivH10L v.1, p'.1.1⟫_ℝ = f v := fun v ↦ by
    have hv := h1' v
    rw [hu_eq] at hv
    exact hv
  have hp_bd' := pressure_norm_le_of_mixed_eq hb hd1 hd3 hBB hν hM hbBound f
    (uPrev := uStar) (uNext := uStar) (p := p') hp'_eq
  have hp_eq : p' = pStar := hpStar_uniq p' ⟨hp'_eq, hp_bd'⟩
  exact Prod.ext hu_eq hp_eq

private theorem existsUnique_mixedSteadyNS_of_uStar [FiniteDimensional ℝ Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) {uStar : divFreeVelocitySubmodule Xh Qh}
    (huStar_sol : IsWeakSteadyNSSolution (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
      (f.comp (divFreeVelocityInclusion Xh Qh)) uStar)
    (huStar_uniq : ∀ u' : divFreeVelocitySubmodule Xh Qh,
      IsWeakSteadyNSSolution (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
        (galerkinTemamForm hb hd1 hd3 (divFreeVelocitySubmodule Xh Qh)) ν
        (f.comp (divFreeVelocityInclusion Xh Qh)) u' → u' = uStar) :
    ∃! up : Xh × Qh,
      (∀ v : Xh, ν * galerkinGradForm Xh up.1 v + galerkinTemamForm hb hd1 hd3 Xh up.1 up.1 v -
        ⟪sobolevDivH10L v.1, up.2.1.1⟫_ℝ = f v) ∧
      (∀ q ∈ Qh, ⟪sobolevDivH10L up.1.1, q.1⟫_ℝ = 0) := by
  have huStar_step := isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp huStar_sol
  obtain ⟨pStar, ⟨hpStar_eq, _⟩, hpStar_uniq⟩ :=
    existsUnique_pressure_divFree_of_step hb hd1 hd3 hBB hν hM hbBound f huStar_step
  refine ⟨(divFreeVelocityInclusion Xh Qh uStar, pStar), ?_, ?_⟩
  · exact ⟨hpStar_eq, ((mem_divFreeVelocitySubmodule_iff Xh Qh uStar.1).mp uStar.2).2⟩
  · rintro ⟨u', p'⟩ ⟨h1', h2'⟩
    exact mixedSteadyNS_eq_of_sol hb hd1 hd3 hBB hν hM hbBound f huStar_uniq hpStar_uniq h1' h2'

/-- **Mixed FEM steady Navier–Stokes velocity and pressure existence and uniqueness**: under
`IsGradBabuskaBrezziWith Xh Qh β` and small-data contraction `κ < 1` on `divFreeVelocitySubmodule`,
there exists a unique pair `(u*, p*) ∈ Xh × Qh` solving the mixed steady Navier–Stokes system. -/
theorem existsUnique_mixedSteadyNS_of_kappa_lt_one [FiniteDimensional ℝ Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ)
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
      (f.comp (divFreeVelocityInclusion Xh Qh))) < 1) :
    ∃! up : Xh × Qh,
      (∀ v : Xh, ν * galerkinGradForm Xh up.1 v + galerkinTemamForm hb hd1 hd3 Xh up.1 up.1 v -
        ⟪sobolevDivH10L v.1, up.2.1.1⟫_ℝ = f v) ∧
      (∀ q ∈ Qh, ⟪sobolevDivH10L up.1.1, q.1⟫_ℝ = 0) := by
  obtain ⟨uStar, huStar_sol, huStar_uniq⟩ :=
    existsUnique_divFreeSteadyNS_of_kappa_lt_one hb hd1 hd3 hν hM hbBound f hκ
  exact existsUnique_mixedSteadyNS_of_uStar hb hd1 hd3 hBB hν hM hbBound f huStar_sol huStar_uniq

/-- Energy and pressure stability bounds for any solution `(u*, p*) : Xh × Qh` of the mixed FEM
steady Navier–Stokes system under `IsGradBabuskaBrezziWith Xh Qh β`. -/
theorem mixedSteadyNS_bounds_of_sol
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (f : Xh →ₗ[ℝ] ℝ) {u : Xh} {p : Qh}
    (h1 : ∀ v : Xh, ν * galerkinGradForm Xh u v + galerkinTemamForm hb hd1 hd3 Xh u u v -
      ⟪sobolevDivH10L v.1, p.1.1⟫_ℝ = f v)
    (h2 : ∀ q ∈ Qh, ⟪sobolevDivH10L u.1, q.1⟫_ℝ = 0) :
    u.1 ∈ divFreeVelocitySubmodule Xh Qh ∧
      formNorm (galerkinGradForm Xh) u ≤
        ν⁻¹ * dualFormNorm (galerkinGradForm (divFreeVelocitySubmodule Xh Qh))
          (f.comp (divFreeVelocityInclusion Xh Qh)) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) f +
        ν * formNorm (galerkinGradForm Xh) u +
        M * formNorm (galerkinGradForm Xh) u ^ 2) := by
  let Vh := divFreeVelocitySubmodule Xh Qh
  let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
  have hu_mem : u.1 ∈ Vh := (mem_divFreeVelocitySubmodule_iff Xh Qh u.1).mpr ⟨u.2, h2⟩
  let u_div : Vh := ⟨u.1, hu_mem⟩
  have hu_step : IsOseenPicardStep (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f_div u_div u_div :=
    isOseenPicardStep_divFree_of_mixed hb hd1 hd3 f u_div u_div h1
  have hu_bd : formNorm (galerkinGradForm Xh) u ≤ ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f_div :=
    by
    have h := formNorm_le_dualFormNorm_of_isOseenPicardStep
      (isInnerProductForm_galerkinGradForm hb Vh) hν
      (dualFormNorm_bddAbove_of_finiteDimensional
        (isInnerProductForm_galerkinGradForm hb Vh) f_div)
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u_div u_div) hu_step
    simpa only [formNorm_galerkinGradForm_eq] using h
  have hp_bd := pressure_norm_le_of_mixed_eq hb hd1 hd3 hBB hν hM hbBound f (p := p)
    (uPrev := u_div) (uNext := u_div) h1
  have hnu : formNorm (galerkinGradForm Vh) u_div = formNorm (galerkinGradForm Xh) u :=
    (formNorm_galerkinGradForm_eq Vh u_div).trans (formNorm_galerkinGradForm_eq Xh u).symm
  rw [hnu, mul_assoc, ← sq] at hp_bd
  exact ⟨hu_mem, hu_bd, hp_bd⟩

end FiniteDimVelocity

end MixedPressureRecovery

end DiscretelyDivFreeMixedFEM

end Papers.arxiv_2605_17664

end
