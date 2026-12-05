module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torkel E Loman, Alexander P Browning, Ruth
   E Baker, "Structural functional identifiability and model discovery in differential equation
   models", arXiv:2606.30289, https://arxiv.org/abs/2606.30289. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.EMetricSpace.Basic
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Structural Functional Identifiability: Core Definitions and ODE Trajectory API

This module formalizes the foundational framework of Loman, Browning, and Baker,
*Structural functional identifiability and model discovery in differential equation models*
(`arXiv:2606.30289`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30289.IsAutonomousSolutionOn`: local integral-curve solutions `γ : ℝ → X`
  of an autonomous ordinary differential equation `X' = v(X)` on an open order-connected interval
  `J` containing `0`, built on `IsIntegralCurveOn`.
* `Papers.arxiv_2606_30289.SameObservedOutputs`: observational equivalence of two unknown
  model configurations `θ₁, θ₂` with respect to an observation map `H` and prior initial-condition
  observation map `icObs`.
* `Papers.arxiv_2606_30289.IsGloballyIdentifiable`,
  `Papers.arxiv_2606_30289.IsLocallyIdentifiableOn`,
  `Papers.arxiv_2606_30289.IsLocallyIdentifiable`,
  `Papers.arxiv_2606_30289.IsStructurallyNonIdentifiableOn`,
  `Papers.arxiv_2606_30289.IsStructurallyNonIdentifiable`,
  `Papers.arxiv_2606_30289.IsGloballyNonIdentifiable`: global, local, and non-identifiability
  predicates for unknown functional and parametric components.
* `Papers.arxiv_2606_30289.IsAffineRealFun`,
  `Papers.arxiv_2606_30289.IsHomogeneousLinear2`,
  `Papers.arxiv_2606_30289.IsLocallyInvertible`: affine functions and locally invertible `C¹`
  functions with isolated critical points, together with density of regular points and countable
  fibers.

## Source correspondence

* `def:functional_identifiability` (`main.tex`, lines 98–111):
  `SameObservedOutputs`, `IsGloballyIdentifiable`, `IsLocallyIdentifiableOn`,
  `IsLocallyIdentifiable`, `IsStructurallyNonIdentifiableOn`, `IsStructurallyNonIdentifiable`,
  `IsGloballyNonIdentifiable`.
* `remark:proof_invertibility` (`main.tex`, lines 722–728):
  `IsLocallyInvertible`, `IsLocallyInvertible.dense_deriv_ne_zero`,
  `IsLocallyInvertible.countable_crit`, `IsLocallyInvertible.countable_preimage`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream model-specific items.
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

section AutonomousSolutions

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A curve `γ : ℝ → X` is a local trajectory of the autonomous system `X' = v(X)` around `t = 0`
on `J` if `J` is an open order-connected interval containing `0` and `γ` is an integral curve of
the time-independent vector field `v` on `J`. -/
def IsAutonomousSolutionOn (v : X → X) (J : Set ℝ) (γ : ℝ → X) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ IsIntegralCurveOn γ (fun _ ↦ v) J

theorem isAutonomousSolutionOn_def (v : X → X) (J : Set ℝ) (γ : ℝ → X) :
    IsAutonomousSolutionOn v J γ =
      (IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ IsIntegralCurveOn γ (fun _ ↦ v) J) := by
  rfl

theorem isAutonomousSolutionOn_iff {v : X → X} {J : Set ℝ} {γ : ℝ → X} :
    IsAutonomousSolutionOn v J γ ↔
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ IsIntegralCurveOn γ (fun _ ↦ v) J := by
  rfl

theorem IsAutonomousSolutionOn.isOpen {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) : IsOpen J :=
  h.1

theorem IsAutonomousSolutionOn.ordConnected {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) : J.OrdConnected :=
  h.2.1

theorem IsAutonomousSolutionOn.zero_mem {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) : (0 : ℝ) ∈ J :=
  h.2.2.1

theorem IsAutonomousSolutionOn.isIntegralCurveOn {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) : IsIntegralCurveOn γ (fun _ ↦ v) J :=
  h.2.2.2

theorem IsAutonomousSolutionOn.hasDerivAt {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt γ (v (γ t)) t :=
  (h.isIntegralCurveOn.isIntegralCurveAt (h.isOpen.mem_nhds ht)).hasDerivAt

theorem IsAutonomousSolutionOn.deriv_eq {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) {t : ℝ} (ht : t ∈ J) :
    deriv γ t = v (γ t) :=
  (h.hasDerivAt ht).deriv

theorem IsAutonomousSolutionOn.hasDerivAt_zero {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) :
    HasDerivAt γ (v (γ 0)) 0 :=
  h.hasDerivAt h.zero_mem

theorem IsAutonomousSolutionOn.deriv_zero {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) :
    deriv γ 0 = v (γ 0) :=
  h.hasDerivAt_zero.deriv

theorem IsAutonomousSolutionOn.continuousOn {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v J γ) : ContinuousOn γ J :=
  h.isIntegralCurveOn.continuousOn

/-- Construct `IsAutonomousSolutionOn` directly from `HasDerivAt` on an open order-connected
interval containing `0`. -/
theorem isAutonomousSolutionOn_of_hasDerivAt {v : X → X} {J : Set ℝ} {γ : ℝ → X}
    (hJ : IsOpen J) (hord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hγ : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t) :
    IsAutonomousSolutionOn v J γ :=
  ⟨hJ, hord, h0, fun t ht ↦ (hγ t ht).hasDerivWithinAt⟩

/-- Two pointwise equal vector fields have identical local trajectories. -/
theorem IsAutonomousSolutionOn.congr_vectorField {v₁ v₂ : X → X} {J : Set ℝ} {γ : ℝ → X}
    (h : IsAutonomousSolutionOn v₁ J γ) (hv : ∀ x, v₁ x = v₂ x) :
    IsAutonomousSolutionOn v₂ J γ :=
  isAutonomousSolutionOn_of_hasDerivAt h.isOpen h.ordConnected h.zero_mem fun t ht ↦ by
    rw [← hv (γ t)]
    exact h.hasDerivAt ht

/-- Every `C¹` autonomous vector field on a Banach space admits a local trajectory starting at
every initial condition `x₀`. -/
theorem exists_isAutonomousSolutionOn [CompleteSpace X] {v : X → X}
    (hv : ContDiff ℝ 1 v) (x₀ : X) :
    ∃ (J : Set ℝ) (γ : ℝ → X), IsAutonomousSolutionOn v J γ ∧ γ 0 = x₀ := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv.contDiffOn (mem_univ x₀)
  exact ⟨J, γ, isAutonomousSolutionOn_of_hasDerivAt hJ_open hJ_ord h0J fun t ht ↦ (hγ_sol t ht).2,
    hγ0⟩

/-- Unique continuation on open order-connected intervals around `0` for `C¹` autonomous ODEs. -/
theorem IsAutonomousSolutionOn.eqOn_inter [CompleteSpace X] {v : X → X}
    (hv : ContDiff ℝ 1 v) {J₁ J₂ : Set ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsAutonomousSolutionOn v J₁ γ₁) (h₂ : IsAutonomousSolutionOn v J₂ γ₂)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (J₁ ∩ J₂) := by
  obtain ⟨J, γ, -, -, -, -, -, huniq, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv.contDiffOn (mem_univ (γ₁ 0))
  have hu₁ := huniq J₁ γ₁ h₁.isOpen h₁.ordConnected h₁.zero_mem rfl
    fun t ht ↦ ⟨mem_univ _, h₁.hasDerivAt ht⟩
  have hu₂ := huniq J₂ γ₂ h₂.isOpen h₂.ordConnected h₂.zero_mem h0.symm
    fun t ht ↦ ⟨mem_univ _, h₂.hasDerivAt ht⟩
  intro t ht
  exact (hu₁.2 ht.1).trans (hu₂.2 ht.2).symm

/-- Pushing forward a trajectory `γ` of `v₁` along a `C¹` map `Φ : X → X'` satisfying the
infinitesimal conjugacy `DΦ(x)(v₁ x) = v₂ (Φ x)` yields a trajectory `Φ ∘ γ` of `v₂`. -/
theorem IsAutonomousSolutionOn.map {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {v₁ : X → X} {v₂ : X' → X'} {Φ : X → X'} {Φ' : X → X →L[ℝ] X'}
    (hΦ : ∀ x, HasFDerivAt Φ (Φ' x) x) (hconj : ∀ x, Φ' x (v₁ x) = v₂ (Φ x))
    {J : Set ℝ} {γ : ℝ → X} (hγ : IsAutonomousSolutionOn v₁ J γ) :
    IsAutonomousSolutionOn v₂ J (Φ ∘ γ) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hγ.isOpen hγ.ordConnected hγ.zero_mem fun t ht ↦ ?_
  have hd : HasDerivAt (Φ ∘ γ) (Φ' (γ t) (v₁ (γ t))) t :=
    (hΦ (γ t)).comp_hasDerivAt t (hγ.hasDerivAt ht)
  simpa [Function.comp_apply, hconj (γ t)] using hd

/-- For planar systems on `ℝ × ℝ`, the first coordinate of a solution has derivative
`(v (γ t)).1`. -/
theorem IsAutonomousSolutionOn.hasDerivAt_fst {v : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsAutonomousSolutionOn v J γ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ (γ s).1) (v (γ t)).1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt ht)

/-- For planar systems on `ℝ × ℝ`, the second coordinate of a solution has derivative
`(v (γ t)).2`. -/
theorem IsAutonomousSolutionOn.hasDerivAt_snd {v : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsAutonomousSolutionOn v J γ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ (γ s).2) (v (γ t)).2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt ht)

/-- For coordinate systems on `Fin n → ℝ`, the `i`-th coordinate of a solution has derivative
`v (γ t) i`. -/
theorem IsAutonomousSolutionOn.hasDerivAt_coord {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Set ℝ} {γ : ℝ → (Fin n → ℝ)} (h : IsAutonomousSolutionOn v J γ) (i : Fin n)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ γ s i) (v (γ t) i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt ht)

/-- Two scalar functions agreeing on an open interval containing `0` have equal values, first
derivatives, and second derivatives at `0`. -/
theorem eq_jet2_of_eqOn_open_zero {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) (heq : EqOn y₁ y₂ J) :
    y₁ 0 = y₂ 0 ∧ deriv y₁ 0 = deriv y₂ 0 ∧ deriv (deriv y₁) 0 = deriv (deriv y₂) 0 := by
  have hev : y₁ =ᶠ[𝓝 0] y₂ := Filter.eventuallyEq_of_mem (hJ.mem_nhds h0) heq
  have hd1 : deriv y₁ =ᶠ[𝓝 0] deriv y₂ := hev.deriv
  exact ⟨heq h0, hd1.eq_of_nhds, hd1.deriv.eq_of_nhds⟩

end AutonomousSolutions

section Identifiability

variable {P X Y Z U Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two unknown model configurations `θ₁, θ₂ : P` give the same observed outputs under vector
field `F`, output map `H`, and initial-condition observation map `icObs` if every local trajectory
of `F θ₁` matches the observed output trajectory of some initial-condition-compatible local
trajectory of `F θ₂` on the same open interval around `0`, and vice versa. -/
def SameObservedOutputs (F : P → X → X) (H : X → Y) (icObs : X → Z) (θ₁ θ₂ : P) : Prop :=
  (∀ (J : Set ℝ) (γ₁ : ℝ → X), IsAutonomousSolutionOn (F θ₁) J γ₁ →
    ∃ γ₂ : ℝ → X, IsAutonomousSolutionOn (F θ₂) J γ₂ ∧
      icObs (γ₂ 0) = icObs (γ₁ 0) ∧ ∀ t ∈ J, H (γ₂ t) = H (γ₁ t)) ∧
  (∀ (J : Set ℝ) (γ₂ : ℝ → X), IsAutonomousSolutionOn (F θ₂) J γ₂ →
    ∃ γ₁ : ℝ → X, IsAutonomousSolutionOn (F θ₁) J γ₁ ∧
      icObs (γ₁ 0) = icObs (γ₂ 0) ∧ ∀ t ∈ J, H (γ₁ t) = H (γ₂ t))

theorem sameObservedOutputs_def (F : P → X → X) (H : X → Y) (icObs : X → Z) (θ₁ θ₂ : P) :
    SameObservedOutputs F H icObs θ₁ θ₂ =
      ((∀ (J : Set ℝ) (γ₁ : ℝ → X), IsAutonomousSolutionOn (F θ₁) J γ₁ →
        ∃ γ₂ : ℝ → X, IsAutonomousSolutionOn (F θ₂) J γ₂ ∧
          icObs (γ₂ 0) = icObs (γ₁ 0) ∧ ∀ t ∈ J, H (γ₂ t) = H (γ₁ t)) ∧
      (∀ (J : Set ℝ) (γ₂ : ℝ → X), IsAutonomousSolutionOn (F θ₂) J γ₂ →
        ∃ γ₁ : ℝ → X, IsAutonomousSolutionOn (F θ₁) J γ₁ ∧
          icObs (γ₁ 0) = icObs (γ₂ 0) ∧ ∀ t ∈ J, H (γ₁ t) = H (γ₂ t))) := by
  rfl

theorem sameObservedOutputs_iff {F : P → X → X} {H : X → Y} {icObs : X → Z} {θ₁ θ₂ : P} :
    SameObservedOutputs F H icObs θ₁ θ₂ ↔
      (∀ (J : Set ℝ) (γ₁ : ℝ → X), IsAutonomousSolutionOn (F θ₁) J γ₁ →
        ∃ γ₂ : ℝ → X, IsAutonomousSolutionOn (F θ₂) J γ₂ ∧
          icObs (γ₂ 0) = icObs (γ₁ 0) ∧ ∀ t ∈ J, H (γ₂ t) = H (γ₁ t)) ∧
      (∀ (J : Set ℝ) (γ₂ : ℝ → X), IsAutonomousSolutionOn (F θ₂) J γ₂ →
        ∃ γ₁ : ℝ → X, IsAutonomousSolutionOn (F θ₁) J γ₁ ∧
          icObs (γ₁ 0) = icObs (γ₂ 0) ∧ ∀ t ∈ J, H (γ₁ t) = H (γ₂ t)) := by
  rfl

@[simp]
theorem SameObservedOutputs.refl (F : P → X → X) (H : X → Y) (icObs : X → Z) (θ : P) :
    SameObservedOutputs F H icObs θ θ :=
  ⟨fun _ γ hγ ↦ ⟨γ, hγ, rfl, fun _ _ ↦ rfl⟩, fun _ γ hγ ↦ ⟨γ, hγ, rfl, fun _ _ ↦ rfl⟩⟩

theorem SameObservedOutputs.symm {F : P → X → X} {H : X → Y} {icObs : X → Z} {θ₁ θ₂ : P}
    (h : SameObservedOutputs F H icObs θ₁ θ₂) :
    SameObservedOutputs F H icObs θ₂ θ₁ :=
  ⟨h.2, h.1⟩

theorem SameObservedOutputs.trans {F : P → X → X} {H : X → Y} {icObs : X → Z} {θ₁ θ₂ θ₃ : P}
    (h₁₂ : SameObservedOutputs F H icObs θ₁ θ₂) (h₂₃ : SameObservedOutputs F H icObs θ₂ θ₃) :
    SameObservedOutputs F H icObs θ₁ θ₃ := by
  refine ⟨fun J γ₁ hγ₁ ↦ ?_, fun J γ₃ hγ₃ ↦ ?_⟩
  · obtain ⟨γ₂, hγ₂, hic₁₂, hout₁₂⟩ := h₁₂.1 J γ₁ hγ₁
    obtain ⟨γ₃, hγ₃, hic₂₃, hout₂₃⟩ := h₂₃.1 J γ₂ hγ₂
    exact ⟨γ₃, hγ₃, hic₂₃.trans hic₁₂, fun t ht ↦ (hout₂₃ t ht).trans (hout₁₂ t ht)⟩
  · obtain ⟨γ₂, hγ₂, hic₃₂, hout₃₂⟩ := h₂₃.2 J γ₃ hγ₃
    obtain ⟨γ₁, hγ₁, hic₂₁, hout₂₁⟩ := h₁₂.2 J γ₂ hγ₂
    exact ⟨γ₁, hγ₁, hic₂₁.trans hic₃₂, fun t ht ↦ (hout₂₁ t ht).trans (hout₃₂ t ht)⟩

/-- Observational equivalence forms a `Setoid` on the unknown configuration space `P`. -/
def sameObservedOutputsSetoid (F : P → X → X) (H : X → Y) (icObs : X → Z) : Setoid P where
  r := SameObservedOutputs F H icObs
  iseqv := ⟨SameObservedOutputs.refl F H icObs, SameObservedOutputs.symm,
    SameObservedOutputs.trans⟩

/-- Two configurations with pointwise identical vector fields produce identical observed outputs
under every observation map and initial-condition map. -/
theorem sameObservedOutputs_of_vectorField_eq {F : P → X → X} (H : X → Y) (icObs : X → Z)
    {θ₁ θ₂ : P} (h : ∀ x, F θ₁ x = F θ₂ x) :
    SameObservedOutputs F H icObs θ₁ θ₂ :=
  ⟨fun _ γ hγ ↦ ⟨γ, hγ.congr_vectorField h, rfl, fun _ _ ↦ rfl⟩,
   fun _ γ hγ ↦ ⟨γ, hγ.congr_vectorField fun x ↦ (h x).symm, rfl, fun _ _ ↦ rfl⟩⟩

/-- Two configurations intertwined by mutual `C¹` state-space conjugacies `Φ` and `Ψ` that
preserve `H` and `icObs` give the same observed outputs. -/
theorem sameObservedOutputs_of_conjugacy {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {θ₁ θ₂ : P} {Φ Ψ : X → X} {Φ' Ψ' : X → X →L[ℝ] X}
    (hΦ : ∀ x, HasFDerivAt Φ (Φ' x) x) (hΨ : ∀ x, HasFDerivAt Ψ (Ψ' x) x)
    (hconj₁ : ∀ x, Φ' x (F θ₁ x) = F θ₂ (Φ x))
    (hconj₂ : ∀ x, Ψ' x (F θ₂ x) = F θ₁ (Ψ x))
    (hH₁ : ∀ x, H (Φ x) = H x) (hH₂ : ∀ x, H (Ψ x) = H x)
    (hic₁ : ∀ x, icObs (Φ x) = icObs x) (hic₂ : ∀ x, icObs (Ψ x) = icObs x) :
    SameObservedOutputs F H icObs θ₁ θ₂ :=
  ⟨fun _ γ₁ hγ₁ ↦ ⟨Φ ∘ γ₁, hγ₁.map hΦ hconj₁, hic₁ (γ₁ 0), fun t _ ↦ hH₁ (γ₁ t)⟩,
   fun _ γ₂ hγ₂ ↦ ⟨Ψ ∘ γ₂, hγ₂.map hΨ hconj₂, hic₂ (γ₂ 0), fun t _ ↦ hH₂ (γ₂ t)⟩⟩

/-- Coarsening both the output map and the initial-condition map preserves observational
equivalence: if two configurations are observationally equivalent under `(H, icObs)`, they remain
observationally equivalent under `(π ∘ H, q ∘ icObs)`. -/
theorem SameObservedOutputs.map_obs {Y' Z' : Type*} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    (π : Y → Y') (q : Z → Z') {θ₁ θ₂ : P} (h : SameObservedOutputs F H icObs θ₁ θ₂) :
    SameObservedOutputs F (π ∘ H) (q ∘ icObs) θ₁ θ₂ := by
  refine ⟨fun J γ₁ hγ₁ ↦ ?_, fun J γ₂ hγ₂ ↦ ?_⟩
  · obtain ⟨γ₂, hγ₂, hic, hout⟩ := h.1 J γ₁ hγ₁
    exact ⟨γ₂, hγ₂, congrArg q hic, fun t ht ↦ congrArg π (hout t ht)⟩
  · obtain ⟨γ₁, hγ₁, hic, hout⟩ := h.2 J γ₂ hγ₂
    exact ⟨γ₁, hγ₁, congrArg q hic, fun t ht ↦ congrArg π (hout t ht)⟩

/-- Given `SameObservedOutputs F H icObs θ₁ θ₂` and `ContDiff ℝ 1 (F θ₁)`, every initial state
`x₀ : X` admits matched trajectories `γ₁` (with `γ₁ 0 = x₀`) and `γ₂` sharing observed outputs on
an open interval around `0`. -/
theorem SameObservedOutputs.exists_trajectory_from [CompleteSpace X] {F : P → X → X}
    {H : X → Y} {icObs : X → Z} {θ₁ θ₂ : P}
    (h : SameObservedOutputs F H icObs θ₁ θ₂) (hv₁ : ContDiff ℝ 1 (F θ₁)) (x₀ : X) :
    ∃ (J : Set ℝ) (γ₁ γ₂ : ℝ → X),
      IsAutonomousSolutionOn (F θ₁) J γ₁ ∧ γ₁ 0 = x₀ ∧
      IsAutonomousSolutionOn (F θ₂) J γ₂ ∧ icObs (γ₂ 0) = icObs x₀ ∧
      ∀ t ∈ J, H (γ₂ t) = H (γ₁ t) := by
  obtain ⟨J, γ₁, hγ₁, hγ₁0⟩ := exists_isAutonomousSolutionOn hv₁ x₀
  obtain ⟨γ₂, hγ₂, hic, hout⟩ := h.1 J γ₁ hγ₁
  exact ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hγ₁0 ▸ hic, hout⟩

/-- Extended-real uniform supremum distance `sup_{u ∈ S} edist (f₁ u) (f₂ u)` on an evaluation
domain `S : Set U`. Using `ℝ≥0∞` faithfully represents unbounded differences by `⊤` rather than a
totalized real zero. -/
noncomputable def supEdistOn (S : Set U) (f₁ f₂ : U → ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ S, edist (f₁ u) (f₂ u)

theorem supEdistOn_def (S : Set U) (f₁ f₂ : U → ℝ) :
    supEdistOn S f₁ f₂ = ⨆ u ∈ S, edist (f₁ u) (f₂ u) := by
  rfl

@[simp]
theorem supEdistOn_empty (f₁ f₂ : U → ℝ) : supEdistOn (∅ : Set U) f₁ f₂ = 0 := by
  simp [supEdistOn_def]

theorem edist_le_supEdistOn {S : Set U} {f₁ f₂ : U → ℝ} {u : U} (hu : u ∈ S) :
    edist (f₁ u) (f₂ u) ≤ supEdistOn S f₁ f₂ :=
  le_biSup (fun x ↦ edist (f₁ x) (f₂ x)) hu

theorem abs_sub_lt_of_supEdistOn_lt {S : Set U} {f₁ f₂ : U → ℝ} {ε : ℝ}
    (h : supEdistOn S f₁ f₂ < ENNReal.ofReal ε) {u : U} (hu : u ∈ S) :
    |f₁ u - f₂ u| < ε := by
  have he : edist (f₁ u) (f₂ u) < ENNReal.ofReal ε :=
    lt_of_le_of_lt (edist_le_supEdistOn hu) h
  rw [edist_dist, Real.dist_eq] at he
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp he

theorem supEdistOn_le_ofReal {S : Set U} {f₁ f₂ : U → ℝ} {δ : ℝ}
    (h : ∀ u ∈ S, |f₁ u - f₂ u| ≤ δ) :
    supEdistOn S f₁ f₂ ≤ ENNReal.ofReal δ := by
  rw [supEdistOn_def, iSup₂_le_iff]
  intro u hu
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h u hu)

theorem supEdistOn_lt_ofReal_of_le {S : Set U} {f₁ f₂ : U → ℝ} {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ < ε) (h : ∀ u ∈ S, |f₁ u - f₂ u| ≤ δ) :
    supEdistOn S f₁ f₂ < ENNReal.ofReal ε :=
  lt_of_le_of_lt (supEdistOn_le_ofReal h)
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hδ hδε) |>.mpr hδε)

/-- Global structural identifiability of component `comp : P → Q` at `θ₁ ∈ Θ`: every admissible
`θ₂ ∈ Θ` producing the same observed outputs as `θ₁` satisfies `comp θ₁ = comp θ₂`. -/
def IsGloballyIdentifiable (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → Q) (θ₁ : P) : Prop :=
  θ₁ ∈ Θ ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ → comp θ₁ = comp θ₂

theorem isGloballyIdentifiable_def (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → Q) (θ₁ : P) :
    IsGloballyIdentifiable Θ F H icObs comp θ₁ =
      (θ₁ ∈ Θ ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ → comp θ₁ = comp θ₂) := by
  rfl

@[simp]
theorem isGloballyIdentifiable_iff {Θ : Set P} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {comp : P → Q} {θ₁ : P} :
    IsGloballyIdentifiable Θ F H icObs comp θ₁ ↔
      θ₁ ∈ Θ ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ → comp θ₁ = comp θ₂ := by
  rfl

/-- Local structural identifiability of an unknown function `comp : P → (U → ℝ)` on domain `S` at
`θ₁ ∈ Θ`: there exists `ε > 0` such that every admissible `θ₂ ∈ Θ` giving the same observed
outputs with `sup_{u ∈ S} |comp θ₁ u - comp θ₂ u| < ε` satisfies `comp θ₁ = comp θ₂`. -/
def IsLocallyIdentifiableOn (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (S : Set U) (θ₁ : P) : Prop :=
  θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
    supEdistOn S (comp θ₁) (comp θ₂) < ENNReal.ofReal ε → comp θ₁ = comp θ₂

theorem isLocallyIdentifiableOn_def (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (S : Set U) (θ₁ : P) :
    IsLocallyIdentifiableOn Θ F H icObs comp S θ₁ =
      (θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
        supEdistOn S (comp θ₁) (comp θ₂) < ENNReal.ofReal ε → comp θ₁ = comp θ₂) := by
  rfl

@[simp]
theorem isLocallyIdentifiableOn_iff {Θ : Set P} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {comp : P → (U → ℝ)} {S : Set U} {θ₁ : P} :
    IsLocallyIdentifiableOn Θ F H icObs comp S θ₁ ↔
      θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
        supEdistOn S (comp θ₁) (comp θ₂) < ENNReal.ofReal ε → comp θ₁ = comp θ₂ := by
  rfl

/-- Local structural identifiability of `comp : P → (U → ℝ)` over its entire domain `U`. -/
def IsLocallyIdentifiable (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (θ₁ : P) : Prop :=
  IsLocallyIdentifiableOn Θ F H icObs comp univ θ₁

theorem isLocallyIdentifiable_def (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (θ₁ : P) :
    IsLocallyIdentifiable Θ F H icObs comp θ₁ =
      IsLocallyIdentifiableOn Θ F H icObs comp univ θ₁ := by
  rfl

@[simp]
theorem isLocallyIdentifiable_iff {Θ : Set P} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {comp : P → (U → ℝ)} {θ₁ : P} :
    IsLocallyIdentifiable Θ F H icObs comp θ₁ ↔
      θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
        supEdistOn univ (comp θ₁) (comp θ₂) < ENNReal.ofReal ε → comp θ₁ = comp θ₂ := by
  rfl

/-- Local structural identifiability of a scalar parameter `param : P → ℝ` at `θ₁ ∈ Θ`. -/
def IsScalarLocallyIdentifiable (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (param : P → ℝ) (θ₁ : P) : Prop :=
  θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
    |param θ₁ - param θ₂| < ε → param θ₁ = param θ₂

theorem isScalarLocallyIdentifiable_def (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (param : P → ℝ) (θ₁ : P) :
    IsScalarLocallyIdentifiable Θ F H icObs param θ₁ =
      (θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
        |param θ₁ - param θ₂| < ε → param θ₁ = param θ₂) := by
  rfl

@[simp]
theorem isScalarLocallyIdentifiable_iff {Θ : Set P} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {param : P → ℝ} {θ₁ : P} :
    IsScalarLocallyIdentifiable Θ F H icObs param θ₁ ↔
      θ₁ ∈ Θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ →
        |param θ₁ - param θ₂| < ε → param θ₁ = param θ₂ := by
  rfl

/-- Structural non-identifiability of an unknown function `comp` on evaluation domain `S` at
`θ₁ ∈ Θ`: `θ₁` is admissible and `comp` is not locally structurally identifiable on `S`. -/
def IsStructurallyNonIdentifiableOn (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (S : Set U) (θ₁ : P) : Prop :=
  θ₁ ∈ Θ ∧ ¬ IsLocallyIdentifiableOn Θ F H icObs comp S θ₁

theorem isStructurallyNonIdentifiableOn_def (Θ : Set P) (F : P → X → X) (H : X → Y)
    (icObs : X → Z) (comp : P → (U → ℝ)) (S : Set U) (θ₁ : P) :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ =
      (θ₁ ∈ Θ ∧ ¬ IsLocallyIdentifiableOn Θ F H icObs comp S θ₁) := by
  rfl

@[simp]
theorem isStructurallyNonIdentifiableOn_iff {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {S : Set U} {θ₁ : P} :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ ↔
      θ₁ ∈ Θ ∧ ¬ IsLocallyIdentifiableOn Θ F H icObs comp S θ₁ := by
  rfl

/-- Structural non-identifiability of `comp : P → (U → ℝ)` over its entire domain `U`. -/
def IsStructurallyNonIdentifiable (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → (U → ℝ)) (θ₁ : P) : Prop :=
  IsStructurallyNonIdentifiableOn Θ F H icObs comp univ θ₁

theorem isStructurallyNonIdentifiable_def (Θ : Set P) (F : P → X → X) (H : X → Y)
    (icObs : X → Z) (comp : P → (U → ℝ)) (θ₁ : P) :
    IsStructurallyNonIdentifiable Θ F H icObs comp θ₁ =
      IsStructurallyNonIdentifiableOn Θ F H icObs comp univ θ₁ := by
  rfl

@[simp]
theorem isStructurallyNonIdentifiable_iff {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {θ₁ : P} :
    IsStructurallyNonIdentifiable Θ F H icObs comp θ₁ ↔
      θ₁ ∈ Θ ∧ ¬ IsLocallyIdentifiable Θ F H icObs comp θ₁ := by
  rfl

/-- Failure of global structural identifiability of `comp : P → Q` at `θ₁ ∈ Θ`: `θ₁ ∈ Θ` and
there exists an admissible `θ₂ ∈ Θ` with `comp θ₂ ≠ comp θ₁` giving the same observed outputs. -/
def IsGloballyNonIdentifiable (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → Q) (θ₁ : P) : Prop :=
  θ₁ ∈ Θ ∧ ¬ IsGloballyIdentifiable Θ F H icObs comp θ₁

theorem isGloballyNonIdentifiable_def (Θ : Set P) (F : P → X → X) (H : X → Y) (icObs : X → Z)
    (comp : P → Q) (θ₁ : P) :
    IsGloballyNonIdentifiable Θ F H icObs comp θ₁ =
      (θ₁ ∈ Θ ∧ ¬ IsGloballyIdentifiable Θ F H icObs comp θ₁) := by
  rfl

@[simp]
theorem isGloballyNonIdentifiable_iff {Θ : Set P} {F : P → X → X} {H : X → Y} {icObs : X → Z}
    {comp : P → Q} {θ₁ : P} :
    IsGloballyNonIdentifiable Θ F H icObs comp θ₁ ↔
      θ₁ ∈ Θ ∧ ∃ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ ∧ comp θ₁ ≠ comp θ₂ := by
  classical
  constructor
  · rintro ⟨hθ₁, hnot⟩
    refine ⟨hθ₁, ?_⟩
    by_contra hno
    apply hnot
    refine ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
    by_contra hne
    exact hno ⟨θ₂, hθ₂, hsame, hne⟩
  · rintro ⟨hθ₁, θ₂, hθ₂, hsame, hne⟩
    exact ⟨hθ₁, fun hg ↦ hne (hg.2 θ₂ hθ₂ hsame)⟩

/-- Global structural identifiability implies local structural identifiability on every domain. -/
theorem IsGloballyIdentifiable.isLocallyIdentifiableOn {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {θ₁ : P}
    (h : IsGloballyIdentifiable Θ F H icObs comp θ₁) (S : Set U) :
    IsLocallyIdentifiableOn Θ F H icObs comp S θ₁ :=
  ⟨h.1, 1, zero_lt_one, fun θ₂ hθ₂ hsame _ ↦ h.2 θ₂ hθ₂ hsame⟩

/-- Global structural identifiability implies local structural identifiability. -/
theorem IsGloballyIdentifiable.isLocallyIdentifiable {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {θ₁ : P}
    (h : IsGloballyIdentifiable Θ F H icObs comp θ₁) :
    IsLocallyIdentifiable Θ F H icObs comp θ₁ :=
  h.isLocallyIdentifiableOn univ

/-- Structural non-identifiability on any domain `S` implies global non-identifiability. -/
theorem IsStructurallyNonIdentifiableOn.isGloballyNonIdentifiable {Θ : Set P} {F : P → X → X}
    {H : X → Y} {icObs : X → Z} {comp : P → (U → ℝ)} {S : Set U} {θ₁ : P}
    (h : IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁) :
    IsGloballyNonIdentifiable Θ F H icObs comp θ₁ :=
  ⟨h.1, fun hg ↦ h.2 (hg.isLocallyIdentifiableOn S)⟩

/-- If every output-equivalent admissible configuration has `comp θ₂ ∈ {comp θ₁, g}`, then `comp`
is locally structurally identifiable. -/
theorem isLocallyIdentifiable_of_two_candidates {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {θ₁ : P} (hθ₁ : θ₁ ∈ Θ) (g : U → ℝ)
    (htwo : ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ → comp θ₂ = comp θ₁ ∨ comp θ₂ = g) :
    IsLocallyIdentifiable Θ F H icObs comp θ₁ := by
  classical
  by_cases hfg : comp θ₁ = g
  · refine ⟨hθ₁, 1, zero_lt_one, fun θ₂ hθ₂ hsame _ ↦ ?_⟩
    rcases htwo θ₂ hθ₂ hsame with h1 | h2
    · exact h1.symm
    · exact hfg.trans h2.symm
  · have hex : ∃ u : U, comp θ₁ u ≠ g u := Function.ne_iff.mp hfg
    obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨hθ₁, |comp θ₁ u₀ - g u₀|, abs_sub_pos.mpr hu₀, fun θ₂ hθ₂ hsame hlt ↦ ?_⟩
    rcases htwo θ₂ hθ₂ hsame with h1 | h2
    · exact h1.symm
    · exfalso
      have habs := abs_sub_lt_of_supEdistOn_lt hlt (mem_univ u₀)
      rw [h2] at habs
      exact lt_irrefl _ habs

/-- If every output-equivalent admissible configuration has `param θ₂ ∈ {param θ₁, r}`, then
`param` is locally structurally identifiable. -/
theorem isScalarLocallyIdentifiable_of_two_candidates {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {param : P → ℝ} {θ₁ : P} (hθ₁ : θ₁ ∈ Θ) (r : ℝ)
    (htwo : ∀ θ₂ ∈ Θ, SameObservedOutputs F H icObs θ₁ θ₂ → param θ₂ = param θ₁ ∨ param θ₂ = r) :
    IsScalarLocallyIdentifiable Θ F H icObs param θ₁ := by
  by_cases hpr : param θ₁ = r
  · refine ⟨hθ₁, 1, zero_lt_one, fun θ₂ hθ₂ hsame _ ↦ ?_⟩
    rcases htwo θ₂ hθ₂ hsame with h1 | h2
    · exact h1.symm
    · exact hpr.trans h2.symm
  · refine ⟨hθ₁, |param θ₁ - r|, abs_sub_pos.mpr hpr, fun θ₂ hθ₂ hsame hlt ↦ ?_⟩
    rcases htwo θ₂ hθ₂ hsame with h1 | h2
    · exact h1.symm
    · rw [h2] at hlt
      exact absurd hlt (lt_irrefl _)

end Identifiability

section AffineAndLocalInvertibility

/-- A real function `f : ℝ → ℝ` is affine if `f x = a * x + b` for some `a, b : ℝ`. -/
def IsAffineRealFun (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x, f x = a * x + b

theorem isAffineRealFun_def (f : ℝ → ℝ) :
    IsAffineRealFun f = (∃ a b : ℝ, ∀ x, f x = a * x + b) := by
  rfl

@[simp]
theorem isAffineRealFun_iff {f : ℝ → ℝ} :
    IsAffineRealFun f ↔ ∃ a b : ℝ, ∀ x, f x = a * x + b := by
  rfl

/-- A `C¹` function `f : ℝ → ℝ` is affine if and only if its derivative is constant. -/
theorem isAffineRealFun_iff_deriv_const {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    IsAffineRealFun f ↔ ∃ a : ℝ, ∀ x, deriv f x = a := by
  constructor
  · rintro ⟨a, b, hfab⟩
    refine ⟨a, fun x ↦ ?_⟩
    have hd : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
      simpa using (hasDerivAt_id x |>.const_mul a |>.add_const b)
    have heq : f = fun y ↦ a * y + b := funext hfab
    rw [heq]
    exact hd.deriv
  · rintro ⟨a, hderiv⟩
    refine ⟨a, f 0, fun x ↦ ?_⟩
    let g : ℝ → ℝ := fun y ↦ f y - a * y
    have hg' : ∀ y, HasDerivAt g 0 y := fun y ↦ by
      have hf' : HasDerivAt f a y := by
        rw [← hderiv y]
        exact (hf.differentiable one_ne_zero y).hasDerivAt
      have ha' : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
        simpa using (hasDerivAt_id y).const_mul a
      have hsub : HasDerivAt (fun z : ℝ ↦ f z - a * z) (a - a) y := hf'.sub ha'
      rwa [sub_self] at hsub
    have hconst : g x = g 0 := is_const_of_deriv_eq_zero (fun y ↦ (hg' y).differentiableAt)
      (fun y ↦ (hg' y).deriv) x 0
    dsimp only [g] at hconst
    linarith

/-- A planar function `f : ℝ × ℝ → ℝ` is homogeneous linear if `f (x₁, x₂) = a * x₁ + b * x₂`
for some `a, b : ℝ`. -/
def IsHomogeneousLinear2 (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2

theorem isHomogeneousLinear2_def (f : ℝ × ℝ → ℝ) :
    IsHomogeneousLinear2 f = (∃ a b : ℝ, ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2) := by
  rfl

@[simp]
theorem isHomogeneousLinear2_iff {f : ℝ × ℝ → ℝ} :
    IsHomogeneousLinear2 f ↔ ∃ a b : ℝ, ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2 := by
  rfl

/-- A function `f : ℝ → ℝ` is locally invertible (has no flat regions) if `f` is `C²` and every
critical point `deriv f x = 0` is isolated. -/
def IsLocallyInvertible (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x : ℝ, deriv f x = 0 → ∀ᶠ y in 𝓝[≠] x, deriv f y ≠ 0

theorem isLocallyInvertible_def (f : ℝ → ℝ) :
    IsLocallyInvertible f =
      (ContDiff ℝ 2 f ∧ ∀ x : ℝ, deriv f x = 0 → ∀ᶠ y in 𝓝[≠] x, deriv f y ≠ 0) := by
  rfl

@[simp]
theorem isLocallyInvertible_iff {f : ℝ → ℝ} :
    IsLocallyInvertible f ↔
      ContDiff ℝ 2 f ∧ ∀ x : ℝ, deriv f x = 0 → ∀ᶠ y in 𝓝[≠] x, deriv f y ≠ 0 := by
  rfl

theorem IsLocallyInvertible.contDiff_two {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    ContDiff ℝ 2 f :=
  hf.1

theorem IsLocallyInvertible.contDiff {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    ContDiff ℝ 1 f :=
  hf.1.of_le one_le_two

/-- Any `C²` function whose derivative is everywhere nonzero is locally invertible. -/
theorem isLocallyInvertible_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hne : ∀ x : ℝ, deriv f x ≠ 0) :
    IsLocallyInvertible f :=
  ⟨hf, fun x hx ↦ absurd hx (hne x)⟩

/-- Every affine function `x ↦ a * x + b` with nonzero slope `a ≠ 0` is locally invertible. -/
theorem isLocallyInvertible_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsLocallyInvertible (fun x : ℝ ↦ a * x + b) := by
  refine isLocallyInvertible_of_deriv_ne_zero
    ((contDiff_const.mul contDiff_id).add contDiff_const) fun x ↦ ?_
  have hd : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using (hasDerivAt_id x |>.const_mul a |>.add_const b)
  rwa [hd.deriv]

/-- `Real.sin` is locally invertible despite not being globally injective. -/
theorem isLocallyInvertible_sin : IsLocallyInvertible Real.sin := by
  refine ⟨Real.contDiff_sin, fun x hx ↦ ?_⟩
  rw [Real.deriv_sin] at hx
  have hsin_ne : Real.sin x ≠ 0 := by
    intro hs
    have h1 := Real.sin_sq_add_cos_sq x
    rw [hs, hx] at h1
    norm_num at h1
  have hcos_deriv : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hev := hcos_deriv.eventually_ne (c := Real.cos x) (neg_ne_zero.mpr hsin_ne)
  filter_upwards [hev] with y hy
  rw [Real.deriv_sin, ← hx]
  exact hy

/-- Any subset of `ℝ` all of whose points are metric-isolated is countable, via an injection into
`ℚ × ℚ`. -/
private lemma countable_of_isolated_real {S : Set ℝ}
    (hiso : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, |y - x| < δ → y = x) :
    S.Countable := by
  classical
  have hchoice : ∀ p : S, ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < p.1 ∧ p.1 < (q.2 : ℝ) ∧ ∀ y ∈ S, (q.1 : ℝ) < y → y < (q.2 : ℝ) → y = p.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨δ, hδ, hball⟩ := hiso x hx
    obtain ⟨q₁, hq₁_low, hq₁_high⟩ := exists_rat_btwn (show x - δ / 2 < x by linarith)
    obtain ⟨q₂, hq₂_low, hq₂_high⟩ := exists_rat_btwn (show x < x + δ / 2 by linarith)
    refine ⟨(q₁, q₂), hq₁_high, hq₂_low, fun y hy hy₁ hy₂ ↦ hball y hy ?_⟩
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  choose φ hφ using hchoice
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    have h₁ := hφ ⟨x₁, hx₁⟩
    have h₂ := hφ ⟨x₂, hx₂⟩
    rw [heq] at h₁
    exact h₂.2.2 x₁ hx₁ h₁.1 h₁.2.1
  have : Countable S := hinj.countable
  exact Set.to_countable S

/-- For a locally invertible function `f`, the set `{x | deriv f x ≠ 0}` is open and dense in
`ℝ`. -/
theorem IsLocallyInvertible.isOpen_deriv_ne_zero {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    IsOpen {x : ℝ | deriv f x ≠ 0} :=
  isOpen_ne_fun (hf.contDiff.continuous_deriv le_rfl) continuous_const

/-- For a locally invertible function `f`, the regular set `{x | deriv f x ≠ 0}` is dense in
`ℝ`. -/
theorem IsLocallyInvertible.dense_deriv_ne_zero {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    Dense {x : ℝ | deriv f x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : deriv f x ≠ 0
  · exact ⟨x, Metric.mem_ball_self hε, hx⟩
  · push Not at hx
    have hev := hf.2 x hx
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let y : ℝ := x + min ε δ / 2
    have hpos : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
    have hdist_ε : dist y x < ε := by
      rw [Real.dist_eq]
      have : y - x = min ε δ / 2 := by dsimp only [y]; ring
      rw [this, abs_of_pos hpos]
      linarith [min_le_left ε δ]
    have hdist_δ : dist y x < δ := by
      rw [Real.dist_eq]
      have : y - x = min ε δ / 2 := by dsimp only [y]; ring
      rw [this, abs_of_pos hpos]
      linarith [min_le_right ε δ]
    have hy_ne : y ≠ x := by dsimp only [y]; linarith
    exact ⟨y, hdist_ε, hball hdist_δ hy_ne⟩

/-- The critical set `{x | deriv f x = 0}` of a locally invertible function is countable. -/
theorem IsLocallyInvertible.countable_crit {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    Set.Countable {x : ℝ | deriv f x = 0} := by
  refine countable_of_isolated_real fun x hx ↦ ?_
  have hev := hf.2 x hx
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun y hy hlt ↦ ?_⟩
  by_contra hyx
  rw [← Real.dist_eq] at hlt
  exact hball hlt hyx hy

/-- Every level set `f ⁻¹' {u}` of a locally invertible function is countable. -/
theorem IsLocallyInvertible.countable_preimage {f : ℝ → ℝ} (hf : IsLocallyInvertible f)
    (u : ℝ) :
    Set.Countable (f ⁻¹' {u}) := by
  let Crit : Set ℝ := {x : ℝ | deriv f x = 0}
  let Reg : Set ℝ := {x : ℝ | deriv f x ≠ 0}
  have hcov : f ⁻¹' {u} ⊆ (Crit ∩ f ⁻¹' {u}) ∪ (Reg ∩ f ⁻¹' {u}) := fun x hx ↦ by
    by_cases h0 : deriv f x = 0
    · exact Or.inl ⟨h0, hx⟩
    · exact Or.inr ⟨h0, hx⟩
  refine Set.Countable.mono hcov (Set.Countable.union (hf.countable_crit.mono inter_subset_left) ?_)
  refine countable_of_isolated_real fun x ⟨hxReg, hxu⟩ ↦ ?_
  have hf' : HasDerivAt f (deriv f x) x := (hf.contDiff.differentiable one_ne_zero x).hasDerivAt
  have hev : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := hf'.eventually_ne hxReg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun y ⟨_, hyu⟩ hlt ↦ ?_⟩
  by_contra hyx
  rw [← Real.dist_eq] at hlt
  exact hball hlt hyx (hyu.trans hxu.symm)

/-- No locally invertible function is constant. -/
theorem IsLocallyInvertible.not_const {f : ℝ → ℝ} (hf : IsLocallyInvertible f) :
    ¬ ∃ c : ℝ, ∀ x, f x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, -, hx⟩ := Metric.dense_iff.mp hf.dense_deriv_ne_zero 0 1 zero_lt_one
  change deriv f x ≠ 0 at hx
  have heq : f = fun _ ↦ c := funext hc
  rw [heq, deriv_const] at hx
  exact hx rfl

/-- On any open interval `(a, b)` where `deriv f x ≠ 0`, a `C¹` function `f` is injective. -/
theorem injOn_Ioo_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (hne : ∀ x ∈ Ioo a b, deriv f x ≠ 0) :
    InjOn f (Ioo a b) := by
  intro x₁ hx₁ x₂ hx₂ hfx
  by_contra h12
  rcases lt_or_gt_of_ne h12 with hlt | hgt
  · have hcont : ContinuousOn f (Icc x₁ x₂) := hf.continuous.continuousOn
    have hdiff : DifferentiableOn ℝ f (Ioo x₁ x₂) :=
      (hf.differentiable one_ne_zero).differentiableOn
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt hcont hfx
    exact hne c ⟨lt_trans hx₁.1 hc.1, lt_trans hc.2 hx₂.2⟩ hderiv
  · have hcont : ContinuousOn f (Icc x₂ x₁) := hf.continuous.continuousOn
    have hdiff : DifferentiableOn ℝ f (Ioo x₂ x₁) :=
      (hf.differentiable one_ne_zero).differentiableOn
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hgt hcont hfx.symm
    exact hne c ⟨lt_trans hx₂.1 hc.1, lt_trans hc.2 hx₁.2⟩ hderiv

/-- On any closed interval `[a, b]` where `deriv f x ≠ 0`, a `C¹` function `f` is injective. -/
theorem injOn_Icc_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (hne : ∀ x ∈ Icc a b, deriv f x ≠ 0) :
    InjOn f (Icc a b) := by
  intro x₁ hx₁ x₂ hx₂ hfx
  by_contra h12
  rcases lt_or_gt_of_ne h12 with hlt | hgt
  · have hcont : ContinuousOn f (Icc x₁ x₂) := hf.continuous.continuousOn
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt hcont hfx
    exact hne c ⟨le_trans hx₁.1 hc.1.le, le_trans hc.2.le hx₂.2⟩ hderiv
  · have hcont : ContinuousOn f (Icc x₂ x₁) := hf.continuous.continuousOn
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hgt hcont hfx.symm
    exact hne c ⟨le_trans hx₂.1 hc.1.le, le_trans hc.2.le hx₁.2⟩ hderiv

/-- If `f` is locally invertible and non-affine, there exists an open interval `(a, b)` (`a < b`)
on which both `deriv f` and `deriv (deriv f)` are everywhere nonzero (so `deriv f` is non-constant
on every nonempty open subinterval of `(a, b)`). -/
theorem IsLocallyInvertible.exists_Ioo_deriv_and_second_deriv_ne_zero {f : ℝ → ℝ}
    (hf : IsLocallyInvertible f) (hnaff : ¬ IsAffineRealFun f) :
    ∃ a b : ℝ, a < b ∧ ∀ y ∈ Ioo a b, deriv f y ≠ 0 ∧ deriv (deriv f) y ≠ 0 := by
  have hf'_diff : ContDiff ℝ 1 (deriv f) := by
    have hsucc : ContDiff ℝ (1 + 1) f := hf.contDiff_two
    exact contDiff_succ_iff_deriv.mp hsucc |>.2.2
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_diff.continuous_deriv le_rfl
  have hex : ∃ y₀ : ℝ, deriv f y₀ ≠ 0 ∧ deriv (deriv f) y₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hzero_dense : ∀ y ∈ {x : ℝ | deriv f x ≠ 0}, deriv (deriv f) y = 0 := fun y hy ↦ hno y hy
    have hzero_all : ∀ y : ℝ, deriv (deriv f) y = 0 := by
      intro y
      have hcl : y ∈ closure {x : ℝ | deriv f x ≠ 0} := hf.dense_deriv_ne_zero y
      exact isClosed_eq hf''_cont continuous_const |>.closure_subset_iff.mpr hzero_dense hcl
    have hconst : ∀ y : ℝ, deriv f y = deriv f 0 := fun y ↦
      is_const_of_deriv_eq_zero (hf'_diff.differentiable one_ne_zero) hzero_all y 0
    exact hnaff ((isAffineRealFun_iff_deriv_const hf.contDiff).mpr ⟨deriv f 0, hconst⟩)
  obtain ⟨y₀, hy₀', hy₀''⟩ := hex
  have hopen : IsOpen {y : ℝ | deriv f y ≠ 0 ∧ deriv (deriv f) y ≠ 0} :=
    (hf.isOpen_deriv_ne_zero).inter (isOpen_ne_fun hf''_cont continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀', hy₀''⟩
  refine ⟨y₀ - δ / 2, y₀ + δ / 2, by linarith, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Baire local-branch selection for unobserved-variable elimination**: suppose `f₁, f₂` are
locally invertible, `a₁ < b₁` satisfies `∀ y ∈ Ioo a₁ b₁, deriv f₁ y ≠ 0`, `R : ℝ → ℝ → ℝ → Prop`
is a closed continuous relation, and for every `(x₁, y₁) ∈ ℝ × Ioo a₁ b₁` there exists `y₂ : ℝ`
with `f₂ y₂ = f₁ y₁ + δ * x₁` and `R x₁ y₁ y₂`. Then there exist nonempty open intervals
`Ioo α₁ β₁` and `Ioo α₂ β₂ ⊆ Ioo a₁ b₁`, a compact interval `Icc c₂ d₂ ⊆ {y | deriv f₂ y ≠ 0}`,
and a branch selection `η : ℝ → ℝ → ℝ` taking values in `Icc c₂ d₂` on `Ioo α₁ β₁ ×ˢ Ioo α₂ β₂`
such that `f₂ (η x₁ y₁) = f₁ y₁ + δ * x₁` and `R x₁ y₁ (η x₁ y₁)` hold across the entire open
rectangle. -/
theorem exists_open_rect_local_branch {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsLocallyInvertible f₁) (hf₂ : IsLocallyInvertible f₂)
    {a₁ b₁ : ℝ} (hab₁ : a₁ < b₁) (hf₁_reg : ∀ y ∈ Ioo a₁ b₁, deriv f₁ y ≠ 0)
    (δ : ℝ) {R : ℝ → ℝ → ℝ → Prop}
    (hR_closed : IsClosed {q : (ℝ × ℝ) × ℝ | R q.1.1 q.1.2 q.2})
    (hmatch : ∀ x₁ : ℝ, ∀ y₁ ∈ Ioo a₁ b₁, ∃ y₂ : ℝ, f₂ y₂ = f₁ y₁ + δ * x₁ ∧ R x₁ y₁ y₂) :
    ∃ (α₁ β₁ α₂ β₂ c₂ d₂ : ℝ) (η : ℝ → ℝ → ℝ),
      α₁ < β₁ ∧ a₁ ≤ α₂ ∧ α₂ < β₂ ∧ β₂ ≤ b₁ ∧
      (∀ y₂ ∈ Icc c₂ d₂, deriv f₂ y₂ ≠ 0) ∧
      ∀ x₁ ∈ Ioo α₁ β₁, ∀ y₁ ∈ Ioo α₂ β₂,
        η x₁ y₁ ∈ Icc c₂ d₂ ∧ f₂ (η x₁ y₁) = f₁ y₁ + δ * x₁ ∧ R x₁ y₁ (η x₁ y₁) := by
  classical
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo a₁ b₁
  have hΩ_open : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have : BaireSpace Ω := hΩ_open.baireSpace
  let RatInt := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ ∀ y ∈ Icc (q.1 : ℝ) (q.2 : ℝ), deriv f₂ y ≠ 0}
  let Crit := {z : ℝ // deriv f₂ z = 0}
  have : Countable Crit := hf₂.countable_crit.to_subtype
  let Idx := RatInt ⊕ Crit
  let F : Idx → Set Ω := fun idx ↦ match idx with
    | Sum.inl q =>
        {p : Ω | ∃ y₂ ∈ Icc (q.1.1 : ℝ) (q.1.2 : ℝ),
          f₂ y₂ = f₁ p.1.2 + δ * p.1.1 ∧ R p.1.1 p.1.2 y₂}
    | Sum.inr z =>
        {p : Ω | f₂ z.1 = f₁ p.1.2 + δ * p.1.1 ∧ R p.1.1 p.1.2 z.1}
  have hF_closed : ∀ idx : Idx, IsClosed (F idx) := by
    intro idx
    cases idx with
    | inl q =>
      let K := Icc (q.1.1 : ℝ) (q.1.2 : ℝ)
      have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
      let S : Set (Ω × K) := {pk : Ω × K |
        f₂ pk.2.1 = f₁ pk.1.1.2 + δ * pk.1.1.1 ∧ R pk.1.1.1 pk.1.1.2 pk.2.1}
      have hS₁ : IsClosed {pk : Ω × K | f₂ pk.2.1 = f₁ pk.1.1.2 + δ * pk.1.1.1} :=
        isClosed_eq (hf₂.contDiff.continuous.comp (continuous_subtype_val.comp continuous_snd))
          ((hf₁.contDiff.continuous.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_fst))).add
            (continuous_const.mul (continuous_fst.comp
              (continuous_subtype_val.comp continuous_fst))))
      have hS₂ : IsClosed {pk : Ω × K | R pk.1.1.1 pk.1.1.2 pk.2.1} :=
        hR_closed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have heq_img : F (Sum.inl q) = Prod.fst '' S := by
        ext p
        constructor
        · rintro ⟨y₂, hy₂, hf, hR⟩
          exact ⟨(p, ⟨y₂, hy₂⟩), ⟨hf, hR⟩, rfl⟩
        · rintro ⟨⟨p', ⟨y₂, hy₂⟩⟩, ⟨hf, hR⟩, rfl⟩
          exact ⟨y₂, hy₂, hf, hR⟩
      rw [heq_img]
      exact isClosedMap_fst_of_compactSpace _ (hS₁.inter hS₂)
    | inr z =>
      have h₁ : IsClosed {p : Ω | f₂ z.1 = f₁ p.1.2 + δ * p.1.1} :=
        isClosed_eq continuous_const
          ((hf₁.contDiff.continuous.comp (continuous_snd.comp continuous_subtype_val)).add
            (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))
      have h₂ : IsClosed {p : Ω | R p.1.1 p.1.2 z.1} :=
        hR_closed.preimage (continuous_subtype_val.prodMk continuous_const)
      exact h₁.inter h₂
  have hcov : ⋃ idx : Idx, F idx = univ := by
    ext ⟨⟨x₁, y₁⟩, hp⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨y₂, hfy₂, hRy₂⟩ := hmatch x₁ y₁ hp.2
    by_cases hcrit : deriv f₂ y₂ = 0
    · exact ⟨Sum.inr ⟨y₂, hcrit⟩, hfy₂, hRy₂⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hf₂.isOpen_deriv_ne_zero y₂ hcrit
      obtain ⟨q₁, hq₁_l, hq₁_r⟩ := exists_rat_btwn (show y₂ - ε / 2 < y₂ by linarith)
      obtain ⟨q₂, hq₂_l, hq₂_r⟩ := exists_rat_btwn (show y₂ < y₂ + ε / 2 by linarith)
      have hq_lt : (q₁ : ℝ) < (q₂ : ℝ) := lt_trans hq₁_r hq₂_l
      have hq_reg : ∀ y ∈ Icc (q₁ : ℝ) (q₂ : ℝ), deriv f₂ y ≠ 0 := fun y hy ↦ by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨Sum.inl ⟨(q₁, q₂), hq_lt, hq_reg⟩, y₂, ⟨hq₁_r.le, hq₂_l.le⟩, hfy₂, hRy₂⟩
  have hdense := dense_iUnion_interior_of_closed hF_closed hcov
  have hΩ_ne : Nonempty Ω := ⟨⟨(0, (a₁ + b₁) / 2), mem_univ _, by linarith, by linarith⟩⟩
  obtain ⟨p₀, hp₀⟩ := hdense.nonempty
  rw [mem_iUnion] at hp₀
  obtain ⟨idx, hp₀_int⟩ := hp₀
  rw [mem_interior_iff_mem_nhds, nhds_induced, mem_comap] at hp₀_int
  obtain ⟨W, hW_nhds, hW_sub⟩ := hp₀_int
  obtain ⟨r, hr, hballW⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let margin : ℝ := min (p₀.1.2 - a₁) (b₁ - p₀.1.2)
  have hmargin : 0 < margin := lt_min (sub_pos.mpr p₀.2.2.1) (sub_pos.mpr p₀.2.2.2)
  let rad : ℝ := min r margin / 2
  have hrad : 0 < rad := half_pos (lt_min hr hmargin)
  have hrad_r : rad < r := by
    dsimp only [rad]
    linarith [min_le_left r margin]
  have hrad_m1 : rad ≤ p₀.1.2 - a₁ := by
    dsimp only [rad, margin]
    linarith [min_le_right r (min (p₀.1.2 - a₁) (b₁ - p₀.1.2)),
      min_le_left (p₀.1.2 - a₁) (b₁ - p₀.1.2)]
  have hrad_m2 : rad ≤ b₁ - p₀.1.2 := by
    dsimp only [rad, margin]
    linarith [min_le_right r (min (p₀.1.2 - a₁) (b₁ - p₀.1.2)),
      min_le_right (p₀.1.2 - a₁) (b₁ - p₀.1.2)]
  let α₁ : ℝ := p₀.1.1 - rad
  let β₁ : ℝ := p₀.1.1 + rad
  let α₂ : ℝ := p₀.1.2 - rad
  let β₂ : ℝ := p₀.1.2 + rad
  have ha₁_le : a₁ ≤ α₂ := by dsimp only [α₂]; linarith
  have hb₁_ge : β₂ ≤ b₁ := by dsimp only [β₂]; linarith
  have hrect_F : ∀ x₁ ∈ Ioo α₁ β₁, ∀ y₁ ∈ Ioo α₂ β₂,
      ∃ hxy : (x₁, y₁) ∈ Ω, (⟨(x₁, y₁), hxy⟩ : Ω) ∈ F idx := by
    intro x₁ hx₁ y₁ hy₁
    have hxy : (x₁, y₁) ∈ Ω :=
      ⟨mem_univ _, lt_of_le_of_lt ha₁_le hy₁.1, lt_of_lt_of_le hy₁.2 hb₁_ge⟩
    have hdist : dist (x₁, y₁) p₀.1 < r := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [α₁, β₁, α₂, β₂] at hx₁ hy₁ ⊢ <;>
        linarith [hx₁.1, hx₁.2, hy₁.1, hy₁.2]
    have hmemW : (⟨(x₁, y₁), hxy⟩ : Ω) ∈ Subtype.val ⁻¹' W := hballW hdist
    exact ⟨hxy, hW_sub hmemW⟩
  cases idx with
  | inr z =>
    exfalso
    let x_a : ℝ := p₀.1.1 - rad / 2
    let x_b : ℝ := p₀.1.1 + rad / 2
    let y_a : ℝ := p₀.1.2 - rad / 2
    let y_b : ℝ := p₀.1.2 + rad / 2
    have hxa : x_a ∈ Ioo α₁ β₁ := by dsimp only [x_a, α₁, β₁]; exact ⟨by linarith, by linarith⟩
    have hxb : x_b ∈ Ioo α₁ β₁ := by dsimp only [x_b, α₁, β₁]; exact ⟨by linarith, by linarith⟩
    have hya : y_a ∈ Ioo α₂ β₂ := by dsimp only [y_a, α₂, β₂]; exact ⟨by linarith, by linarith⟩
    have hyb : y_b ∈ Ioo α₂ β₂ := by dsimp only [y_b, α₂, β₂]; exact ⟨by linarith, by linarith⟩
    by_cases hδ : δ = 0
    · obtain ⟨_, h1, -⟩ := hrect_F x_a hxa y_a hya
      obtain ⟨_, h2, -⟩ := hrect_F x_a hxa y_b hyb
      rw [hδ, zero_mul, add_zero] at h1 h2
      have hinj := injOn_Ioo_of_deriv_ne_zero hf₁.contDiff hf₁_reg
        ⟨lt_of_le_of_lt ha₁_le hya.1, lt_of_lt_of_le hya.2 hb₁_ge⟩
        ⟨lt_of_le_of_lt ha₁_le hyb.1, lt_of_lt_of_le hyb.2 hb₁_ge⟩ (h1.symm.trans h2)
      dsimp only [y_a, y_b] at hinj
      linarith
    · obtain ⟨_, h1, -⟩ := hrect_F x_a hxa y_a hya
      obtain ⟨_, h2, -⟩ := hrect_F x_b hxb y_a hya
      have hdiff : δ * (x_b - x_a) = 0 := by linarith
      have hx_ne : x_b - x_a ≠ 0 := by dsimp only [x_a, x_b]; linarith
      exact mul_ne_zero hδ hx_ne hdiff
  | inl q =>
    let η : ℝ → ℝ → ℝ := fun x₁ y₁ ↦
      if h : ∃ y₂ ∈ Icc (q.1.1 : ℝ) (q.1.2 : ℝ), f₂ y₂ = f₁ y₁ + δ * x₁ ∧ R x₁ y₁ y₂ then
        Classical.choose h
      else q.1.1
    refine ⟨α₁, β₁, α₂, β₂, q.1.1, q.1.2, η, by dsimp only [α₁, β₁]; linarith, ha₁_le,
      by dsimp only [α₂, β₂]; linarith, hb₁_ge, q.2.2, fun x₁ hx₁ y₁ hy₁ ↦ ?_⟩
    obtain ⟨_, hmemF⟩ := hrect_F x₁ hx₁ y₁ hy₁
    dsimp only [F, mem_ofPred_eq] at hmemF
    dsimp only [η]
    split_ifs
    exact Classical.choose_spec hmemF

end AffineAndLocalInvertibility

end Papers.arxiv_2606_30289
