module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2609_18356.GraphCoverings

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ising Spin Models on Finite Graphs, Boltzmann Weights, and Finite-Volume RGTs

This module formalizes Section 1.1.1 and the finite-volume renormalization group transformation
setup of Section 2 in Fabio Arz,
*Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`).

## Main declarations

* `Papers.arxiv_2609_18356.SpinConfig`: Ising configuration space `Ω_G = {-1, 1}^{V(G)}`
  modeled on `V(G) → Bool` with `ProbabilityTheory.isingSpin : Bool → ℝ` and
  `ProbabilityTheory.flipConfig`.
* `Papers.arxiv_2609_18356.SpinSymmetry`: a symmetry group `S` together with a homomorphism
  `ρ : S →* Equiv.Perm (SpinConfig V)` (`Definition 1.6`).
* `Papers.arxiv_2609_18356.InvariantHamiltonian`, `PositiveInvariantPMF`,
  `boltzmannQuotientEquiv`, `contDiff_boltzmannWeights`, `contDiffOn_negLogWeights`:
  `S`-invariant Hamiltonians `ℱ(Ω_G / S)`, strictly positive `S`-invariant probability measures
  `ℳ₁(Ω_G / S) \ ∂ℳ₁(Ω_G / S)`, their exact quotient bijection `ℱ(Ω_G / S) / ℝ ≃ ℳ₁⁺(Ω_G / S)`,
  and the `C^∞` smoothness of both directions (`Section 1.1.1`, eq. 333).
* `Papers.arxiv_2609_18356.BlockRule` & `majorityRule`: local coarse-graining transition rules
  satisfying symmetry (`R1`: block permutations + `ℤ₂` spin-flip), probabilistic normalization
  (`R2`), and Ising monotonicity (`R3`).
* `Papers.arxiv_2609_18356.finiteVolumeKernel` & `finiteRGT`: product Markov kernel `T_n` and
  nonlinear Hamiltonian renormalization map `(R_n H_n)(σ) = -ln ∑_s T_n(σ | s) exp(-H_n(s))`.
* `Papers.arxiv_2609_18356.lemma_2_3`: `1`-Lipschitz contractivity of `R_n` in the supremum
  norm `‖R_n G_n - R_n H_n‖_∞ ≤ ‖G_n - H_n‖_∞` (`Lemma 2.3` / `Lem3`).

## Source correspondence

* Section 1.1.1 (Definition 1.6, internal/spatial symmetries, Boltzmann diffeomorphism),
  Section 2 (Rules `R1`–`R3`, majority rule, finite-volume kernel `T_n`, finite-volume RGT `R_n`),
  and Section 2.1 (`Lemma 2.3` / `Lem3`) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Finset BigOperators ProbabilityTheory
open scoped ENNReal Graph

section SpinConfigurations

/-- The finite Ising spin configuration space `Ω_V = {-1, 1}^V` modeled on `V → Bool`,
where `true` represents `+1` and `false` represents `-1` (`Section 1.1.1`). -/
abbrev SpinConfig (V : Type*) : Type _ := V → Bool

theorem flipConfig_bijective (V : Type*) :
    Function.Bijective (flipConfig : SpinConfig V → SpinConfig V) :=
  Function.Involutive.bijective flipConfig_flipConfig

/-- **Definition 1.6**: a symmetry on `Ω_V` is a group `S` equipped with a group homomorphism
`ρ : S →* Equiv.Perm (SpinConfig V)` into the configuration automorphism group `Aut(Ω_V)`. -/
structure SpinSymmetry (S : Type*) [Group S] (V : Type*) where
  /-- Action homomorphism `ρ : S →* Aut(Ω_V)`. -/
  toHom : S →* Equiv.Perm (SpinConfig V)

/-- Induced `MulAction S (SpinConfig V)` of a `SpinSymmetry`. -/
@[instance_reducible]
def SpinSymmetry.toMulAction {S V : Type*} [Group S] (ρ : SpinSymmetry S V) :
    MulAction S (SpinConfig V) :=
  MulAction.compHom (SpinConfig V) ρ.toHom

/-- Spatial action of graph automorphisms `GraphAut G` on spin configurations
`(g • σ)_x = σ_{g⁻¹(x)}` (`Section 1.1.1`). -/
def spatialAction {α β : Type*} {G : Graph α β} (g : GraphAut G)
    (σ : SpinConfig V(G)) : SpinConfig V(G) :=
  fun x ↦ σ (g.toIso.symm.vertexEquiv x)

@[simp]
theorem spatialAction_one {α β : Type*} {G : Graph α β} (σ : SpinConfig V(G)) :
    spatialAction (1 : GraphAut G) σ = σ := by
  ext x
  simp [spatialAction]

theorem spatialAction_mul {α β : Type*} {G : Graph α β} (g₁ g₂ : GraphAut G)
    (σ : SpinConfig V(G)) :
    spatialAction (g₁ * g₂) σ = spatialAction g₁ (spatialAction g₂ σ) := by
  ext x
  change σ ((g₂.toIso.trans g₁.toIso).symm.vertexEquiv x) =
    σ (g₂.toIso.symm.vertexEquiv (g₁.toIso.symm.vertexEquiv x))
  have hv : (g₂.toIso.trans g₁.toIso).symm.vertexEquiv x =
      g₂.toIso.symm.vertexEquiv (g₁.toIso.symm.vertexEquiv x) := by
    apply (g₂.toIso.trans g₁.toIso).vertexEquiv.injective
    rw [Graph.Iso.vertexEquiv_apply_symm_vertexEquiv, Graph.Iso.trans_vertexEquiv,
      Equiv.trans_apply, Graph.Iso.vertexEquiv_apply_symm_vertexEquiv,
      Graph.Iso.vertexEquiv_apply_symm_vertexEquiv]
  rw [hv]

/-- Spatial symmetry `GraphAut G →* Equiv.Perm (SpinConfig V(G))` (`Section 1.1.1`). -/
def spatialSpinSymmetry {α β : Type*} (G : Graph α β) :
    SpinSymmetry (GraphAut G) V(G) where
  toHom :=
    { toFun := fun g ↦
        { toFun := spatialAction g
          invFun := spatialAction g⁻¹
          left_inv := fun σ ↦ by
            rw [← spatialAction_mul, inv_mul_cancel, spatialAction_one]
          right_inv := fun σ ↦ by
            rw [← spatialAction_mul, mul_inv_cancel, spatialAction_one] }
      map_one' := by ext σ x; exact congrFun (spatialAction_one σ) x
      map_mul' := fun g₁ g₂ ↦ by ext σ x; exact congrFun (spatialAction_mul g₁ g₂ σ) x }

/-- Combined spatial-and-internal symmetry action `(GraphAut G × Equiv.Perm Bool)` on
`SpinConfig V(G)`, where `Equiv.Perm Bool ≅ ℤ₂` acts by single-spin identity and global spin-flip
`flipConfig` (`Section 1.1.1`). -/
instance instMulActionGraphAutPermBool {α β : Type*} {G : Graph α β} :
    MulAction (GraphAut G × Equiv.Perm Bool) (SpinConfig V(G)) where
  smul p σ x := p.2 (spatialAction p.1 σ x)
  one_smul σ := by
    ext x
    change (1 : Equiv.Perm Bool) (spatialAction 1 σ x) = σ x
    rw [spatialAction_one]
    rfl
  mul_smul p₁ p₂ σ := by
    ext x
    change (p₁.2 * p₂.2) (spatialAction (p₁.1 * p₂.1) σ x) =
      p₁.2 (spatialAction p₁.1 (fun y ↦ p₂.2 (spatialAction p₂.1 σ y)) x)
    rw [spatialAction_mul]
    rfl

/-- The `ℝ`-submodule `ℱ(Ω_V / S)` of `S`-invariant Hamilton functions on `SpinConfig V`
(`Section 1.1.1`). -/
def InvariantHamiltonian (S : Type*) (V : Type*) [Group S] [MulAction S (SpinConfig V)] :
    Submodule ℝ (SpinConfig V → ℝ) where
  carrier := {H | ∀ (s : S) (σ : SpinConfig V), H (s • σ) = H σ}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ s σ := by simp [h₁ s σ, h₂ s σ]
  smul_mem' c _ h s σ := by simp [h s σ]

/-- Strictly positive `S`-invariant probability mass functions `ℳ₁⁺(Ω_V / S) =
ℳ₁(Ω_V / S) \ ∂ℳ₁(Ω_V / S)` (`Section 1.1.1`). -/
structure PositiveInvariantPMF (S : Type*) (V : Type*) [Group S]
    [MulAction S (SpinConfig V)] where
  /-- Underlying probability mass function on `SpinConfig V`. -/
  pmf : PMF (SpinConfig V)
  /-- Invariance under the symmetry group `S`. -/
  invariant : ∀ (s : S) (σ : SpinConfig V), pmf (s • σ) = pmf σ
  /-- Strict positivity on every configuration (interior of the probability simplex). -/
  pos : ∀ σ : SpinConfig V, 0 < pmf σ

@[ext]
theorem PositiveInvariantPMF.ext {S : Type*} {V : Type*} [Group S]
    [MulAction S (SpinConfig V)] {μ₁ μ₂ : PositiveInvariantPMF S V}
    (h : ∀ σ, μ₁.pmf σ = μ₂.pmf σ) : μ₁ = μ₂ := by
  cases μ₁; cases μ₂; congr 1; exact PMF.ext h

end SpinConfigurations

section BoltzmannCorrespondence

/-- The 1-dimensional submodule of constant Hamiltonians `ℝ · 1 ⊆ ℱ(Ω_V / S)` (`Section 1.1.1`). -/
def constantHamiltonianSubmodule (S : Type*) (V : Type*) [Group S]
    [MulAction S (SpinConfig V)] : Submodule ℝ (InvariantHamiltonian S V) :=
  Submodule.span ℝ {⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩}

theorem mem_constantHamiltonianSubmodule_iff {S V : Type*} [Group S]
    [MulAction S (SpinConfig V)] (H : InvariantHamiltonian S V) :
    H ∈ constantHamiltonianSubmodule S V ↔ ∃ c : ℝ, ∀ σ, H.1 σ = c := by
  rw [constantHamiltonianSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ ↦ mul_one c⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, Subtype.ext (funext fun σ ↦ ?_)⟩
    simp [hc σ]

/-- The Boltzmann partition function `Z(H) = ∑_σ exp(-H(σ))` (`Section 1.1.1`). -/
noncomputable def partitionFunction {V : Type*} [Fintype V] [DecidableEq V]
    (H : SpinConfig V → ℝ) : ℝ :=
  ∑ σ : SpinConfig V, Real.exp (-H σ)

theorem partitionFunction_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SpinConfig V → ℝ) : 0 < partitionFunction H :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem partitionFunction_add_const {V : Type*} [Fintype V] [DecidableEq V]
    (H : SpinConfig V → ℝ) (c : ℝ) :
    partitionFunction (fun σ ↦ H σ + c) = Real.exp (-c) * partitionFunction H := by
  dsimp [partitionFunction]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [neg_add, Real.exp_add]
  ring

/-- Real-valued Boltzmann weight map `H ↦ (σ ↦ Z(H)⁻¹ exp(-H(σ)))` (`Section 1.1.1`). -/
noncomputable def boltzmannWeights {V : Type*} [Fintype V] [DecidableEq V]
    (H : SpinConfig V → ℝ) (σ : SpinConfig V) : ℝ :=
  Real.exp (-H σ) / partitionFunction H

/-- Smoothness (`C^∞`) of the forward Boltzmann weight map `H ↦ μ_H` (`Section 1.1.1`). -/
theorem contDiff_boltzmannWeights {V : Type*} [Fintype V] [DecidableEq V] :
    ContDiff ℝ ⊤ (boltzmannWeights : (SpinConfig V → ℝ) → SpinConfig V → ℝ) := by
  rw [contDiff_pi]
  intro σ
  have hnum : ContDiff ℝ ⊤ (fun H : SpinConfig V → ℝ ↦ Real.exp (-H σ)) :=
    Real.contDiff_exp.comp ((contDiff_apply ℝ (fun _ : SpinConfig V ↦ ℝ) σ).neg)
  have hden : ContDiff ℝ ⊤ (partitionFunction : (SpinConfig V → ℝ) → ℝ) :=
    ContDiff.sum fun τ _ ↦
      Real.contDiff_exp.comp ((contDiff_apply ℝ (fun _ : SpinConfig V ↦ ℝ) τ).neg)
  exact hnum.div hden fun H ↦ (partitionFunction_pos H).ne'

/-- Smoothness (`C^∞`) of the inverse map `p ↦ -ln p` on the strictly positive orthant
`{p : Ω_V → ℝ | ∀ σ, 0 < p σ}` containing `ℳ₁(Ω_V / S) \ ∂ℳ₁(Ω_V / S)` (`Section 1.1.1`). -/
theorem contDiffOn_negLogWeights (V : Type*) [Fintype V] [DecidableEq V] :
    ContDiffOn ℝ ⊤ (fun (p : SpinConfig V → ℝ) (σ : SpinConfig V) ↦ -Real.log (p σ))
      {p : SpinConfig V → ℝ | ∀ σ, 0 < p σ} := by
  rw [contDiffOn_pi]
  intro σ
  refine ContDiffOn.neg ?_
  intro p hp
  exact (Real.contDiffAt_log.mpr (hp σ).ne').contDiffWithinAt.comp p
    (contDiff_apply ℝ (fun _ : SpinConfig V ↦ ℝ) σ).contDiffWithinAt (Set.mapsTo_univ _ _)

/-- The Boltzmann probability mass function `μ_H(σ) = Z(H)⁻¹ exp(-H(σ))` associated to an
`S`-invariant Hamiltonian `H` (`Section 1.1.1`). -/
noncomputable def boltzmannPMF {S V : Type*} [Group S] [MulAction S (SpinConfig V)]
    [Fintype V] [DecidableEq V] (H : InvariantHamiltonian S V) :
    PositiveInvariantPMF S V where
  pmf := PMF.ofFintype
    (fun σ ↦ ENNReal.ofReal (boltzmannWeights H.1 σ))
    (by
      have hZ : 0 < partitionFunction H.1 := partitionFunction_pos H.1
      have hnonneg : ∀ σ : SpinConfig V, 0 ≤ boltzmannWeights H.1 σ :=
        fun σ ↦ div_nonneg (Real.exp_nonneg _) hZ.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hnonneg σ)]
      have hsum : ∑ σ : SpinConfig V, boltzmannWeights H.1 σ = 1 := by
        dsimp only [boltzmannWeights]
        rw [← Finset.sum_div]
        exact div_self hZ.ne'
      rw [hsum, ENNReal.ofReal_one])
  invariant s σ := by
    simp only [PMF.ofFintype_apply, boltzmannWeights, H.2 s σ]
  pos σ := by
    simp only [PMF.ofFintype_apply, ENNReal.ofReal_pos, boltzmannWeights]
    exact div_pos (Real.exp_pos _) (partitionFunction_pos H.1)

@[simp]
theorem boltzmannPMF_apply {S V : Type*} [Group S] [MulAction S (SpinConfig V)]
    [Fintype V] [DecidableEq V] (H : InvariantHamiltonian S V) (σ : SpinConfig V) :
    (boltzmannPMF H).pmf σ = ENNReal.ofReal (boltzmannWeights H.1 σ) := by
  simp [boltzmannPMF]

/-- Adding a constant energy shift leaves the Boltzmann probability measure unchanged. -/
theorem boltzmannPMF_eq_of_sub_mem_const {S V : Type*} [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V]
    {H₁ H₂ : InvariantHamiltonian S V}
    (h : H₁ - H₂ ∈ constantHamiltonianSubmodule S V) :
    boltzmannPMF H₁ = boltzmannPMF H₂ := by
  obtain ⟨c, hc⟩ := (mem_constantHamiltonianSubmodule_iff (H₁ - H₂)).mp h
  ext σ
  have h12 : ∀ τ, H₁.1 τ = H₂.1 τ + c := by
    intro τ
    have hτ : H₁.1 τ - H₂.1 τ = c := hc τ
    linarith
  rw [boltzmannPMF_apply, boltzmannPMF_apply]
  congr 1
  have hZ : partitionFunction H₁.1 = Real.exp (-c) * partitionFunction H₂.1 := by
    have hfun : H₁.1 = fun τ ↦ H₂.1 τ + c := funext h12
    rw [hfun, partitionFunction_add_const]
  dsimp [boltzmannWeights]
  rw [h12 σ, hZ, neg_add, Real.exp_add]
  have hexp : Real.exp (-c) ≠ 0 := Real.exp_ne_zero _
  calc Real.exp (-H₂.1 σ) * Real.exp (-c) / (Real.exp (-c) * partitionFunction H₂.1)
      = Real.exp (-c) * Real.exp (-H₂.1 σ) / (Real.exp (-c) * partitionFunction H₂.1) := by
        ring_nf
    _ = Real.exp (-H₂.1 σ) / partitionFunction H₂.1 :=
        mul_div_mul_left _ _ hexp

/-- **Boltzmann correspondence (`Section 1.1.1`, eq. 333)**: the quotient space of `S`-invariant
Hamiltonians modulo additive constants `ℱ(Ω_V / S) / ℝ` is in bijection with strictly positive
`S`-invariant probability measures `ℳ₁(Ω_V / S) \ ∂ℳ₁(Ω_V / S)`. -/
noncomputable def boltzmannQuotientEquiv {S V : Type*} [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V] :
    (InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V) ≃ PositiveInvariantPMF S V where
  toFun := Quotient.lift boltzmannPMF fun H₁ H₂ h ↦
    boltzmannPMF_eq_of_sub_mem_const ((Submodule.quotientRel_def _).mp h)
  invFun μ := Submodule.Quotient.mk ⟨fun σ ↦ -Real.log (μ.pmf σ).toReal, fun s σ ↦ by
    simp [μ.invariant s σ]⟩
  left_inv := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ H =>
      rw [Submodule.Quotient.eq, mem_constantHamiltonianSubmodule_iff]
      refine ⟨Real.log (partitionFunction H.1), fun σ ↦ ?_⟩
      change -Real.log ((boltzmannPMF H).pmf σ).toReal - H.1 σ = Real.log (partitionFunction H.1)
      rw [boltzmannPMF_apply]
      have hpos : 0 < boltzmannWeights H.1 σ :=
        div_pos (Real.exp_pos _) (partitionFunction_pos H.1)
      rw [ENNReal.toReal_ofReal hpos.le]
      dsimp [boltzmannWeights]
      rw [Real.log_div (Real.exp_ne_zero _) (partitionFunction_pos H.1).ne', Real.log_exp]
      ring
  right_inv := by
    intro μ
    ext σ
    change (boltzmannPMF ⟨fun τ ↦ -Real.log (μ.pmf τ).toReal, _⟩).pmf σ = μ.pmf σ
    rw [boltzmannPMF_apply]
    have hμpos : ∀ τ, 0 < (μ.pmf τ).toReal := fun τ ↦
      ENNReal.toReal_pos (μ.pos τ).ne' (μ.pmf.apply_ne_top τ)
    have hZ : partitionFunction (fun τ ↦ -Real.log (μ.pmf τ).toReal) = 1 := by
      dsimp [partitionFunction]
      simp only [neg_neg]
      have hexp : ∀ τ, Real.exp (Real.log (μ.pmf τ).toReal) = (μ.pmf τ).toReal :=
        fun τ ↦ Real.exp_log (hμpos τ)
      simp_rw [hexp]
      have hsum_enn : ∑ τ : SpinConfig V, μ.pmf τ = 1 := by
        rw [← μ.pmf.tsum_coe]
        exact (hasSum_fintype (fun τ : SpinConfig V ↦ μ.pmf τ)).tsum_eq.symm
      have htoReal := congrArg ENNReal.toReal hsum_enn
      rw [ENNReal.toReal_sum (fun τ _ ↦ μ.pmf.apply_ne_top τ), ENNReal.toReal_one] at htoReal
      exact htoReal
    dsimp [boltzmannWeights]
    rw [hZ, div_one, neg_neg, Real.exp_log (hμpos σ), ENNReal.ofReal_toReal (μ.pmf.apply_ne_top σ)]

/-- Isometric linear embedding `ℝ →ₗᵢ[ℝ] InvariantHamiltonian S V` of constant Hamiltonians. -/
noncomputable def constantHamiltonianLinearIsometry (S V : Type*) [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V] :
    ℝ →ₗᵢ[ℝ] InvariantHamiltonian S V where
  toLinearMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  norm_map' c := by
    change ‖(fun _ : SpinConfig V ↦ c)‖ = ‖c‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun _ ↦ le_rfl
    · exact norm_le_pi_norm (fun _ : SpinConfig V ↦ c) (fun _ ↦ false)

/-- The constant-Hamiltonian submodule `ℝ · 1 ⊆ ℱ(Ω_V / S)` is closed, endowing the quotient
`ℱ(Ω_V / S) / ℝ` with its canonical `NormedAddCommGroup` and `NormedSpace ℝ` structure. -/
instance instIsClosedConstantHamiltonianSubmodule (S V : Type*) [Group S]
    [MulAction S (SpinConfig V)] [Finite V] :
    IsClosed (constantHamiltonianSubmodule S V : Set (InvariantHamiltonian S V)) := by
  cases nonempty_fintype V
  classical
  have hrange : Set.range (constantHamiltonianLinearIsometry S V) =
      (constantHamiltonianSubmodule S V : Set (InvariantHamiltonian S V)) := by
    ext H
    simp only [Set.mem_range, SetLike.mem_coe, mem_constantHamiltonianSubmodule_iff]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, fun _ ↦ rfl⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (funext fun σ ↦ (hc σ).symm)⟩
  rw [← hrange]
  exact (constantHamiltonianLinearIsometry S V).isometry.isUniformInducing.isComplete_range.isClosed

/-- Continuous linear section `(ℱ(Ω_V / S) / ℝ) →L[ℝ] (Ω_V → ℝ)` pinning `σ₀ = (fun _ ↦ false)` to
zero (`[H] ↦ H - H(σ₀)`), used to witness quotient-space `C^∞` smoothness (`eq. 333`). -/
noncomputable def quotientPinnedSectionCLM (S V : Type*) [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V] :
    (InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V) →L[ℝ] (SpinConfig V → ℝ) :=
  let f : InvariantHamiltonian S V →ₗ[ℝ] (SpinConfig V → ℝ) :=
    { toFun := fun H σ ↦ H.1 σ - H.1 (fun _ ↦ false)
      map_add' := fun H₁ H₂ ↦ funext fun σ ↦ by simp; ring
      map_smul' := fun a H ↦ funext fun σ ↦ by simp; ring }
  have hker : constantHamiltonianSubmodule S V ≤ LinearMap.ker f := by
    intro H hH
    obtain ⟨c, hc⟩ := (mem_constantHamiltonianSubmodule_iff H).mp hH
    ext σ
    change H.1 σ - H.1 (fun _ ↦ false) = 0
    rw [hc σ, hc (fun _ ↦ false), sub_self]
  LinearMap.mkContinuous ((constantHamiltonianSubmodule S V).liftQ f hker) 2 fun q ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨G, hGq, hGnorm⟩ := Submodule.Quotient.norm_mk_lt q (half_pos hε)
    have hle : ‖f G‖ ≤ 2 * ‖G‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ ↦ ?_
      calc ‖G.1 σ - G.1 (fun _ ↦ false)‖
          ≤ ‖G.1 σ‖ + ‖G.1 (fun _ ↦ false)‖ := norm_sub_le _ _
        _ ≤ ‖G.1‖ + ‖G.1‖ :=
            add_le_add (norm_le_pi_norm G.1 σ) (norm_le_pi_norm G.1 (fun _ ↦ false))
        _ = 2 * ‖G‖ := by change ‖G‖ + ‖G‖ = 2 * ‖G‖; ring
    have hlift : (constantHamiltonianSubmodule S V).liftQ f hker q = f G := by
      rw [← hGq]; rfl
    rw [hlift]
    linarith

/-- Smooth (`C^∞`) forward Boltzmann map on the quotient Banach space `ℱ(Ω_V / S) / ℝ` (`eq. 333`):
`q ↦ (σ ↦ ((boltzmannQuotientEquiv q).pmf σ).toReal)`. -/
theorem contDiff_boltzmannQuotientEquiv_toReal {S V : Type*} [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V] :
    ContDiff ℝ ⊤
      (fun (q : InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V) (σ : SpinConfig V) ↦
        ((boltzmannQuotientEquiv q).pmf σ).toReal) := by
  have heq :
      (fun (q : InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V) (σ : SpinConfig V) ↦
        ((boltzmannQuotientEquiv q).pmf σ).toReal) =
      boltzmannWeights ∘ quotientPinnedSectionCLM S V := by
    ext q σ
    induction q using Submodule.Quotient.induction_on with
    | _ H =>
      have hsec : quotientPinnedSectionCLM S V (Submodule.Quotient.mk H) =
          fun τ ↦ H.1 τ - H.1 (fun _ ↦ false) := rfl
      change ((boltzmannPMF H).pmf σ).toReal =
        boltzmannWeights (quotientPinnedSectionCLM S V (Submodule.Quotient.mk H)) σ
      rw [hsec, boltzmannPMF_apply]
      dsimp [boltzmannWeights]
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (partitionFunction_pos H.1).le)]
      have hshift : (fun τ ↦ H.1 τ - H.1 (fun _ ↦ false)) =
          fun τ ↦ H.1 τ + (-H.1 (fun _ ↦ false)) := funext fun _ ↦ sub_eq_add_neg _ _
      rw [hshift, partitionFunction_add_const, neg_neg]
      have hexp : Real.exp (H.1 (fun _ ↦ false)) ≠ 0 := Real.exp_ne_zero _
      calc Real.exp (-H.1 σ) / partitionFunction H.1
          = Real.exp (H.1 (fun _ ↦ false)) * Real.exp (-H.1 σ) /
              (Real.exp (H.1 (fun _ ↦ false)) * partitionFunction H.1) :=
            (mul_div_mul_left _ _ hexp).symm
        _ = Real.exp (-(H.1 σ + -H.1 (fun _ ↦ false))) /
              (Real.exp (H.1 (fun _ ↦ false)) * partitionFunction H.1) := by
            rw [neg_add, neg_neg, Real.exp_add, mul_comm]
  rw [heq]
  exact contDiff_boltzmannWeights.comp (quotientPinnedSectionCLM S V).contDiff

/-- Smooth (`C^∞`) inverse log-Boltzmann map into the quotient Banach space `ℱ(Ω_V / S) / ℝ` on the
open positive orthant `{p ∈ ℱ(Ω_V / S) | ∀ σ, 0 < p σ}` (`Section 1.1.1`, eq. 333). -/
theorem contDiffOn_negLogQuotient (S V : Type*) [Group S]
    [MulAction S (SpinConfig V)] [Fintype V] [DecidableEq V] :
    ContDiffOn ℝ ⊤
      (fun p : InvariantHamiltonian S V ↦
        (Submodule.Quotient.mk
          ⟨fun σ ↦ -Real.log (p.1 σ), fun s σ ↦ by simp [p.2 s σ]⟩ :
            InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V))
      {p : InvariantHamiltonian S V | ∀ σ, 0 < p.1 σ} := by
  classical
  let Orb := MulAction.orbitRel.Quotient S (SpinConfig V)
  let orbInd (o : Orb) : InvariantHamiltonian S V :=
    ⟨fun τ ↦ if (Quotient.mk (MulAction.orbitRel S (SpinConfig V)) τ : Orb) = o then 1 else 0,
      fun s τ ↦ by
        have hrel : (Quotient.mk (MulAction.orbitRel S (SpinConfig V)) (s • τ) : Orb) =
            Quotient.mk (MulAction.orbitRel S (SpinConfig V)) τ :=
          Quotient.sound ⟨s, rfl⟩
        dsimp only
        rw [hrel]⟩
  let qCLM : InvariantHamiltonian S V →L[ℝ]
      (InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V) :=
    LinearMap.mkContinuous (constantHamiltonianSubmodule S V).mkQ 1 fun H ↦ by
      simpa using Submodule.Quotient.norm_mk_le (constantHamiltonianSubmodule S V) H
  have hsum_eq :
      (fun p : InvariantHamiltonian S V ↦
        (⟨fun σ ↦ -Real.log (p.1 σ), fun s σ ↦ by simp [p.2 s σ]⟩ : InvariantHamiltonian S V)) =
      fun p : InvariantHamiltonian S V ↦
        ∑ o : Orb, (-Real.log (p.1 (Quotient.out o))) • orbInd o := by
    ext p : 1
    apply Subtype.ext
    ext σ
    change -Real.log (p.1 σ) =
      ((InvariantHamiltonian S V).subtype
        (∑ o : Orb, (-Real.log (p.1 (Quotient.out o))) • orbInd o)) σ
    rw [map_sum, Finset.sum_apply]
    simp only [Submodule.subtype_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      orbInd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    obtain ⟨s, hs⟩ := Quotient.exact
      (Quotient.out_eq (Quotient.mk (MulAction.orbitRel S (SpinConfig V)) σ : Orb))
    rw [← hs, p.2 s σ]
  have hcomp :
      (fun p : InvariantHamiltonian S V ↦
        (Submodule.Quotient.mk
          ⟨fun σ ↦ -Real.log (p.1 σ), fun s σ ↦ by simp [p.2 s σ]⟩ :
            InvariantHamiltonian S V ⧸ constantHamiltonianSubmodule S V)) =
      fun p : InvariantHamiltonian S V ↦
        qCLM (∑ o : Orb, (-Real.log (p.1 (Quotient.out o))) • orbInd o) := by
    ext p
    exact congrArg qCLM (congrFun hsum_eq p)
  rw [hcomp]
  refine qCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun o _ ↦ ?_)
  have hscalar : ContDiffOn ℝ ⊤
      (fun p : InvariantHamiltonian S V ↦ -Real.log (p.1 (Quotient.out o)))
      {p : InvariantHamiltonian S V | ∀ σ, 0 < p.1 σ} := by
    refine ContDiffOn.neg ?_
    intro p hp
    have heval : ContDiff ℝ ⊤ (fun q : InvariantHamiltonian S V ↦ q.1 (Quotient.out o)) :=
      (contDiff_apply ℝ (fun _ : SpinConfig V ↦ ℝ) (Quotient.out o)).comp
        (InvariantHamiltonian S V).subtypeL.contDiff
    exact (Real.contDiffAt_log.mpr (hp (Quotient.out o)).ne').contDiffWithinAt.comp p
      heval.contDiffWithinAt (Set.mapsTo_univ _ _)
  exact hscalar.smul contDiffOn_const

end BoltzmannCorrespondence

section BlockRulesAndFiniteRGT

/-- A local coarse-graining transition rule `t(σ_{x'} | s_{B_{x'}})` for blocks of size `b`
satisfying symmetry (`R1`: invariance under its spatial block symmetry subgroup `blockSym` — such as
block rotations/reflections or all block permutations — and global `ℤ₂` spin-flip), probabilistic
normalization (`R2`), and Ising monotonicity (`R3`) (`Section 2`). -/
structure BlockRule (b : ℕ) where
  /-- Transition probability `t(σ | s)` for coarse spin `σ ∈ {-1, 1}` given block spins `s`. -/
  prob : Bool → (Fin b → Bool) → ℝ
  /-- Subgroup of spatial block site permutations (rotations, reflections, etc.) preserving `t`. -/
  blockSym : Subgroup (Equiv.Perm (Fin b))
  /-- `R1` (spatial block symmetry): invariance under every `π ∈ blockSym`. -/
  perm_symm : ∀ {π : Equiv.Perm (Fin b)}, π ∈ blockSym → ∀ (σ : Bool) (s : Fin b → Bool),
    prob σ (s ∘ π) = prob σ s
  /-- `R1` (internal `ℤ₂` symmetry): `t(-σ | -s) = t(σ | s)`. -/
  z2_symm : ∀ (σ : Bool) (s : Fin b → Bool), prob (!σ) (fun i ↦ !(s i)) = prob σ s
  /-- `R2`: non-negativity of transition probabilities. -/
  nonneg : ∀ (σ : Bool) (s : Fin b → Bool), 0 ≤ prob σ s
  /-- `R2`: normalization `t(+1 | s) + t(-1 | s) = 1`. -/
  sum_one : ∀ s : Fin b → Bool, prob true s + prob false s = 1
  /-- `R3`: monotonicity in the block spin configuration `s ≤ s̃ ⇒ t(+1 | s) ≤ t(+1 | s̃)`. -/
  monotone : ∀ {s₁ s₂ : Fin b → Bool}, s₁ ≤ s₂ → prob true s₁ ≤ prob true s₂

namespace BlockRule

variable {b : ℕ} (t : BlockRule b)

theorem prob_le_one (σ : Bool) (s : Fin b → Bool) : t.prob σ s ≤ 1 := by
  have hsum := t.sum_one s
  have h0 := t.nonneg true s
  have h1 := t.nonneg false s
  cases σ <;> linarith

theorem sum_bool (s : Fin b → Bool) : ∑ σ : Bool, t.prob σ s = 1 := by
  rw [Fintype.sum_bool]
  exact t.sum_one s

/-- By `R1` and `R3`, the aligned transition probability `t(+1 | +1, ..., +1)` is strictly
positive. -/
theorem prob_true_const_true_pos : 0 < t.prob true (fun _ ↦ true) := by
  by_contra ht
  push Not at ht
  have h0 : ∀ u : Fin b → Bool, t.prob true u = 0 := fun u ↦
    le_antisymm ((t.monotone (fun _ ↦ Bool.le_true _)).trans ht) (t.nonneg true u)
  have h1 : t.prob false (fun _ ↦ false) = 1 := by
    have := t.sum_one (fun _ ↦ false)
    rw [h0] at this
    linarith
  have hsym := t.z2_symm true (fun _ ↦ true)
  simp only [Bool.not_true] at hsym
  linarith [h0 (fun _ ↦ true)]

/-- By `R1`, the aligned transition probability `t(-1 | -1, ..., -1)` is strictly positive. -/
theorem prob_false_const_false_pos : 0 < t.prob false (fun _ ↦ false) := by
  have hsym := t.z2_symm true (fun _ ↦ true)
  simp only [Bool.not_true] at hsym
  rw [hsym]
  exact t.prob_true_const_true_pos

theorem prob_const_pos (σ : Bool) : 0 < t.prob σ (fun _ ↦ σ) := by
  cases σ
  · exact t.prob_false_const_false_pos
  · exact t.prob_true_const_true_pos

end BlockRule

/-- The majority-rule block transition kernel (`Section 2`): outputs `+1` with probability `1`
if `∑ s_i > 0`, `1/2` if `∑ s_i = 0`, and `0` if `∑ s_i < 0`. -/
noncomputable def majorityRule (b : ℕ) : BlockRule b where
  prob σ s :=
    let m : ℝ := ∑ i : Fin b, isingSpin (s i)
    let pPlus : ℝ := if 0 < m then 1 else if m = 0 then (1 / 2 : ℝ) else 0
    if σ then pPlus else 1 - pPlus
  blockSym := ⊤
  perm_symm {π} _ σ s := by
    have hm : (∑ i : Fin b, isingSpin (s (π i))) = ∑ i : Fin b, isingSpin (s i) :=
      Equiv.sum_comp π (fun i ↦ isingSpin (s i))
    dsimp only [Function.comp_apply]
    rw [hm]
  z2_symm σ s := by
    have hm : (∑ i : Fin b, isingSpin (!(s i))) = -(∑ i : Fin b, isingSpin (s i)) := by
      simp [isingSpin_not, Finset.sum_neg_distrib]
    dsimp only
    rw [hm]
    set m : ℝ := ∑ i : Fin b, isingSpin (s i)
    rcases lt_trichotomy m 0 with hlt | heq | hgt
    · have hpos : 0 < -m := by linarith
      have hn : ¬ 0 < m := by linarith
      have hne : m ≠ 0 := by linarith
      cases σ <;> simp [hpos, hn, hne]
    · cases σ <;> simp [heq] <;> norm_num
    · have hn : ¬ 0 < -m := by linarith
      have hne : -m ≠ 0 := by linarith
      cases σ <;> simp [hgt, hn, hne]
  nonneg σ s := by
    dsimp only
    set m : ℝ := ∑ i : Fin b, isingSpin (s i)
    cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> norm_num
  sum_one s := by
    dsimp only
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  monotone {s₁ s₂} hs := by
    dsimp only
    have hm : (∑ i : Fin b, isingSpin (s₁ i)) ≤ ∑ i : Fin b, isingSpin (s₂ i) :=
      Finset.sum_le_sum fun i _ ↦ monotone_isingSpin (hs i)
    set m₁ : ℝ := ∑ i : Fin b, isingSpin (s₁ i)
    set m₂ : ℝ := ∑ i : Fin b, isingSpin (s₂ i)
    simp only [↓reduceIte]
    rcases lt_trichotomy m₁ 0 with h1lt | h1eq | h1gt
    · have h1n : ¬ 0 < m₁ := by linarith
      have h1ne : m₁ ≠ 0 := by linarith
      simp only [h1n, h1ne, ↓reduceIte]
      split_ifs <;> norm_num
    · have hm' : 0 ≤ m₂ := by linarith
      rcases eq_or_lt_of_le hm' with h2eq | h2pos
      · simp [h1eq, ← h2eq]
      · simp [h1eq, h2pos]
        norm_num
    · have h2pos : 0 < m₂ := lt_of_lt_of_le h1gt hm
      simp [h1gt, h2pos]

/-- The supremum norm `‖f‖_∞ = sup_{σ ∈ Ω_V} |f(σ)|` on real-valued functions over a finite
spin configuration space (`Section 2.1`). Note that `SpinConfig V → ℝ` already carries Mathlib's
canonical `Pi` supremum `NormedAddCommGroup` instance (`‖f‖ = sup_σ |f(σ)|`); `configSupNorm`
computes the same quantity directly via `Finset.sup'` without requiring `DecidableEq` in binders
where convenient, and `configSupNorm_eq_norm` identifies it with `‖f‖`. -/
noncomputable def configSupNorm {V : Type*} [Fintype V] [DecidableEq V]
    (f : SpinConfig V → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun σ ↦ |f σ|

section ConfigSupNormAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem abs_le_configSupNorm (f : SpinConfig V → ℝ) (σ : SpinConfig V) :
    |f σ| ≤ configSupNorm f :=
  Finset.le_sup' (fun τ ↦ |f τ|) (Finset.mem_univ σ)

theorem configSupNorm_nonneg (f : SpinConfig V → ℝ) : 0 ≤ configSupNorm f :=
  (abs_nonneg _).trans (abs_le_configSupNorm f (fun _ ↦ false))

theorem configSupNorm_le_iff {f : SpinConfig V → ℝ} {C : ℝ} (_hC : 0 ≤ C) :
    configSupNorm f ≤ C ↔ ∀ σ : SpinConfig V, |f σ| ≤ C := by
  dsimp [configSupNorm]
  simp [Finset.sup'_le_iff]

theorem configSupNorm_eq_norm (f : SpinConfig V → ℝ) :
    configSupNorm f = ‖f‖ := by
  apply le_antisymm
  · rw [configSupNorm_le_iff (norm_nonneg f)]
    exact fun σ ↦ norm_le_pi_norm f σ
  · exact (pi_norm_le_iff_of_nonneg (configSupNorm_nonneg f)).mpr (abs_le_configSupNorm f)

@[simp]
theorem configSupNorm_zero : configSupNorm (0 : SpinConfig V → ℝ) = 0 := by
  rw [configSupNorm_eq_norm, norm_zero]

theorem configSupNorm_eq_zero_iff (f : SpinConfig V → ℝ) :
    configSupNorm f = 0 ↔ f = 0 := by
  rw [configSupNorm_eq_norm, norm_eq_zero]

theorem configSupNorm_neg (f : SpinConfig V → ℝ) : configSupNorm (-f) = configSupNorm f := by
  rw [configSupNorm_eq_norm, configSupNorm_eq_norm, norm_neg]

theorem configSupNorm_add_le (f g : SpinConfig V → ℝ) :
    configSupNorm (f + g) ≤ configSupNorm f + configSupNorm g := by
  rw [configSupNorm_eq_norm, configSupNorm_eq_norm, configSupNorm_eq_norm]
  exact norm_add_le f g

theorem configSupNorm_sub_le (f g : SpinConfig V → ℝ) :
    configSupNorm (f - g) ≤ configSupNorm f + configSupNorm g := by
  rw [sub_eq_add_neg]
  simpa [configSupNorm_neg] using configSupNorm_add_le f (-g)

theorem configSupNorm_smul (c : ℝ) (f : SpinConfig V → ℝ) :
    configSupNorm (c • f) = |c| * configSupNorm f := by
  rw [configSupNorm_eq_norm, configSupNorm_eq_norm, norm_smul, Real.norm_eq_abs]

/-- Precomposing with a pullback `σ ↦ σ ∘ π` (`W → V`) never increases `configSupNorm`. -/
theorem configSupNorm_pullback_le {W : Type*} [Fintype W] [DecidableEq W]
    (π : W → V) (f : SpinConfig W → ℝ) :
    configSupNorm (fun σ : SpinConfig V ↦ f (σ ∘ π)) ≤ configSupNorm f := by
  rw [configSupNorm_le_iff (configSupNorm_nonneg f)]
  intro σ
  exact abs_le_configSupNorm f (σ ∘ π)

/-- If `f (σ ∘ π) = c * g σ` for all `σ`, then `|c| * ‖g‖_∞ ≤ ‖f‖_∞` (`Section 2.1`, eq. 727). -/
theorem mul_configSupNorm_le_of_pullback_eq {W : Type*} [Fintype W] [DecidableEq W]
    (π : W → V) (f : SpinConfig W → ℝ) (g : SpinConfig V → ℝ) (c : ℝ)
    (hfg : ∀ σ : SpinConfig V, f (σ ∘ π) = c * g σ) :
    |c| * configSupNorm g ≤ configSupNorm f := by
  rw [← configSupNorm_smul, configSupNorm_le_iff (configSupNorm_nonneg f)]
  intro σ
  have heq : (c • g) σ = f (σ ∘ π) := by simp [hfg σ]
  rw [heq]
  exact abs_le_configSupNorm f (σ ∘ π)

end ConfigSupNormAPI

/-- The finite-volume product transition kernel `T_n(σ | s) = ∏_{x ∈ V₀} t(σ_x | s|_{B_x})`
induced by a block partition `block : V₀ × Fin b ≃ V₁` (`Section 2`, eq. `T_n`). -/
def finiteVolumeKernel {V₀ V₁ : Type*} [Fintype V₀] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)
    (σ : SpinConfig V₀) (s : SpinConfig V₁) : ℝ :=
  ∏ x : V₀, t.prob (σ x) (fun i ↦ s (block (x, i)))

/-- The finite-volume renormalization group transformation
`(R_n H_n)(σ) = -ln ∑_{s ∈ Ω_{V₁}} T_n(σ | s) exp(-H_n(s))` (`Section 2`). -/
noncomputable def finiteRGT {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] [DecidableEq V₁] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)
    (H : SpinConfig V₁ → ℝ) (σ : SpinConfig V₀) : ℝ :=
  -Real.log (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s))

theorem finiteVolumeKernel_apply {V₀ V₁ : Type*} [Fintype V₀] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)
    (σ : SpinConfig V₀) (s : SpinConfig V₁) :
    finiteVolumeKernel t block σ s = ∏ x : V₀, t.prob (σ x) (fun i ↦ s (block (x, i))) :=
  rfl

theorem finiteRGT_apply {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] [DecidableEq V₁] {b : ℕ}
    (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)
    (H : SpinConfig V₁ → ℝ) (σ : SpinConfig V₀) :
    finiteRGT t block H σ =
      -Real.log (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s)) :=
  rfl

section FiniteKernelBasic

variable {V₀ V₁ : Type*} [Fintype V₀] {b : ℕ}
variable (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)

theorem finiteVolumeKernel_nonneg (σ : SpinConfig V₀) (s : SpinConfig V₁) :
    0 ≤ finiteVolumeKernel t block σ s :=
  Finset.prod_nonneg fun _ _ ↦ t.nonneg _ _

theorem sum_finiteVolumeKernel_left [DecidableEq V₀] (s : SpinConfig V₁) :
    (∑ σ : SpinConfig V₀, finiteVolumeKernel t block σ s) = 1 := by
  dsimp only [finiteVolumeKernel]
  have hprod := Fintype.prod_sum
    (fun (x : V₀) (σx : Bool) ↦ t.prob σx (fun i ↦ s (block (x, i))))
  rw [← hprod]
  exact Finset.prod_eq_one fun x _ ↦ t.sum_bool _

theorem finiteVolumeKernel_flipConfig (σ : SpinConfig V₀) (s : SpinConfig V₁) :
    finiteVolumeKernel t block (flipConfig σ) (flipConfig s) = finiteVolumeKernel t block σ s := by
  simp only [finiteVolumeKernel, flipConfig_apply]
  exact Finset.prod_congr rfl fun x _ ↦ t.z2_symm (σ x) (fun i ↦ s (block (x, i)))

end FiniteKernelBasic

section FiniteKernelAndRGTProperties

variable {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] [DecidableEq V₁] {b : ℕ}
variable (t : BlockRule b) (block : V₀ × Fin b ≃ V₁)

/-- Double sum `∑_σ ∑_s T_n(σ | s) = 2^{|V₁|}`. -/
theorem sum_sum_finiteVolumeKernel [DecidableEq V₀] :
    (∑ σ : SpinConfig V₀, ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s) =
      (2 : ℝ) ^ Fintype.card V₁ := by
  rw [Finset.sum_comm]
  have h1 : ∀ s : SpinConfig V₁, ∑ σ : SpinConfig V₀, finiteVolumeKernel t block σ s = 1 :=
    fun s ↦ sum_finiteVolumeKernel_left t block s
  simp_rw [h1]
  simp

/-- For every coarse configuration `σ`, there is an aligned fine configuration `s` with
`T_n(σ | s) > 0`, so `∑_s T_n(σ | s) > 0`. -/
theorem sum_finiteVolumeKernel_right_pos (σ : SpinConfig V₀) :
    0 < ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s := by
  let s₀ : SpinConfig V₁ := fun y ↦ σ (block.symm y).1
  have hs₀ : 0 < finiteVolumeKernel t block σ s₀ := by
    refine Finset.prod_pos fun x _ ↦ ?_
    have hblock : (fun i : Fin b ↦ s₀ (block (x, i))) = fun _ ↦ σ x := by
      ext i; simp [s₀]
    rw [hblock]
    exact t.prob_const_pos (σ x)
  exact Finset.sum_pos' (fun s _ ↦ finiteVolumeKernel_nonneg t block σ s)
    ⟨s₀, Finset.mem_univ s₀, hs₀⟩

/-- The Boltzmann-weighted kernel sum `∑_s T_n(σ | s) exp(-H(s))` is strictly positive. -/
theorem finiteRGTSum_pos (H : SpinConfig V₁ → ℝ) (σ : SpinConfig V₀) :
    0 < ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s) := by
  let s₀ : SpinConfig V₁ := fun y ↦ σ (block.symm y).1
  have hs₀ : 0 < finiteVolumeKernel t block σ s₀ := by
    refine Finset.prod_pos fun x _ ↦ ?_
    have hblock : (fun i : Fin b ↦ s₀ (block (x, i))) = fun _ ↦ σ x := by
      ext i; simp [s₀]
    rw [hblock]
    exact t.prob_const_pos (σ x)
  exact Finset.sum_pos'
    (fun s _ ↦ mul_nonneg (finiteVolumeKernel_nonneg t block σ s) (Real.exp_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (Real.exp_pos _)⟩

theorem finiteRGT_flipConfig (H : SpinConfig V₁ → ℝ)
    (hH : ∀ s, H (flipConfig s) = H s) (σ : SpinConfig V₀) :
    finiteRGT t block H (flipConfig σ) = finiteRGT t block H σ := by
  dsimp [finiteRGT]
  congr 2
  symm
  exact Fintype.sum_bijective flipConfig (flipConfig_bijective V₁)
    (fun s ↦ finiteVolumeKernel t block σ s * Real.exp (-H s))
    (fun s ↦ finiteVolumeKernel t block (flipConfig σ) s * Real.exp (-H s))
    fun s ↦ by rw [← finiteVolumeKernel_flipConfig t block σ s, hH s]

theorem finiteRGT_add_const (H : SpinConfig V₁ → ℝ) (c : ℝ) (σ : SpinConfig V₀) :
    finiteRGT t block (fun s ↦ H s + c) σ = finiteRGT t block H σ + c := by
  have hpos := finiteRGTSum_pos t block H σ
  dsimp [finiteRGT]
  have hsum : (∑ s : SpinConfig V₁,
      finiteVolumeKernel t block σ s * Real.exp (-(H s + c))) =
      Real.exp (-c) * ∑ s : SpinConfig V₁,
      finiteVolumeKernel t block σ s * Real.exp (-H s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [neg_add, Real.exp_add]
    ring
  rw [hsum, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  ring

/-- **Lemma 2.3 (`Lem3`)**: the finite-volume renormalization group transformation `R_n` is
`1`-Lipschitz in the supremum norm: `‖R_n G_n - R_n H_n‖_∞ ≤ ‖G_n - H_n‖_∞`. -/
theorem lemma_2_3 [DecidableEq V₀] (G H : SpinConfig V₁ → ℝ) :
    configSupNorm (fun σ ↦ finiteRGT t block G σ - finiteRGT t block H σ) ≤
      configSupNorm (fun s ↦ G s - H s) := by
  set D : ℝ := configSupNorm (fun s ↦ G s - H s)
  rw [configSupNorm_le_iff (configSupNorm_nonneg _)]
  intro σ
  have hposG := finiteRGTSum_pos t block G σ
  have hposH := finiteRGTSum_pos t block H σ
  have hlower : Real.exp (-D) *
      (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s)) ≤
      ∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-G s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hdiff : -D - H s ≤ -G s := by
      have habs : |G s - H s| ≤ D := abs_le_configSupNorm (fun u ↦ G u - H u) s
      linarith [(abs_le.mp habs).2]
    calc Real.exp (-D) * (finiteVolumeKernel t block σ s * Real.exp (-H s))
        = finiteVolumeKernel t block σ s * Real.exp (-D - H s) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ finiteVolumeKernel t block σ s * Real.exp (-G s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff)
            (finiteVolumeKernel_nonneg t block σ s)
  have hupper : (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-G s)) ≤
      Real.exp D *
      (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hdiff : -G s ≤ D - H s := by
      have habs : |G s - H s| ≤ D := abs_le_configSupNorm (fun u ↦ G u - H u) s
      linarith [(abs_le.mp habs).1]
    calc finiteVolumeKernel t block σ s * Real.exp (-G s)
        ≤ finiteVolumeKernel t block σ s * Real.exp (D - H s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff)
            (finiteVolumeKernel_nonneg t block σ s)
      _ = Real.exp D * (finiteVolumeKernel t block σ s * Real.exp (-H s)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hlog₁ : -D + Real.log
      (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s)) ≤
      Real.log (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-G s)) := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hposH) hlower
    rwa [Real.log_mul (Real.exp_ne_zero _) hposH.ne', Real.log_exp] at h
  have hlog₂ : Real.log
      (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-G s)) ≤
      D + Real.log
      (∑ s : SpinConfig V₁, finiteVolumeKernel t block σ s * Real.exp (-H s)) := by
    have h := Real.log_le_log hposG hupper
    rwa [Real.log_mul (Real.exp_ne_zero _) hposH.ne', Real.log_exp] at h
  dsimp [finiteRGT]
  rw [abs_le]
  constructor <;> linarith

end FiniteKernelAndRGTProperties

end BlockRulesAndFiniteRGT

end Papers.arxiv_2609_18356
